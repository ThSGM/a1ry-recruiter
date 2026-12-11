// ==UserScript==
// @name         a1ry Faction Recruit
// @namespace    https://www.torn.com/
// @version      1.1.0
// @description  Find faction recruits in Hall of Fame ranked factions (Platinum to Bronze) by playtime, xanax, travel and networth, contact at most N per faction, and chat / mail them in one click.
// @author       a1ry [3583932]
// @license      MIT
// @match        https://www.torn.com/*
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_xmlhttpRequest
// @grant        GM_addStyle
// @grant        GM_setClipboard
// @grant        GM_registerMenuCommand
// @grant        unsafeWindow
// @connect      api.torn.com
// @updateURL    https://raw.githubusercontent.com/ThSGM/a1ry-recruiter/main/a1ry-faction-recruit.user.js
// @downloadURL  https://raw.githubusercontent.com/ThSGM/a1ry-recruiter/main/a1ry-faction-recruit.user.js
// @run-at       document-end
// ==/UserScript==

/**
 * Browser version of FactionDiary/.../find_recruits_with_snapshot.py, with the UI of
 * a1ry Company Recruit. Open with the flag button in the bottom dock or Alt+G.
 *
 * PIPELINE (cheapest checks first):
 *  1. Faction Hall of Fame (rank), Platinum III down to plain Bronze, ~18 calls, cached 3 days.
 *     Pick divisions (tier x III/II/I/plain), take a % band of each division by HoF place
 *     (0 = its lowest-placed faction), optionally a random pick of N of them. Factions are
 *     skipped by name keyword, by ID or above a respect cap.
 *  2. Lifetime per-faction cap: everyone ever contacted from a faction, plus anyone from it in
 *     the target list, counts towards the cap. A faction at its cap is skipped with no calls;
 *     otherwise its members are shuffled and the faction stops once the cap is reached.
 *  3. /faction/{id}/members (1 call per faction): free filters on position keywords, days in
 *     faction, level and last action. Blacklisted, on-cooldown, listed and recently checked
 *     players are skipped too.
 *  4. Snapshot gate (optional): /user/snapshot today minus N days ago gives everyone's average
 *     minutes played per day for 2 calls in total (~9 MB each, computed once a day and cached).
 *     Anyone at or below the threshold, or missing from either snapshot, is dropped.
 *  5. Survivors: personalstats now and PERIOD days ago (2 calls). Networth range, and
 *     playtime / xanax / trips abroad per day strictly above their thresholds (0 = off).
 *     Players who fail are remembered for "Recheck after" days so reruns don't pay again.
 *  6. Faction leader warning: when a faction gives its first target, its leader's level (free, from
 *     the members list) and networth (1 call) are cached for 3 days. Cards get a red banner when the
 *     leader is above the "Warn if Leader Lvl > / NW >" limits; the limits are applied live.
 *
 * A run (the list of factions to scan) is saved, so Pause, a page reload or the daily API
 * limit never loses progress: Start resumes it. "New Run" rebuilds it from the current settings.
 *
 * API usage / ToS summary:
 *  - Data storage: only in this userscript's Tampermonkey storage, on this device
 *  - Data sharing: none
 *  - Purpose of use: personal use - finding members for my faction
 *  - Key storage: Tampermonkey storage for this script (keys of others only with their consent)
 *  - Key access level: Public (torn:factionhof, faction:members, user:personalstats,
 *    user:snapshot, user:basic)
 */

(() => {
  'use strict';

  // =========================================================================
  // CONSTANTS & STORAGE KEYS
  // =========================================================================
  const STORAGE_PREFIX = 'a1ry_faction_recruit_';
  const KEYS = {
    API_KEYS: STORAGE_PREFIX + 'api_keys',
    SETTINGS: STORAGE_PREFIX + 'settings',
    CONTACTS: STORAGE_PREFIX + 'contacts_db',
    BLACKLIST: STORAGE_PREFIX + 'blacklist_db',
    CHECKED: STORAGE_PREFIX + 'checked_db',
    TARGETS: STORAGE_PREFIX + 'targets',
    LOGS: STORAGE_PREFIX + 'scan_logs',
    API_TIMESTAMPS: STORAGE_PREFIX + 'api_timestamps',
    HOF: STORAGE_PREFIX + 'hof_cache',
    SNAPSHOT: STORAGE_PREFIX + 'snapshot_cache',
    RUN: STORAGE_PREFIX + 'run_state',
    LEADERS: STORAGE_PREFIX + 'leader_cache'
  };

  const API_COMMENT = 'a1ryFacRecruit';
  const HOF_TTL_MS = 3 * 86400000;
  const LEADER_TTL_MS = 3 * 86400000;
  const MAX_PARALLEL_OWNERS = 8;
  const PAGE_SIZE = 100;

  // Torn API error codes
  const KEY_FATAL_CODES = [1, 2, 10, 13, 16, 18]; // empty/bad key, owner jailed, owner inactive, access level, paused
  const GLOBAL_FATAL_CODES = [8, 9, 24];          // IP block, API disabled, API closed temporarily

  // HoF rank strings, best to worst, as the leaderboard orders them: each tier runs III, II, I,
  // then the bare tier name; "Unranked" comes last.
  const TIERS = ['Platinum', 'Gold', 'Silver', 'Bronze'];
  const DIVISIONS = [' III', ' II', ' I', ''];
  const DIVISION_LABELS = ['III', 'II', 'I', 'plain'];
  const RANK_ORDER = {};
  ['Diamond', ...TIERS].forEach(t => DIVISIONS.forEach(d => { RANK_ORDER[t + d] = Object.keys(RANK_ORDER).length; }));
  RANK_ORDER.Unranked = Object.keys(RANK_ORDER).length;
  const SCANNABLE_RANKS = TIERS.flatMap(t => DIVISIONS.map(d => t + d));
  const LOWEST_RANK_ORDER = RANK_ORDER.Bronze;

  const STAT_NAMES = ['xantaken', 'timeplayed', 'networth', 'traveltimes', 'timespenttraveling'];

  const BAND_PRESETS = [[0, 25, 'Bottom 25%'], [25, 50, '25–50%'], [50, 75, '50–75%'], [75, 100, 'Top 25%'], [0, 100, 'All']];

  // Settings that decide WHICH factions a run scans (changing them needs a New Run)
  const SELECTION_KEYS = ['ranks', 'bandStart', 'bandEnd', 'maxFactions', 'maxFactionRespect', 'excludedFactionKeywords', 'excludedFactionIds'];

  const DEFAULT_SETTINGS = {
    // Factions
    ranks: ['Silver III', 'Silver II', 'Silver I', 'Silver'],
    bandStart: 0,
    bandEnd: 100,
    maxFactions: 0,                       // 0 = every faction in the band, else a random pick of this many
    maxFactionRespect: 1000000,           // 0 = off
    excludedFactionKeywords: 'Monarch, NNGO, Rek, 7DS',
    excludedFactionIds: '56303, 8317',    // Elite & Insane; our own faction
    // Members (free)
    excludedPositionKeywords: 'leader, council, staff',
    minDaysInFaction: 20,
    maxDaysInFaction: 600,                // 0 = off
    minLevel: 0,                          // 0 = off
    maxLevel: 0,                          // 0 = off
    maxInactivityHours: 72,               // 0 = off
    snapshotGate: true,
    snapshotDays: 30,                     // Torn keeps ~30 days of snapshots
    snapshotMinPerDay: 100,               // minutes/day; looser than minPlaytime on purpose
    // Activity over the last periodDays (2 calls per player)
    periodDays: 60,
    minPlaytime: 120,                     // minutes/day, strictly above; 0 = off
    minXanax: 1,                          // per day, strictly above; 0 = off
    minTravels: 1,                        // trips abroad per day, strictly above; 0 = off
    minNetworth: 0,
    maxNetworth: 5000000000,              // 0 = off
    // Outreach
    perFactionCap: 2,                     // 0 = no cap
    stopCandidateCount: 30,               // stop when the target list holds this many; 0 = no limit
    cooldownDays: 90,
    recheckDays: 14,                      // players who failed the stats checks are skipped this long
    leaderWarnLevel: 90,                  // warn on a card if its faction leader's level is above this; 0 = off
    leaderWarnNetworth: 15000000000,      // ...or the leader's networth is above this; 0 = off
    // Plumbing
    scanDelayMs: 650,                     // minimum gap between two calls of the same key owner
    maxCallsPerMinute: 90,                // per key OWNER (Torn: 100)
    mailSubject: 'Faction recruitment',
    settingsCollapsed: false
  };

  // =========================================================================
  // STATE
  // =========================================================================
  function loadSettings() {
    const raw = GM_getValue(KEYS.SETTINGS, {}) || {};
    const s = Object.assign({}, DEFAULT_SETTINGS, raw);
    if (!Array.isArray(s.ranks)) s.ranks = DEFAULT_SETTINGS.ranks.slice();
    s.ranks = s.ranks.filter(r => SCANNABLE_RANKS.includes(r));
    return s;
  }

  let settings = loadSettings();
  let apiKeys = GM_getValue(KEYS.API_KEYS, []) || [];           // [{key, ownerId, ownerName, off, addedAt}]
  let contactsDb = GM_getValue(KEYS.CONTACTS, {}) || {};
  let blacklistDb = GM_getValue(KEYS.BLACKLIST, {}) || {};
  let checkedDb = GM_getValue(KEYS.CHECKED, {}) || {};          // {id: {ts, reason, name, factionId}}
  let targets = GM_getValue(KEYS.TARGETS, []) || [];
  let scanLogs = GM_getValue(KEYS.LOGS, []) || [];
  let hofCache = GM_getValue(KEYS.HOF, null);                   // {fetchedAt, factions: [{place, position, id, name, rank, members, respect}]}
  let runState = GM_getValue(KEYS.RUN, null);                   // {createdAt, desc, queue: [...], done: {factionId: found}, finishedAt}
  let leaderCache = GM_getValue(KEYS.LEADERS, {}) || {};        // {factionId: {id, name, level, networth, ts}}
  let snapshotMem = null;                                       // {key, nowDate, oldDate, days, map: Map(id -> minutes/day)}

  // Runtime scan state
  let isScanning = false;
  let isPaused = false;
  let scanGoalHit = false;
  let scanGen = 0;            // bumps on every (re)start so a stale loop can never keep running
  let session = {};
  let skipCounts = {};

  // Rate limiting state (in memory; the per-owner call history is shared across tabs via GM storage)
  const keyCoolUntil = {};    // key -> ts (daily limit)
  const ownerCoolUntil = {};  // owner -> ts (too many requests)

  // UI state
  let activeTab = 'active';
  let activeSort = 'xanax_desc';
  let searchQuery = '';

  // =========================================================================
  // PERSISTENCE HELPERS
  // =========================================================================
  function saveSettings() { GM_setValue(KEYS.SETTINGS, settings); }
  function saveContacts() { GM_setValue(KEYS.CONTACTS, contactsDb); }
  function saveBlacklist() { GM_setValue(KEYS.BLACKLIST, blacklistDb); }
  function saveTargets() { GM_setValue(KEYS.TARGETS, targets); }
  function saveApiKeys() { GM_setValue(KEYS.API_KEYS, apiKeys); }
  function saveRun() { GM_setValue(KEYS.RUN, runState); }

  function saveLeaders() {
    const now = Date.now();
    Object.keys(leaderCache).forEach(fid => { if (!leaderCache[fid] || now - (leaderCache[fid].ts || 0) > LEADER_TTL_MS * 3) delete leaderCache[fid]; });
    GM_setValue(KEYS.LEADERS, leaderCache);
  }

  function saveChecked() {
    const maxAge = Math.max(1, Number(settings.recheckDays) || 14) * 86400000;
    const now = Date.now();
    Object.keys(checkedDb).forEach(id => { if (!checkedDb[id] || now - (checkedDb[id].ts || 0) > maxAge) delete checkedDb[id]; });
    GM_setValue(KEYS.CHECKED, checkedDb);
  }

  // Many workers write checkedDb; batch the writes.
  let checkedSaveTimer = null;
  function saveCheckedSoon() {
    if (checkedSaveTimer) return;
    checkedSaveTimer = setTimeout(() => { checkedSaveTimer = null; saveChecked(); }, 3000);
  }

  function saveLogs() {
    if (scanLogs.length > 400) scanLogs = scanLogs.slice(-400);
    GM_setValue(KEYS.LOGS, scanLogs);
  }

  function addLog(message, type = 'info') {
    scanLogs.push({ timestamp: Date.now(), timeFormatted: new Date().toLocaleTimeString(), message, type });
    saveLogs();
    renderLogsList();
  }

  // =========================================================================
  // FORMAT HELPERS
  // =========================================================================
  function sleep(ms) { return new Promise(resolve => setTimeout(resolve, ms)); }

  function formatNumber(num) {
    if (num === null || num === undefined || isNaN(num)) return '0';
    return Number(num).toLocaleString();
  }

  function formatCompactNumber(num) {
    if (!num || isNaN(num)) return '0';
    const n = Math.abs(Number(num));
    if (n >= 1e9) return (num / 1e9).toFixed(1).replace(/\.0$/, '') + 'b';
    if (n >= 1e6) return (num / 1e6).toFixed(1).replace(/\.0$/, '') + 'm';
    if (n >= 1e3) return (num / 1e3).toFixed(0) + 'k';
    return String(num);
  }

  /** "15b" / "500m" / "250k" / "1,000,000" -> number. Empty / invalid -> 0. */
  function parseCompactNumber(str) {
    const s = String(str || '').trim().toLowerCase().replace(/[,$\s]/g, '');
    const m = s.match(/^(\d+(?:\.\d+)?)([kmbt]?)$/);
    if (!m) return 0;
    const mult = { '': 1, k: 1e3, m: 1e6, b: 1e9, t: 1e12 }[m[2]];
    return Math.round(Number(m[1]) * mult);
  }

  function formatRelativeTime(timestamp) {
    if (!timestamp) return 'Unknown';
    const seconds = Math.floor((Date.now() - timestamp) / 1000);
    if (seconds < 60) return 'Just now';
    const minutes = Math.floor(seconds / 60);
    if (minutes < 60) return `${minutes}m ago`;
    const hours = Math.floor(minutes / 60);
    if (hours < 24) return `${hours}h ago`;
    const days = Math.floor(hours / 24);
    if (days === 1) return 'Yesterday';
    return `${days}d ago`;
  }

  function fmt(v, digits = 1) {
    return v === null || v === undefined || isNaN(v) ? '?' : Number(v).toFixed(digits);
  }

  function escapeHtml(str) {
    if (str === null || str === undefined) return '';
    return String(str)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }

  function maskKey(k) { return '••••' + String(k).slice(-4); }

  function parseList(s) { return String(s || '').split(/[,\n]/).map(x => x.trim()).filter(Boolean); }

  /** "56303 (Elite & Insane), 8317" -> Set {56303, 8317} (first number of each entry). */
  function parseIds(s) {
    return new Set(parseList(s).map(x => Number((x.match(/\d+/) || [])[0])).filter(Boolean));
  }

  function shuffle(arr) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [arr[i], arr[j]] = [arr[j], arr[i]];
    }
    return arr;
  }

  /** Python's round(): halves go to the even neighbour, so band edges match find_recruits_with_snapshot.py. */
  function roundHalfEven(x) {
    const f = Math.floor(x);
    const d = x - f;
    if (Math.abs(d - 0.5) > 1e-9) return Math.round(x);
    return f % 2 === 0 ? f : f + 1;
  }

  function utcDate(tsSec) { return new Date(tsSec * 1000).toISOString().slice(0, 10); }

  function rankOrder(rank) { return RANK_ORDER[rank] ?? Object.keys(RANK_ORDER).length; }

  function tierOf(rank) { return String(rank || '').split(' ')[0]; }

  // =========================================================================
  // API KEY POOL & RATE LIMITER (per key OWNER) - same as a1ry Company Recruit
  // =========================================================================
  class ApiFatalError extends Error {}   // stop the scan
  class ApiSkipError extends Error {}    // this one lookup failed; carry on

  function activeKeys() { return apiKeys.filter(k => !k.off); }
  function ownerOf(k) { return k.ownerId ? `p${k.ownerId}` : `k${String(k.key).slice(-6)}`; }
  function hasAnyKey() { return activeKeys().length > 0; }

  function activeOwnerCount() {
    return new Set(activeKeys().map(ownerOf)).size;
  }

  function loadStamps() {
    const now = Date.now();
    let raw = {};
    try { raw = GM_getValue(KEYS.API_TIMESTAMPS, {}) || {}; } catch (e) { raw = {}; }
    if (Array.isArray(raw)) raw = {};
    const out = {};
    Object.keys(raw).forEach(o => {
      if (Array.isArray(raw[o])) {
        const list = raw[o].filter(t => typeof t === 'number' && now - t < 60000);
        if (list.length) out[o] = list;
      }
    });
    return out;
  }

  function saveStamps(stamps) {
    try { GM_setValue(KEYS.API_TIMESTAMPS, stamps); } catch (e) {}
  }

  function disableKey(k, reason) {
    const entry = apiKeys.find(x => x.key === k.key);
    if (entry) entry.off = reason;
    saveApiKeys();
    addLog(`API key ${maskKey(k.key)}${k.ownerName ? ` (${k.ownerName})` : ''} switched off: ${reason}`, 'error');
    renderKeysPanel();
  }

  /** Waits for a key whose owner has room, records the call, returns the key. */
  async function acquireKey() {
    while (true) {
      const keys = activeKeys();
      if (!keys.length) throw new ApiFatalError('No active API keys. Add or re-enable one under "API Keys".');
      const now = Date.now();
      const limit = Math.max(10, Math.min(100, Number(settings.maxCallsPerMinute) || 90));
      const gap = Math.max(Number(settings.scanDelayMs) || 0, Math.ceil(60000 / limit));
      const stamps = loadStamps();
      let best = null, bestLoad = Infinity, wait = Infinity;
      for (const k of keys) {
        const o = ownerOf(k);
        const list = stamps[o] || [];
        let w = Math.max(keyCoolUntil[k.key] || 0, ownerCoolUntil[o] || 0) - now;
        if (list.length >= limit) w = Math.max(w, list[0] + 60000 - now);
        if (list.length) w = Math.max(w, list[list.length - 1] + gap - now);
        if (w <= 0 && list.length < bestLoad) { best = k; bestLoad = list.length; }
        wait = Math.min(wait, Math.max(w, 0));
      }
      if (best) {
        const o = ownerOf(best);
        (stamps[o] = stamps[o] || []).push(now);
        saveStamps(stamps);
        return best;
      }
      if (wait > 15 * 60000) throw new ApiFatalError('All API keys are at their daily limit or cooling down. Try again later.');
      if (wait > 4000) updateStatusBanner(`Rate limiter: waiting ${Math.ceil(wait / 1000)}s for an API slot...`, 'warning');
      await sleep(Math.min(Math.max(wait + 25, 50), 30000));
    }
  }

  function httpGet(url, timeout) {
    return new Promise((resolve, reject) => {
      GM_xmlhttpRequest({
        method: 'GET',
        url,
        timeout,
        onload: res => resolve(res.responseText),
        onerror: () => reject(new Error('Network error calling Torn API')),
        ontimeout: () => reject(new Error('Torn API request timed out'))
      });
    });
  }

  async function httpGetJson(url) {
    const text = await httpGet(url, 15000);
    try { return JSON.parse(text); } catch (err) { throw new Error('Could not read the API response'); }
  }

  function buildUrl(path, key) {
    return `https://api.torn.com${path}${path.includes('?') ? '&' : '?'}key=${encodeURIComponent(key)}&comment=${API_COMMENT}`;
  }

  /**
   * Deals with an error object from the API for key k. Returns 'retry' (try again, maybe with
   * another key) or throws ApiFatalError (stop everything) / ApiSkipError (this lookup failed).
   */
  function handleApiError(err, k) {
    const code = Number(err.code);
    const msg = err.error || 'Unknown error';
    if (KEY_FATAL_CODES.includes(code)) {
      disableKey(k, `${code}: ${msg}`);
      if (!hasAnyKey()) throw new ApiFatalError(`All API keys are switched off. Last error (${code}): ${msg}`);
      return 'retry';
    }
    if (code === 5) { ownerCoolUntil[ownerOf(k)] = Date.now() + 65000; return 'retry'; }  // too many requests
    if (code === 14) { keyCoolUntil[k.key] = Date.now() + 3600000; return 'retry'; }     // daily read limit
    if (code === 15 || code === 17) return 'retry';                                       // temporary errors
    if (GLOBAL_FATAL_CODES.includes(code)) throw new ApiFatalError(`Torn API error (${code}): ${msg}`);
    throw new ApiSkipError(`Torn API error (${code}): ${msg}`);
  }

  /**
   * One API call using whichever key has room. path e.g. '/v2/faction/123/members'.
   * Throws ApiFatalError (stop everything) or ApiSkipError (this lookup failed).
   */
  async function apiGet(path) {
    let netFails = 0;
    for (let attempt = 0; attempt < 8; attempt++) {
      const k = await acquireKey();
      let data;
      try {
        data = await httpGetJson(buildUrl(path, k.key));
      } catch (err) {
        if (++netFails > 3) throw new ApiSkipError(err.message);
        await sleep(2000);
        continue;
      }
      if (data && data.error) {
        handleApiError(data.error, k);
        await sleep(1500);
        continue;
      }
      return data;
    }
    throw new ApiSkipError(`Torn API kept failing for ${path.split('?')[0]}`);
  }

  /** Like apiGet but returns null on a per-lookup failure (fatal errors still throw). */
  async function softApi(path) {
    try {
      return await apiGet(path);
    } catch (err) {
      if (err instanceof ApiFatalError) throw err;
      return null;
    }
  }

  /** Runs worker(item) over items with up to `concurrency` in flight; stops early when cont() is false. */
  async function runPool(items, worker, concurrency, cont) {
    let next = 0;
    let fatal = null;
    const n = Math.max(1, Math.min(concurrency, items.length));
    const runners = [];
    for (let r = 0; r < n; r++) {
      runners.push((async () => {
        while (next < items.length && !fatal && cont()) {
          const idx = next++;
          try {
            await worker(items[idx], idx);
          } catch (err) {
            if (err instanceof ApiFatalError) fatal = err;
            else {
              console.warn('[a1ry Faction Recruit] worker error', err);
              addLog(`Unexpected error: ${err.message}`, 'error');
            }
          }
        }
      })());
    }
    await Promise.all(runners);
    if (fatal) throw fatal;
  }

  function scanConcurrency() { return Math.max(1, Math.min(MAX_PARALLEL_OWNERS, activeOwnerCount())); }

  /** Calls /user/basic directly with a key to learn who owns it. Returns {id, name} or {error}. */
  async function probeKeyOwner(key) {
    try {
      const d = await httpGetJson(buildUrl('/user/?selections=basic', key));
      if (d && d.error) return { error: d.error, code: Number(d.error.code) };
      const id = Number(d.player_id || (d.profile && d.profile.id)) || 0;
      const name = d.name || (d.profile && d.profile.name) || '';
      return id ? { id, name } : { error: { error: 'No player id in response' } };
    } catch (err) {
      return { error: { error: err.message } };
    }
  }

  function recordDirectCall(k) {
    const stamps = loadStamps();
    const o = ownerOf(k);
    (stamps[o] = stamps[o] || []).push(Date.now());
    saveStamps(stamps);
  }

  /** Makes sure every active key has a known owner (needed to rate-limit per player). */
  async function ensureKeyOwners() {
    const unknown = activeKeys().filter(k => !k.ownerId);
    for (const k of unknown) {
      recordDirectCall(k);
      const r = await probeKeyOwner(k.key);
      if (r.id) {
        k.ownerId = r.id;
        k.ownerName = r.name;
      } else if (r.code && KEY_FATAL_CODES.includes(r.code)) {
        k.off = `${r.code}: ${r.error.error}`;
        addLog(`API key ${maskKey(k.key)} switched off: ${k.off}`, 'error');
      }
      await sleep(400);
    }
    if (unknown.length) { saveApiKeys(); renderKeysPanel(); }
    if (!hasAnyKey()) throw new ApiFatalError('No working API key. Open "API Keys" to add or test keys.');
  }

  // =========================================================================
  // FACTION HALL OF FAME
  // =========================================================================
  /**
   * Pages through /torn/factionhof?cat=rank from the top until past plain Bronze.
   * API quirks (Sep 2026): offset is rounded down to a multiple of limit, so only whole pages are
   * requested; `position` is shared by a whole division, so `place` (row number) is used instead.
   */
  async function fetchHof() {
    const out = [];
    for (let offset = 0; offset < 20000; offset += PAGE_SIZE) {
      updateStatusBanner(`Loading faction Hall of Fame (rows ${formatNumber(offset + 1)}–${formatNumber(offset + PAGE_SIZE)})...`, 'info');
      const d = await apiGet(`/v2/torn/factionhof?cat=rank&limit=${PAGE_SIZE}&offset=${offset}`);
      const page = (d && d.factionhof) || [];
      page.forEach((e, i) => {
        if (!SCANNABLE_RANKS.includes(e.rank)) return;
        out.push({
          place: offset + i + 1,
          position: e.position,
          id: Number(e.id),
          name: e.name,
          rank: e.rank,
          members: e.members,
          respect: e.values && e.values.respect !== undefined && e.values.respect !== null ? Number(e.values.respect) : null
        });
      });
      if (page.length < PAGE_SIZE) break;
      if (rankOrder(page[page.length - 1].rank) > LOWEST_RANK_ORDER) break;
    }
    if (!out.length) throw new ApiSkipError('The faction Hall of Fame came back empty.');
    hofCache = { fetchedAt: Date.now(), factions: out };
    GM_setValue(KEYS.HOF, hofCache);
    const counts = {};
    out.forEach(f => { counts[f.rank] = (counts[f.rank] || 0) + 1; });
    addLog(`Faction Hall of Fame loaded: ${out.length} factions (${SCANNABLE_RANKS.filter(r => counts[r]).map(r => `${r} ${counts[r]}`).join(', ')}).`, 'success');
    renderDivisionGrid();
    updateSelectionSummary();
  }

  async function ensureHof(force = false) {
    if (!force && hofCache && hofCache.factions && hofCache.factions.length && Date.now() - hofCache.fetchedAt < HOF_TTL_MS) return;
    await fetchHof();
  }

  async function reloadHof() {
    if (!hasAnyKey()) { openKeysPanel(); showToast('Add an API key first.'); return; }
    if (isScanning) { showToast('Pause the scan first.'); return; }
    try {
      await ensureKeyOwners();
      await ensureHof(true);
      updateStatusBanner('Faction Hall of Fame reloaded.', 'success');
    } catch (e) {
      updateStatusBanner(`Could not load the faction Hall of Fame: ${e.message}`, 'error');
    }
  }

  function factionExclusion(f, excludedIds, keywords) {
    if (excludedIds.has(f.id)) return 'ID';
    const name = String(f.name || '').toLowerCase();
    const k = keywords.find(kw => name.includes(kw.toLowerCase()));
    if (k) return `name contains "${k}"`;
    const cap = Number(settings.maxFactionRespect) || 0;
    if (cap > 0 && f.respect !== null && f.respect > cap) return 'respect';
    return null;
  }

  /**
   * Factions for a run: chosen divisions -> faction filters -> % band of each division by HoF
   * place, counted from the bottom (0 = lowest placed) -> optional random pick -> respect desc.
   * With sample = false the random pick isn't made (for the live summary).
   */
  function selectFactions(sample = true) {
    const res = { matched: 0, removed: 0, banded: 0, picked: [], pickCount: 0, divisions: [] };
    if (!hofCache || !hofCache.factions) return res;
    const wanted = new Set(settings.ranks);
    const excludedIds = parseIds(settings.excludedFactionIds);
    const keywords = parseList(settings.excludedFactionKeywords);
    const matched = hofCache.factions.filter(f => wanted.has(f.rank));
    res.matched = matched.length;
    const kept = matched.filter(f => !factionExclusion(f, excludedIds, keywords));
    res.removed = matched.length - kept.length;

    const start = Math.max(0, Math.min(100, Number(settings.bandStart) || 0));
    const end = Math.max(start, Math.min(100, Number(settings.bandEnd) || 0));
    let banded = [];
    SCANNABLE_RANKS.filter(r => wanted.has(r)).forEach(rank => {
      const fromBottom = kept.filter(f => f.rank === rank)
        .sort((a, b) => (b.place - a.place) || ((a.respect || 0) - (b.respect || 0)));
      const n = fromBottom.length;
      const slice = fromBottom.slice(roundHalfEven(n * start / 100), roundHalfEven(n * end / 100));
      res.divisions.push({ rank, total: n, band: slice.length });
      banded = banded.concat(slice);
    });
    res.banded = banded.length;
    const max = Number(settings.maxFactions) || 0;
    res.pickCount = max > 0 ? Math.min(max, banded.length) : banded.length;
    if (sample) {
      let picked = banded.slice();
      if (max > 0 && picked.length > max) picked = shuffle(picked).slice(0, max);
      res.picked = picked.sort((a, b) => (b.respect || 0) - (a.respect || 0));
    }
    return res;
  }

  function selectionDescription() {
    const ranks = SCANNABLE_RANKS.filter(r => settings.ranks.includes(r));
    // Collapse whole tiers ("Silver III, Silver II, Silver I, Silver" -> "Silver (all)")
    const parts = [];
    TIERS.forEach(t => {
      const divs = DIVISIONS.map(d => t + d).filter(r => ranks.includes(r));
      if (divs.length === DIVISIONS.length) parts.push(`${t} (all)`);
      else parts.push(...divs);
    });
    const max = Number(settings.maxFactions) || 0;
    return `${parts.join(', ') || 'no divisions'} · band ${Number(settings.bandStart) || 0}–${Number(settings.bandEnd) || 0}%` +
      (max > 0 ? ` · random ${max}` : '');
  }

  // =========================================================================
  // CONTACTS & PER-FACTION CAP
  // =========================================================================
  function cooldownMs() { return Math.max(1, Number(settings.cooldownDays) || 90) * 86400000; }

  function getContactStatus(playerId) {
    const c = contactsDb[String(playerId)];
    if (!c) return { isContacted: false, isOnCooldown: false, contact: null };
    const onCooldown = c.status === 'joined' || Date.now() - (c.contactedAt || 0) < cooldownMs();
    return { isContacted: true, isOnCooldown: onCooldown, contact: c };
  }

  /** {factionId: Set(playerIds)} of everyone ever contacted from each faction, plus current targets. */
  function factionUsageMap() {
    const m = {};
    const add = (fid, id) => { if (!fid) return; (m[fid] = m[fid] || new Set()).add(String(id)); };
    Object.values(contactsDb).forEach(c => add(Number(c.factionId), c.id));
    targets.forEach(t => add(Number(t.factionId), t.id));
    return m;
  }

  function factionUsage(fid, map) {
    const s = (map || factionUsageMap())[Number(fid)];
    return s ? s.size : 0;
  }

  function factionCap() { return Math.max(0, Number(settings.perFactionCap) || 0); }

  // =========================================================================
  // SNAPSHOT PLAYTIME GATE
  // =========================================================================
  /** Minimal RFC 4180 CSV reader: calls onRow(fields) for every row (quoted fields may hold commas / newlines). */
  function parseCsv(text, onRow) {
    const n = text.length;
    let i = 0;
    while (i < n) {
      const fields = [];
      while (true) {
        let val;
        if (text.charCodeAt(i) === 34) {           // quoted field
          let j = i + 1;
          val = '';
          while (j < n) {
            const q = text.indexOf('"', j);
            if (q < 0) { val += text.slice(j); j = n; break; }
            val += text.slice(j, q);
            if (text.charCodeAt(q + 1) === 34) { val += '"'; j = q + 2; } else { j = q + 1; break; }
          }
          i = j;
          while (i < n) {                           // skip anything between the closing quote and the separator
            const c = text.charCodeAt(i);
            if (c === 44 || c === 10 || c === 13) break;
            i++;
          }
        } else {
          let j = i;
          while (j < n) {
            const c = text.charCodeAt(j);
            if (c === 44 || c === 10 || c === 13) break;
            j++;
          }
          val = text.slice(i, j);
          i = j;
        }
        fields.push(val);
        if (text.charCodeAt(i) === 44) { i++; continue; }
        if (text.charCodeAt(i) === 13) i++;
        if (text.charCodeAt(i) === 10) i++;
        break;
      }
      onRow(fields);
    }
  }

  /** Snapshot CSV text -> Map(player id -> lifetime time_played seconds). */
  function snapshotPlaytime(text) {
    const map = new Map();
    let idIdx = -1, tpIdx = -1, header = true;
    parseCsv(text, f => {
      if (header) {
        header = false;
        idIdx = f.indexOf('id');
        tpIdx = f.indexOf('time_played');
        if (idIdx < 0 || tpIdx < 0) throw new ApiSkipError('The snapshot has no id / time_played columns.');
        return;
      }
      const id = Number(f[idIdx]);
      const tp = Number(f[tpIdx]);
      if (id && f[tpIdx] !== '' && Number.isFinite(tp)) map.set(id, tp);
    });
    return map;
  }

  /** Downloads /user/snapshot for the UTC date of tsSec (CSV text; errors come back as JSON). */
  async function fetchSnapshotText(tsSec) {
    let last = null;
    for (let attempt = 0; attempt < 6; attempt++) {
      const k = await acquireKey();
      let text;
      try {
        text = await httpGet(buildUrl(`/v2/user/snapshot?timestamp=${tsSec}`, k.key), 180000);
      } catch (err) {
        last = err;
        await sleep(3000);
        continue;
      }
      const head = String(text || '').trimStart();
      if (head.startsWith('{')) {
        let err = null;
        try { err = JSON.parse(head).error; } catch (e) {}
        if (!err) throw new ApiSkipError(`Snapshot ${utcDate(tsSec)}: unexpected response`);
        handleApiError(err, k);   // throws unless worth retrying
        await sleep(1500);
        continue;
      }
      return text;
    }
    throw new ApiSkipError(`Couldn't get the ${utcDate(tsSec)} snapshot${last ? ` (${last.message})` : ''}`);
  }

  function encodeMinutes(map) {
    const parts = [];
    map.forEach((m, id) => parts.push(`${id}:${Math.round(m * 10) / 10}`));
    return parts.join(',');
  }

  function decodeMinutes(str) {
    const map = new Map();
    String(str || '').split(',').forEach(p => {
      const c = p.indexOf(':');
      if (c > 0) map.set(Number(p.slice(0, c)), Number(p.slice(c + 1)));
    });
    return map;
  }

  /**
   * Average minutes played per day over the last snapshotDays for every player in both
   * snapshots. Downloaded once per UTC day (and per snapshotDays setting), cached after that.
   */
  async function ensureSnapshot() {
    const days = Math.max(1, Math.min(30, Number(settings.snapshotDays) || 30));
    const nowSec = Math.floor(Date.now() / 1000);
    const key = `${utcDate(nowSec)}_${days}`;
    if (snapshotMem && snapshotMem.key === key) return snapshotMem;
    const cached = GM_getValue(KEYS.SNAPSHOT, null);
    if (cached && cached.key === key && cached.data) {
      snapshotMem = { key, nowDate: cached.nowDate, oldDate: cached.oldDate, days, map: decodeMinutes(cached.data) };
      return snapshotMem;
    }

    let nowTs = nowSec;
    let nowText;
    updateStatusBanner(`Downloading today's player snapshot (~9 MB)...`, 'info');
    try {
      nowText = await fetchSnapshotText(nowTs);
    } catch (err) {
      if (err instanceof ApiFatalError) throw err;
      addLog(`Today's snapshot isn't available (${err.message}); using yesterday's.`, 'warning');
      nowTs -= 86400;
      nowText = await fetchSnapshotText(nowTs);
    }
    const nowMap = snapshotPlaytime(nowText);
    nowText = null;
    const oldTs = nowTs - days * 86400;
    updateStatusBanner(`Downloading the player snapshot from ${days} days ago (~9 MB)...`, 'info');
    const oldMap = snapshotPlaytime(await fetchSnapshotText(oldTs));

    const minutes = new Map();
    nowMap.forEach((secs, id) => {
      const old = oldMap.get(id);
      if (old !== undefined) minutes.set(id, (secs - old) / 60 / days);
    });
    snapshotMem = { key, nowDate: utcDate(nowTs), oldDate: utcDate(oldTs), days, map: minutes };
    try {
      GM_setValue(KEYS.SNAPSHOT, { key, nowDate: snapshotMem.nowDate, oldDate: snapshotMem.oldDate, days, data: encodeMinutes(minutes) });
    } catch (e) {
      console.warn('[a1ry Faction Recruit] could not cache the snapshot', e);
    }
    const thr = Number(settings.snapshotMinPerDay) || 0;
    let over = 0;
    minutes.forEach(m => { if (m > thr) over++; });
    addLog(`Snapshots ${snapshotMem.oldDate} → ${snapshotMem.nowDate}: ${formatNumber(nowMap.size)} / ${formatNumber(oldMap.size)} players, ` +
      `${formatNumber(minutes.size)} in both, ${formatNumber(over)} over ${thr} min/day.`, 'success');
    return snapshotMem;
  }

  // =========================================================================
  // SCAN ENGINE
  // =========================================================================
  const SKIP_LABELS = {
    blacklist: 'blacklisted',
    contacted: 'contacted / joined',
    listed: 'already listed',
    recent: 'checked recently',
    position: 'position',
    days: 'days in faction',
    level: 'level',
    inactive: 'inactive',
    snapshot: 'snapshot playtime',
    young: `account too young`,
    networth: 'networth',
    playtime: 'playtime',
    xanax: 'xanax',
    travel: 'travel',
    error: 'lookup failed',
    factionCapped: 'factions at cap',
    factionError: 'factions failed'
  };

  function bumpSkip(reason) { skipCounts[reason] = (skipCounts[reason] || 0) + 1; }

  function skipSummary() {
    const parts = Object.keys(skipCounts).filter(k => skipCounts[k] > 0).map(k => `${formatNumber(skipCounts[k])} ${SKIP_LABELS[k] || k}`);
    return parts.length ? `Skipped: ${parts.join(', ')}.` : '';
  }

  function resetSession() {
    session = { factions: 0, members: 0, statsChecked: 0, found: 0, startedAt: Date.now() };
    skipCounts = {};
  }
  resetSession();

  function runProgress() {
    if (!runState) return { done: 0, total: 0, left: 0 };
    const total = runState.queue.length;
    const done = runState.queue.filter(f => runState.done[f.id] !== undefined).length;
    return { done, total, left: total - done };
  }

  function runUnfinished() { return !!(runState && !runState.finishedAt && runProgress().left > 0); }

  function sessionSummary() {
    const p = runProgress();
    return `Run: ${p.done}/${p.total} factions. This session: ${session.factions} factions, ${formatNumber(session.members)} members, ` +
      `${formatNumber(session.statsChecked)} stats checks, ${session.found} targets. ${skipSummary()}`;
  }

  function startScan() {
    if (!hasAnyKey()) {
      openKeysPanel();
      showToast('Add at least one API key first.');
      return;
    }
    if (isScanning) return;
    if (!isPaused) resetSession();
    isScanning = true;
    isPaused = false;
    scanGoalHit = false;
    updateControlButtons();
    runScan();
  }

  function pauseScan() {
    if (!isScanning) return;
    isPaused = true;
    isScanning = false;
    updateControlButtons();
    addLog('Scan paused. The run is saved; Resume picks it up again.', 'warning');
    updateStatusBanner(`Paused. ${sessionSummary()}`, 'warning');
  }

  function stopScan(reason, type = 'success') {
    isScanning = false;
    isPaused = false;
    updateControlButtons();
    const msg = `${reason} ${sessionSummary()}`;
    addLog(msg, type);
    updateStatusBanner(msg, type);
    updateProgressBar();
    updateSelectionSummary();
  }

  function newRun() {
    if (isScanning) { showToast('Pause the scan first.'); return; }
    const p = runProgress();
    if (runUnfinished() && p.done > 0 && !confirm(`Discard the current run (${p.done}/${p.total} factions done) and start a new one from the current settings?`)) return;
    runState = null;
    saveRun();
    isPaused = false;
    startScan();
  }

  function buildRun() {
    const sel = selectFactions(true);
    if (!sel.picked.length) {
      throw new ApiSkipError(settings.ranks.length ? 'No factions match the current selection (divisions / band / exclusions).' : 'Tick at least one HoF division.');
    }
    const usage = factionUsageMap();
    const cap = factionCap();
    const open = cap > 0 ? sel.picked.filter(f => factionUsage(f.id, usage) < cap) : sel.picked;
    if (!open.length) throw new ApiSkipError(`All ${sel.picked.length} selected factions are already at the cap of ${cap}.`);
    runState = {
      createdAt: Date.now(),
      desc: selectionDescription(),
      queue: open.map(f => ({ id: f.id, name: f.name, rank: f.rank, respect: f.respect, members: f.members, place: f.place })),
      done: {},
      finishedAt: null
    };
    saveRun();
    addLog(`New run: ${runState.desc} → ${sel.matched} factions, ${sel.removed} excluded, ${sel.banded} in band` +
      (sel.picked.length < sel.banded ? `, ${sel.picked.length} picked at random` : '') +
      (open.length < sel.picked.length ? `, ${sel.picked.length - open.length} already at cap` : '') +
      ` → ${open.length} to scan.`, 'info');
  }

  /** Free checks from the members list. Returns a skip reason or null. */
  function freeReject(m, ctx) {
    const id = Number(m.id);
    if (blacklistDb[id]) return 'blacklist';
    if (getContactStatus(id).isOnCooldown) return 'contacted';
    if (targets.some(t => Number(t.id) === id)) return 'listed';
    const chk = checkedDb[id];
    if (chk && Date.now() - (chk.ts || 0) < ctx.recheckMs) return 'recent';
    const pos = String(m.position || '').toLowerCase();
    if (ctx.positionKeywords.some(k => pos.includes(k))) return 'position';
    const days = Number(m.days_in_faction) || 0;
    const minD = Number(settings.minDaysInFaction) || 0;
    const maxD = Number(settings.maxDaysInFaction) || 0;
    if (days < minD || (maxD > 0 && days > maxD)) return 'days';
    const level = Number(m.level) || 0;
    if ((Number(settings.minLevel) > 0 && level < Number(settings.minLevel)) || (Number(settings.maxLevel) > 0 && level > Number(settings.maxLevel))) return 'level';
    const maxInactiveSec = (Number(settings.maxInactivityHours) || 0) * 3600;
    const lastTs = Number(m.last_action && m.last_action.timestamp) || 0;
    if (maxInactiveSec > 0 && lastTs && ctx.nowTs - lastTs > maxInactiveSec) return 'inactive';
    if (ctx.snap) {
      const mins = ctx.snap.get(id);
      if (mins === undefined || mins <= (Number(settings.snapshotMinPerDay) || 0)) return 'snapshot';
    }
    return null;
  }

  /** {stat: value} at the nearest available date to tsSec ({} if the account didn't exist yet). */
  async function statsAt(id, tsSec) {
    const d = await apiGet(`/v2/user/${id}/personalstats?stat=${STAT_NAMES.join(',')}&timestamp=${tsSec}`);
    const list = d && d.personalstats;
    const out = {};
    if (Array.isArray(list)) list.forEach(r => { if (r && r.name) out[r.name] = Number(r.value) || 0; });
    return out;
  }

  /** The two personalstats calls and the activity checks. Returns the target object, or null. */
  async function checkMember(m, f, ctx) {
    const id = Number(m.id);
    session.statsChecked++;
    let now, base;
    try {
      [now, base] = await Promise.all([statsAt(id, ctx.nowTs), statsAt(id, ctx.baseTs)]);
    } catch (err) {
      if (err instanceof ApiFatalError) throw err;
      bumpSkip('error');
      addLog(`Stats lookup failed for ${m.name} [${id}]: ${err.message}`, 'error');
      return null;
    }
    const period = ctx.periodDays;
    const remember = (reason, text) => {
      bumpSkip(reason);
      checkedDb[id] = { ts: Date.now(), reason: text, name: m.name, factionId: f.id };
      saveCheckedSoon();
      return null;
    };
    if (!Object.keys(base).length) return remember('young', `account younger than ${period} days`);

    const networth = now.networth || 0;
    const xanPerDay = ((now.xantaken || 0) - (base.xantaken || 0)) / period;
    const playMinPerDay = ((now.timeplayed || 0) - (base.timeplayed || 0)) / 60 / period;
    const travelsPerDay = ((now.traveltimes || 0) - (base.traveltimes || 0)) / period;
    const travelHoursPerDay = ((now.timespenttraveling || 0) - (base.timespenttraveling || 0)) / 3600 / period;

    const fails = [];
    const minNw = Number(settings.minNetworth) || 0;
    const maxNw = Number(settings.maxNetworth) || 0;
    if (networth < minNw || (maxNw > 0 && networth > maxNw)) fails.push(['networth', `networth ${formatCompactNumber(networth)}`]);
    const minPlay = Number(settings.minPlaytime) || 0;
    if (minPlay > 0 && !(playMinPerDay > minPlay)) fails.push(['playtime', `playtime ${Math.round(playMinPerDay)} min/day`]);
    const minXan = Number(settings.minXanax) || 0;
    if (minXan > 0 && !(xanPerDay > minXan)) fails.push(['xanax', `xanax ${fmt(xanPerDay, 2)}/day`]);
    const minTrav = Number(settings.minTravels) || 0;
    if (minTrav > 0 && !(travelsPerDay > minTrav)) fails.push(['travel', `travel ${fmt(travelsPerDay, 2)} trips/day`]);
    if (fails.length) return remember(fails[0][0], fails.map(x => x[1]).join('; '));

    const cs = getContactStatus(id);
    const target = {
      id,
      name: m.name,
      level: Number(m.level) || 0,
      factionId: f.id,
      factionName: f.name,
      factionRank: f.rank,
      factionRespect: f.respect,
      position: m.position || '',
      daysInFaction: Number(m.days_in_faction) || 0,
      lastActionTs: (Number(m.last_action && m.last_action.timestamp) || 0) * 1000,
      snapshotMinPerDay: ctx.snap ? ctx.snap.get(id) : null,
      periodDays: period,
      networth,
      xanPerDay,
      playMinPerDay,
      travelsPerDay,
      travelHoursPerDay,
      previousContactedAt: cs.contact ? cs.contact.contactedAt : null,
      notes: cs.contact ? (cs.contact.notes || '') : '',
      foundAt: Date.now()
    };
    targets.unshift(target);
    saveTargets();
    session.found++;
    renderCandidatesList();
    updateCandidateCounters();
    addLog(`Target: ${m.name} [${id}] of ${f.name} (${f.rank}) – xanax ${fmt(xanPerDay, 2)}/d, play ${Math.round(playMinPerDay)} min/d, ` +
      `travel ${fmt(travelsPerDay, 2)}/d, NW ${formatCompactNumber(networth)}`, 'target');
    const goal = Number(settings.stopCandidateCount) || 0;
    if (goal > 0 && targets.length >= goal) scanGoalHit = true;
    return target;
  }

  function markFactionDone(fid, found) {
    if (!runState) return;
    runState.done[fid] = found;
    saveRun();
    updateProgressBar();
  }

  // =========================================================================
  // FACTION LEADER WARNING
  // =========================================================================
  function leaderFresh(fid) {
    const l = leaderCache[fid];
    return !!(l && Date.now() - (l.ts || 0) < LEADER_TTL_MS);
  }

  /**
   * Leader's name, level (from the members list, free) and networth (1 personalstats call), cached
   * per faction for 3 days. The leader is the member whose position is "Leader"; if none is, the
   * leader_id from /faction/basic (1 call) is looked up in the list. members: the faction's member
   * list if already fetched, else it is fetched (1 call).
   */
  async function ensureLeader(fid, members) {
    if (leaderFresh(fid)) return leaderCache[fid];
    if (!members) {
      const d = await apiGet(`/v2/faction/${fid}/members`);
      members = Array.isArray(d.members) ? d.members : Object.values(d.members || {});
    }
    let leader = members.find(m => String(m.position || '').trim().toLowerCase() === 'leader');
    if (!leader) {
      const b = await apiGet(`/v2/faction/${fid}/basic`);
      const lid = Number(b && b.basic && b.basic.leader_id);
      leader = members.find(m => Number(m.id) === lid) || (lid ? { id: lid, name: `#${lid}`, level: null } : null);
    }
    if (!leader) throw new ApiSkipError('no leader found');
    const stats = await statsAt(Number(leader.id), Math.floor(Date.now() / 1000));
    leaderCache[fid] = {
      id: Number(leader.id),
      name: leader.name,
      level: leader.level === null || leader.level === undefined ? null : Number(leader.level),
      networth: stats.networth === undefined ? null : stats.networth,
      ts: Date.now()
    };
    saveLeaders();
    return leaderCache[fid];
  }

  /** Reasons the faction's leader is above the warning limits ([] if not, or unknown). */
  function leaderWarnings(fid) {
    const l = leaderCache[fid];
    if (!l) return [];
    const out = [];
    const lvl = Number(settings.leaderWarnLevel) || 0;
    const nw = Number(settings.leaderWarnNetworth) || 0;
    if (lvl > 0 && l.level !== null && l.level > lvl) out.push(`level ${l.level}`);
    if (nw > 0 && l.networth !== null && l.networth > nw) out.push(`networth $${formatCompactNumber(l.networth)}`);
    return out;
  }

  /** "Check leader" button on a card: fills the cache for that faction. */
  async function checkLeaderNow(fid, btn) {
    if (!hasAnyKey()) { openKeysPanel(); showToast('Add an API key first.'); return; }
    if (btn) { btn.disabled = true; btn.textContent = 'Checking...'; }
    try {
      await ensureKeyOwners();
      delete leaderCache[fid];
      const l = await ensureLeader(Number(fid));
      addLog(`Leader of faction ${fid}: ${l.name} [${l.id}], level ${l.level ?? '?'}, networth ${l.networth === null ? '?' : formatCompactNumber(l.networth)}.`, 'info');
    } catch (e) {
      showToast(`Could not check the leader: ${e.message}`);
    }
    renderTabContent();
  }

  /** One faction: cap check -> members -> free filters -> shuffled stats checks until the cap is reached. */
  async function scanFaction(f, ctx, cont) {
    const cap = factionCap();
    let used = factionUsage(f.id);
    const p = runProgress();
    const tag = `[${p.done + 1}/${p.total}] ${f.name}`;
    if (cap > 0 && used >= cap) {
      bumpSkip('factionCapped');
      markFactionDone(f.id, 0);
      return;
    }
    updateStatusBanner(`${tag}: fetching members... | Targets this session: ${session.found}`, 'info');
    const d = await softApi(`/v2/faction/${f.id}/members`);
    if (!cont()) return;
    if (!d) {
      bumpSkip('factionError');
      addLog(`${f.name} [${f.id}]: couldn't fetch members, skipped for now (retried on the next resume).`, 'error');
      return;
    }
    const members = Array.isArray(d.members) ? d.members : Object.values(d.members || {});
    session.members += members.length;
    const pool = [];
    members.forEach(m => {
      const reason = freeReject(m, ctx);
      if (reason) bumpSkip(reason);
      else pool.push(m);
    });
    shuffle(pool);

    let found = 0, checked = 0;
    for (const m of pool) {
      if (!cont()) return;   // faction stays undone; redone on resume (finds so far are kept)
      if (cap > 0 && used >= cap) break;
      checked++;
      updateStatusBanner(`${tag}: checking ${checked}/${pool.length} | Targets this session: ${session.found}`, 'info');
      if (await checkMember(m, f, ctx)) {
        used++;
        found++;
        if (found === 1 && !leaderFresh(f.id)) {
          try {
            const l = await ensureLeader(f.id, members);
            const warn = leaderWarnings(f.id);
            if (warn.length) addLog(`Warning: ${f.name}'s leader ${l.name} [${l.id}] has ${warn.join(' and ')}.`, 'warning');
            renderCandidatesList();
          } catch (err) {
            if (err instanceof ApiFatalError) throw err;
            addLog(`${f.name}: couldn't check the leader (${err.message}); use "Check leader" on the card.`, 'warning');
          }
        }
      }
    }
    session.factions++;
    markFactionDone(f.id, found);
    addLog(`${tag} (${f.rank}): ${members.length} members, ${pool.length} past free filters, ${checked} checked, ${found} found` +
      (cap > 0 ? ` (cap ${used}/${cap})` : '') + '.', found ? 'success' : 'info');
  }

  async function runScan() {
    const gen = ++scanGen;
    const cont = () => isScanning && !isPaused && !scanGoalHit && gen === scanGen;
    let ctx;
    try {
      await ensureKeyOwners();
      await ensureHof(false);
      if (!runUnfinished()) buildRun();
      updateControlButtons();
      updateSelectionSummary();
      if (settings.snapshotGate) await ensureSnapshot();
      const nowTs = Math.floor(Date.now() / 1000);
      const periodDays = Math.max(1, Number(settings.periodDays) || 60);
      ctx = {
        nowTs,
        periodDays,
        baseTs: nowTs - periodDays * 86400,
        snap: settings.snapshotGate ? snapshotMem.map : null,
        recheckMs: Math.max(0, Number(settings.recheckDays) || 0) * 86400000,
        positionKeywords: parseList(settings.excludedPositionKeywords).map(k => k.toLowerCase())
      };
    } catch (err) {
      if (gen === scanGen) stopScan(`Cannot start: ${err.message}`, 'error');
      return;
    }
    if (!cont()) return;

    const p = runProgress();
    addLog(`Scanning ${p.left} of ${p.total} factions with ${activeKeys().length} key(s) / ${activeOwnerCount()} owner(s)...`, 'info');
    const remaining = runState.queue.filter(f => runState.done[f.id] === undefined);
    try {
      await runPool(remaining, f => scanFaction(f, ctx, cont), scanConcurrency(), cont);
    } catch (err) {
      if (gen !== scanGen) return;
      stopScan(`Stopped: ${err.message}`, 'error');
      return;
    }
    saveChecked();
    if (gen !== scanGen || isPaused) return;
    if (scanGoalHit) {
      stopScan(`Target goal reached (${targets.length} targets).`);
      return;
    }
    if (runProgress().left === 0) {
      runState.finishedAt = Date.now();
      saveRun();
      stopScan('Run complete: every faction scanned.');
    } else {
      stopScan(`Stopped with ${runProgress().left} factions left (some lookups failed); Resume retries them.`, 'warning');
    }
  }

  // =========================================================================
  // ACTIONS: CONTACT, NOTE, BLACKLIST, DISMISS, EXPORT
  // =========================================================================
  function removeTarget(id) {
    const sid = String(id);
    targets = targets.filter(t => String(t.id) !== sid);
    saveTargets();
  }

  function markAsContacted(t, method) {
    const id = String(t.id);
    const prev = contactsDb[id] || {};
    const pick = key => (t[key] !== undefined && t[key] !== null && t[key] !== '' ? t[key] : (prev[key] ?? null));
    contactsDb[id] = {
      id: Number(t.id),
      name: t.name || prev.name,
      factionId: pick('factionId'),
      factionName: pick('factionName'),
      factionRank: pick('factionRank'),
      position: pick('position'),
      level: pick('level'),
      networth: pick('networth'),
      xanPerDay: pick('xanPerDay'),
      playMinPerDay: pick('playMinPerDay'),
      travelsPerDay: pick('travelsPerDay'),
      firstContactedAt: prev.firstContactedAt || prev.contactedAt || Date.now(),
      contactedAt: Date.now(),
      contactCount: (prev.contactCount || 0) + 1,
      method,
      notes: t.notes || prev.notes || '',
      status: prev.status === 'joined' ? 'joined' : 'contacted'
    };
    saveContacts();
    removeTarget(id);
    renderTabContent();
    updateCandidateCounters();
    updateSelectionSummary();
    addLog(`Contacted ${t.name} [${id}] of ${t.factionName || '?'} via ${method}.`, 'success');
  }

  // ---- Chat / mail (same approach as a1ry Company Recruit / HoF Scouter) ----
  function safelyClickElement(el) {
    if (!el) return false;
    try {
      el.dispatchEvent(new MouseEvent('mousedown', { bubbles: true, cancelable: true }));
      el.dispatchEvent(new MouseEvent('mouseup', { bubbles: true, cancelable: true }));
      el.click();
      return true;
    } catch (err) {
      try { el.click(); return true; } catch (e2) { return false; }
    }
  }

  function findProfileChatButton() {
    const els = Array.from(document.querySelectorAll('button, a, [role="button"], div[tabindex="0"]'));
    const attrs = el => [
      el.getAttribute('title'), el.getAttribute('aria-label'), el.getAttribute('data-title'),
      el.getAttribute('data-original-title'), el.getAttribute('data-tooltip')
    ].filter(Boolean).join(' ').toLowerCase();
    for (const el of els) {
      if ((attrs(el) + ' ' + (el.getAttribute('data-placeholder') || '') + ' ' + (el.textContent || '')).toLowerCase().includes('initiate a chat')) return el;
    }
    for (const el of els) {
      const text = attrs(el);
      if (text.includes('chat with') && !text.includes('mail') && !text.includes('message')) return el;
    }
    const mailBtn = document.querySelector(
      'a[href*="messages.php#/p=compose"], a[href*="messages.php?p=compose"], ' +
      '[title*="Send a message" i], [aria-label*="Send a message" i], [data-original-title*="Send a message" i]'
    );
    if (mailBtn && mailBtn.parentElement) {
      const sibling = mailBtn.nextElementSibling;
      if (sibling && (sibling.tagName === 'BUTTON' || sibling.tagName === 'A' || sibling.getAttribute('role') === 'button')) return sibling;
    }
    return document.querySelector(
      '[class*="profile"] [class*="chat" i], [class*="action"] [class*="chat" i], ' +
      '.profile-action-icons [class*="chat" i], .profile-button-chat'
    );
  }

  function triggerChat(t) {
    const userId = String(t.id);
    const userName = t.name || 'Player';
    markAsContacted(t, 'chat');

    // 1. An existing dock panel for this user: click it
    const existing = document.getElementById(`chat_panel_button:${userId}`) ||
      document.querySelector(`[id*="chat_panel_button:${userId}"]`);
    if (existing) safelyClickElement(existing);

    // 2. On their profile page: the native chat button
    if (window.location.pathname.includes('profiles.php') && window.location.search.includes(`XID=${userId}`)) {
      const nativeBtn = findProfileChatButton();
      if (nativeBtn) safelyClickElement(nativeBtn);
    }

    // 3. Torn's chat listens on window for 'chat.openChannel' and opens the DM
    const payload = { userId, nickname: userName, sourceElementId: undefined };
    const win = typeof unsafeWindow !== 'undefined' ? unsafeWindow : window;
    try {
      const Ctor = win.CustomEvent || window.CustomEvent || CustomEvent;
      win.dispatchEvent(new Ctor('chat.openChannel', { detail: payload, bubbles: true, cancelable: true }));
    } catch (e1) {
      console.warn('afr: unsafeWindow chat dispatch error', e1);
    }
    if (window !== win) {
      try { window.dispatchEvent(new CustomEvent('chat.openChannel', { detail: payload, bubbles: true, cancelable: true })); } catch (e2) {}
    }
    try { document.dispatchEvent(new CustomEvent('chat.openChannel', { detail: payload, bubbles: true, cancelable: true })); } catch (e3) {}

    // 4. Focus the chat textarea once it mounts
    let tries = 0;
    const iv = setInterval(() => {
      tries++;
      const input = document.querySelector(
        `[id*="${userId}"] textarea, #chatRoot textarea, [id^="private-"] textarea, .chat-box textarea, [class*="chat" i] textarea`
      );
      if (input) { clearInterval(iv); input.focus(); } else if (tries >= 20) clearInterval(iv);
    }, 150);

    showToast(`Opened chat with ${userName}. Moved to Contacted.`);
  }

  function triggerMail(t) {
    markAsContacted(t, 'mail');
    let url = `https://www.torn.com/messages.php#/p=compose&XID=${Number(t.id)}`;
    if (settings.mailSubject) url += `&subject=${encodeURIComponent(settings.mailSubject)}`;
    window.open(url, '_blank');
    showToast(`Opened mail to ${t.name}. Moved to Contacted.`);
  }

  function editNote(id, fromContacted) {
    const sid = String(id);
    const target = fromContacted ? contactsDb[sid] : targets.find(t => String(t.id) === sid);
    if (!target) return;
    const note = prompt(`Note for ${target.name}:`, target.notes || '');
    if (note === null) return;
    target.notes = note.trim();
    if (fromContacted) { saveContacts(); renderContactedList(); } else { saveTargets(); renderCandidatesList(); }
    showToast('Note saved.');
  }

  function blacklistPlayer(t) {
    const reason = prompt(`Add ${t.name} to the Blacklist?\nThey will never appear in scans again.\n\nReason (optional):`, 'Not interested');
    if (reason === null) return;
    const id = String(t.id);
    blacklistDb[id] = { id: Number(t.id), name: t.name, reason: reason.trim(), date: Date.now(), factionId: t.factionId || null, factionName: t.factionName || '' };
    saveBlacklist();
    removeTarget(id);   // a contact record (if any) is kept, so it still counts towards its faction's cap
    renderTabContent();
    updateCandidateCounters();
    updateSelectionSummary();
    addLog(`Blacklisted ${t.name} [${id}].`, 'warning');
    showToast(`${t.name} added to the Blacklist.`);
  }

  /** Off the list, and skipped by scans for "Recheck after" days. */
  function dismissTarget(id) {
    const t = targets.find(x => String(x.id) === String(id));
    if (!t) return;
    checkedDb[t.id] = { ts: Date.now(), reason: 'dismissed', name: t.name, factionId: t.factionId };
    saveChecked();
    removeTarget(id);
    renderCandidatesList();
    updateCandidateCounters();
    updateSelectionSummary();
  }

  function toggleJoined(id) {
    const c = contactsDb[String(id)];
    if (!c) return;
    c.status = c.status === 'joined' ? 'contacted' : 'joined';
    if (c.status === 'joined') c.joinedAt = Date.now();
    saveContacts();
    renderContactedList();
  }

  function copyAllTargetIds() {
    if (!targets.length) { showToast('No targets to copy.'); return; }
    const ids = targets.map(t => t.id).join(', ');
    if (typeof GM_setClipboard === 'function') GM_setClipboard(ids);
    else navigator.clipboard.writeText(ids);
    showToast(`Copied ${targets.length} target IDs.`);
  }

  function csvCell(v) {
    if (v === null || v === undefined) return '';
    const s = String(v);
    return /[",\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s;
  }

  function downloadText(filename, text, mime) {
    const blob = new Blob([text], { type: mime });
    const url = URL.createObjectURL(blob);
    const link = document.createElement('a');
    link.href = url;
    link.download = filename;
    document.body.appendChild(link);
    link.click();
    document.body.removeChild(link);
    setTimeout(() => URL.revokeObjectURL(url), 2000);
  }

  function exportTargetsCsv() {
    if (!targets.length) { showToast('No targets to export.'); return; }
    const headers = ['ID', 'Name', 'Level', 'Faction_ID', 'Faction', 'Faction_Rank', 'Faction_Respect', 'Position', 'Days_In_Faction',
      'Last_Action', 'Snapshot_Min_Per_Day', 'Period_Days', 'Networth', 'Xanax_Per_Day', 'Play_Min_Per_Day', 'Travels_Per_Day',
      'Travel_Hours_Per_Day', 'Found', 'Leader_ID', 'Leader', 'Leader_Level', 'Leader_Networth', 'Leader_Warning', 'Notes'];
    const rows = targets.map(t => [
      t.id, t.name, t.level, t.factionId, t.factionName, t.factionRank, t.factionRespect, t.position, t.daysInFaction,
      t.lastActionTs ? new Date(t.lastActionTs).toISOString() : '', t.snapshotMinPerDay == null ? '' : fmt(t.snapshotMinPerDay, 0),
      t.periodDays, t.networth, fmt(t.xanPerDay, 2), fmt(t.playMinPerDay, 0), fmt(t.travelsPerDay, 2), fmt(t.travelHoursPerDay, 2),
      new Date(t.foundAt).toISOString(),
      ...(l => [l.id || '', l.name || '', l.level ?? '', l.networth ?? '', leaderWarnings(t.factionId).join('; ')])(leaderCache[t.factionId] || {}),
      t.notes || ''
    ].map(csvCell).join(','));
    downloadText(`a1ry_faction_targets_${new Date().toISOString().slice(0, 10)}.csv`, [headers.join(','), ...rows].join('\n'), 'text/csv');
    showToast('Exported targets to CSV.');
  }

  // =========================================================================
  // BACKUP / IMPORT
  // =========================================================================
  function exportBackup() {
    const data = { app: 'a1ry-faction-recruit', version: 1, exportedAt: new Date().toISOString(), contacts: contactsDb, blacklist: blacklistDb, checked: checkedDb };
    downloadText(`a1ry_faction_recruit_backup_${new Date().toISOString().slice(0, 10)}.json`, JSON.stringify(data, null, 1), 'application/json');
    showToast('Backup downloaded.');
  }

  /** Accepts this script's backup or a Tampermonkey "Storage" dump of it. Newer contact dates win. */
  function importBackup(text) {
    let obj;
    try { obj = JSON.parse(text); } catch (e) { alert('That is not valid JSON.'); return; }
    if (!obj || typeof obj !== 'object') { alert('Nothing to import.'); return; }
    const contacts = obj.contacts || obj[KEYS.CONTACTS] || {};
    const blacklist = obj.blacklist || obj[KEYS.BLACKLIST] || {};
    const checked = obj.checked || obj[KEYS.CHECKED] || {};
    let nc = 0, nb = 0, nk = 0;
    Object.keys(contacts).forEach(id => {
      const c = contacts[id];
      if (!c || typeof c !== 'object') return;
      const cur = contactsDb[id];
      if (!cur || (c.contactedAt || 0) > (cur.contactedAt || 0)) { contactsDb[id] = c; nc++; }
    });
    Object.keys(blacklist).forEach(id => {
      if (!blacklistDb[id] && blacklist[id]) { blacklistDb[id] = blacklist[id]; nb++; }
    });
    Object.keys(checked).forEach(id => {
      const c = checked[id];
      if (c && (!checkedDb[id] || (c.ts || 0) > (checkedDb[id].ts || 0))) { checkedDb[id] = c; nk++; }
    });
    saveContacts();
    saveBlacklist();
    saveChecked();
    updateCandidateCounters();
    updateSelectionSummary();
    renderTabContent();
    addLog(`Imported ${nc} contact(s), ${nb} blacklist entr${nb === 1 ? 'y' : 'ies'}, ${nk} checked player(s).`, 'success');
    showToast(`Imported ${nc} contacts, ${nb} blacklist entries.`);
  }

  // =========================================================================
  // CSS
  // =========================================================================
  const WORKSTATION_CSS = `
    /* Golden Trophy Dock Button (Torn Native Bottom Dock) */
    #afr-sidebar-launcher {
      display: none !important;
    }
    #afr-dock-btn {
      position: relative;
      display: inline-flex !important;
      align-items: center;
      justify-content: center;
      width: 32px;
      min-width: 30px !important;
      height: 30px;
      padding: 0;
      margin: 0 !important;
      border: none;
      border-radius: 4px 4px 0 0;
      cursor: pointer;
      pointer-events: auto !important;
      visibility: visible !important;
      opacity: 1 !important;
      background: linear-gradient(180deg, #991b1b 0%, #450a0a 100%) !important;
      box-shadow: inset 0 1px 0 rgba(254, 240, 138, 0.45), inset 0 0 4px rgba(245, 158, 11, 0.25), 0 -2px 4px rgba(0, 0, 0, 0.5) !important;
      transition: background 0.15s ease, transform 0.1s ease, box-shadow 0.15s ease;
      user-select: none;
      box-sizing: border-box;
      flex-shrink: 0;
      vertical-align: middle;
      z-index: 999991 !important;
    }
    #afr-dock-btn.afr-floating-dock {
      position: fixed !important;
      bottom: 0px !important;
      right: 175px !important;
      width: 38px !important;
      height: 34px !important;
      z-index: 999999 !important;
      border-radius: 6px 6px 0 0 !important;
      box-shadow: inset 0 1px 0 rgba(254, 240, 138, 0.6), 0 -2px 10px rgba(0, 0, 0, 0.8) !important;
    }
    @media (max-width: 600px) {
      #afr-dock-btn.afr-floating-dock {
        right: 16px !important;
        bottom: 16px !important;
        border-radius: 8px !important;
      }
    }
    #afr-dock-btn:hover {
      background: linear-gradient(180deg, #b91c1c 0%, #7f1d1d 100%) !important;
      box-shadow: inset 0 1px 0 rgba(254, 240, 138, 0.7), inset 0 0 8px rgba(245, 158, 11, 0.5), 0 -2px 5px rgba(0, 0, 0, 0.6) !important;
    }
    #afr-dock-btn.opened {
      background: linear-gradient(180deg, #dc2626 0%, #991b1b 100%) !important;
      box-shadow: inset 0 1px 0 rgba(254, 240, 138, 0.9), inset 0 0 6px rgba(251, 191, 36, 0.6), 0 -2px 6px rgba(0, 0, 0, 0.7) !important;
    }
    #afr-dock-btn .afr-dock-svg {
      width: 20px;
      height: 20px;
      display: block;
      filter: drop-shadow(0 1px 2px rgba(0, 0, 0, 0.8));
      transition: transform 0.15s ease;
    }
    #afr-dock-btn:hover .afr-dock-svg {
      transform: scale(1.1);
      filter: drop-shadow(0 0 4px rgba(251, 191, 36, 0.8)) drop-shadow(0 1px 2px rgba(0, 0, 0, 0.9));
    }
    #afr-dock-btn.scanning .afr-dock-svg {
      animation: afr-dock-pulse 1.3s infinite ease-in-out;
    }
    @keyframes afr-dock-pulse {
      0%, 100% { transform: scale(1); filter: drop-shadow(0 1px 2px rgba(0, 0, 0, 0.8)); }
      50% { transform: scale(1.15); filter: drop-shadow(0 0 6px rgba(251, 191, 36, 1)); }
    }
    #afr-dock-btn .afr-dock-badge {
      position: absolute;
      top: -8px;
      right: -4px;
      background: #10b981;
      color: #ffffff;
      font-family: Arial, sans-serif;
      font-size: 11px;
      font-weight: 700;
      min-width: 17px;
      height: 17px;
      padding: 0 4px;
      box-sizing: border-box;
      border-radius: 9px;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      line-height: 1;
      border: 1.5px solid #18181b;
      box-shadow: 0 2px 4px rgba(0, 0, 0, 0.7);
      pointer-events: none;
      z-index: 2;
    }

    /* Modal Workstation Overlay */
    #afr-modal-overlay, #afr-modal-overlay * {
      box-sizing: border-box;
    }
    #afr-modal-overlay {
      position: fixed;
      top: 0;
      left: 0;
      width: 100vw;
      height: 100vh;
      background: rgba(10, 15, 24, 0.78);
      backdrop-filter: blur(4px);
      z-index: 999995;
      display: none;
      align-items: center;
      justify-content: center;
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    }
    #afr-modal-overlay.open {
      display: flex;
    }
    #afr-workstation {
      background: #0f172a;
      border: 1px solid #1e293b;
      border-radius: 10px;
      width: 96vw;
      max-width: 1280px;
      height: 92vh;
      display: flex;
      flex-direction: column;
      box-shadow: 0 25px 60px -15px rgba(0, 0, 0, 0.85);
      overflow: hidden;
      color: #e2e8f0;
    }

    /* Compact Header */
    .afr-header {
      background: #1e293b;
      padding: 8px 16px;
      display: flex;
      align-items: center;
      justify-content: space-between;
      border-bottom: 1px solid #334155;
      min-height: 42px;
    }
    .afr-header-title {
      font-size: 14px;
      font-weight: 700;
      color: #f8fafc;
      display: flex;
      align-items: center;
      gap: 8px;
    }
    .afr-header-right {
      display: flex;
      align-items: center;
      gap: 8px;
    }
    .afr-btn-header {
      background: #334155;
      border: 1px solid #475569;
      color: #cbd5e1;
      padding: 3px 9px;
      border-radius: 4px;
      font-size: 11px;
      font-weight: 600;
      cursor: pointer;
      transition: all 0.15s;
    }
    .afr-btn-header:hover {
      background: #475569;
      color: #fff;
    }

    /* Dense Control Deck */
    .afr-control-deck {
      background: #182234;
      padding: 8px 16px;
      border-bottom: 1px solid #283548;
      display: flex;
      flex-direction: column;
      gap: 8px;
      transition: all 0.2s ease;
    }
    .afr-control-deck.collapsed {
      display: none;
    }
    .afr-deck-grid {
      display: flex;
      flex-wrap: wrap;
      gap: 12px;
      align-items: flex-end;
    }
    .afr-input-group {
      display: flex;
      flex-direction: column;
      gap: 2px;
    }
    .afr-input-group label {
      font-size: 10px;
      font-weight: 700;
      color: #94a3b8;
      text-transform: uppercase;
      letter-spacing: 0.5px;
      display: flex;
      justify-content: space-between;
      align-items: center;
    }
    .afr-input-group input, .afr-input-group select {
      background: #0b111c;
      border: 1px solid #334155;
      color: #f1f5f9;
      border-radius: 4px;
      padding: 4px 6px;
      font-size: 11px;
      height: 26px;
      outline: none;
      transition: border-color 0.15s;
      box-sizing: border-box;
    }
    .afr-input-group input:focus, .afr-input-group select:focus {
      border-color: #3b82f6;
    }

    .afr-rank-helper {
      font-size: 10px;
      color: #38bdf8;
      font-weight: 600;
      cursor: pointer;
    }
    .afr-rank-helper:hover {
      text-decoration: underline;
    }

    /* Quick Preset Pills */
    .afr-preset-bar {
      display: flex;
      align-items: center;
      gap: 4px;
      margin-top: 2px;
    }
    .afr-preset-btn {
      background: #0f172a;
      border: 1px solid #334155;
      color: #94a3b8;
      font-size: 9px;
      font-weight: 600;
      padding: 1px 5px;
      border-radius: 3px;
      cursor: pointer;
      line-height: 1.2;
    }
    .afr-preset-btn:hover {
      background: #1e3a8a;
      color: #93c5fd;
      border-color: #2563eb;
    }

    /* Control Deck Row 2: Targets + Actions */
    .afr-deck-subrow {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      padding-top: 4px;
      border-top: 1px solid #223046;
      flex-wrap: wrap;
    }
    .afr-targets-wrap {
      display: flex;
      align-items: center;
      gap: 12px;
      font-size: 11px;
      color: #cbd5e1;
    }
    .afr-checkbox-label {
      display: flex;
      align-items: center;
      gap: 4px;
      cursor: pointer;
      user-select: none;
    }
    .afr-checkbox-label input {
      accent-color: #2563eb;
      cursor: pointer;
      margin: 0;
    }

    /* Action Buttons */
    .afr-action-group {
      display: flex;
      align-items: center;
      gap: 6px;
    }
    .afr-btn {
      padding: 4px 10px;
      border-radius: 4px;
      font-size: 11px;
      font-weight: 600;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 4px;
      border: none;
      height: 26px;
      transition: all 0.15s;
      white-space: nowrap;
      user-select: none;
    }
    .afr-btn-primary { background: #10b981; color: #064e3b; }
    .afr-btn-primary:hover { background: #059669; color: #fff; }
    .afr-btn-warning { background: #f59e0b; color: #78350f; }
    .afr-btn-warning:hover { background: #d97706; color: #fff; }
    .afr-btn-secondary { background: #334155; color: #e2e8f0; }
    .afr-btn-secondary:hover { background: #475569; color: #fff; }

    /* Compact Status & Progress */
    .afr-status-bar {
      background: #0b111c;
      padding: 4px 16px;
      font-size: 11px;
      border-bottom: 1px solid #1e293b;
      display: flex;
      align-items: center;
      justify-content: space-between;
      min-height: 26px;
    }
    .afr-status-text {
      color: #94a3b8;
      display: flex;
      align-items: center;
      gap: 6px;
      font-size: 11px;
    }
    .afr-status-text.info { color: #60a5fa; }
    .afr-status-text.warning { color: #fbbf24; }
    .afr-status-text.success { color: #34d399; }
    .afr-status-text.error { color: #f87171; }
    .afr-progress-wrap {
      width: 180px;
      height: 5px;
      background: #1e293b;
      border-radius: 999px;
      overflow: hidden;
    }
    .afr-progress-bar {
      height: 100%;
      background: #3b82f6;
      width: 0%;
      transition: width 0.3s;
    }

    /* Tabs Bar */
    .afr-tabs-bar {
      background: #111827;
      border-bottom: 1px solid #1f2937;
      display: flex;
      align-items: center;
      justify-content: space-between;
      padding: 0 16px;
      min-height: 34px;
    }
    .afr-tabs {
      display: flex;
      gap: 2px;
    }
    .afr-tab {
      padding: 8px 12px;
      font-size: 12px;
      font-weight: 600;
      color: #9ca3af;
      cursor: pointer;
      border-bottom: 2px solid transparent;
      transition: all 0.15s;
      display: flex;
      align-items: center;
      gap: 6px;
    }
    .afr-tab:hover {
      color: #e5e7eb;
    }
    .afr-tab.active {
      color: #3b82f6;
      border-bottom-color: #3b82f6;
    }
    .afr-tab-count {
      background: #1f2937;
      color: #cbd5e1;
      padding: 1px 5px;
      border-radius: 999px;
      font-size: 10px;
    }
    .afr-tab.active .afr-tab-count {
      background: #1e3a8a;
      color: #93c5fd;
    }
    .afr-toolbar-right {
      display: flex;
      align-items: center;
      gap: 8px;
    }
    .afr-search-input {
      background: #1f2937;
      border: 1px solid #374151;
      color: #f3f4f6;
      padding: 3px 8px;
      border-radius: 4px;
      font-size: 11px;
      outline: none;
      width: 150px;
      height: 24px;
    }
    .afr-sort-select {
      background: #1f2937;
      border: 1px solid #374151;
      color: #f3f4f6;
      padding: 2px 6px;
      border-radius: 4px;
      font-size: 11px;
      outline: none;
      height: 24px;
    }

    /* Body Area */
    .afr-body {
      flex: 1;
      overflow-y: auto;
      padding: 10px 16px;
      background: #0b111c;
    }

    /* Ultra-Compact Candidate Cards Grid */
    .afr-card-grid {
      display: grid;
      grid-template-columns: repeat(auto-fill, minmax(285px, 1fr));
      gap: 8px;
    }
    .afr-card {
      background: #182234;
      border: 1px solid #283548;
      border-radius: 6px;
      padding: 8px 10px;
      display: flex;
      flex-direction: column;
      gap: 6px;
      transition: border-color 0.15s, transform 0.15s;
    }
    .afr-card:hover {
      border-color: #3b82f6;
      transform: translateY(-1px);
    }
    .afr-card-top {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 6px;
    }
    .afr-card-user {
      display: flex;
      align-items: center;
      gap: 6px;
      overflow: hidden;
      white-space: nowrap;
      text-overflow: ellipsis;
    }
    .afr-card-name {
      font-size: 13px;
      font-weight: 700;
      color: #60a5fa;
      text-decoration: none;
      overflow: hidden;
      text-overflow: ellipsis;
      white-space: nowrap;
    }
    .afr-card-name:hover {
      text-decoration: underline;
    }
    .afr-card-rank {
      font-size: 10px;
      font-weight: 700;
      color: #94a3b8;
      background: #0b111c;
      padding: 1px 5px;
      border-radius: 4px;
      flex-shrink: 0;
    }

    /* Card Middle */
    .afr-card-mid {
      display: flex;
      align-items: center;
      justify-content: space-between;
      border-top: 1px solid #223046;
      border-bottom: 1px solid #223046;
      padding: 4px 0;
    }
    .afr-card-stats-wrap {
      display: flex;
      align-items: baseline;
      gap: 6px;
    }
    .afr-card-stats {
      font-size: 15px;
      font-weight: 800;
      color: #34d399;
      letter-spacing: -0.3px;
    }
    .afr-card-meta {
      font-size: 10px;
      color: #94a3b8;
      text-align: right;
      white-space: nowrap;
    }

    /* Badges */
    .afr-pills-row {
      display: flex;
      flex-wrap: wrap;
      gap: 4px;
      align-items: center;
    }
    .afr-pill {
      font-size: 10px;
      padding: 1px 6px;
      border-radius: 4px;
      font-weight: 600;
      display: inline-flex;
      align-items: center;
      gap: 3px;
    }
    .afr-pill-unemp { background: rgba(234, 179, 8, 0.12); color: #facc15; border: 1px solid rgba(234, 179, 8, 0.35); }
    .afr-pill-city { background: rgba(59, 130, 246, 0.12); color: #60a5fa; border: 1px solid rgba(59, 130, 246, 0.35); }
    .afr-pill-comp { background: rgba(148, 163, 184, 0.12); color: #94a3b8; border: 1px solid rgba(148, 163, 184, 0.25); }
    .afr-pill-director { background: rgba(168, 85, 247, 0.15); color: #c084fc; border: 1px solid rgba(168, 85, 247, 0.35); }
    .afr-pill-cooldown { background: rgba(245, 158, 11, 0.12); color: #fbbf24; border: 1px solid rgba(245, 158, 11, 0.35); }
    .afr-pill-recontact { background: rgba(52, 211, 153, 0.12); color: #34d399; border: 1px solid rgba(52, 211, 153, 0.35); }

    .afr-card-note {
      font-size: 10px;
      color: #cbd5e1;
      background: #0b111c;
      padding: 3px 6px;
      border-radius: 4px;
      border-left: 2px solid #3b82f6;
      font-style: italic;
    }

    /* Card Actions */
    .afr-card-actions {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 4px;
    }
    .afr-btn-chat {
      background: #1e3a8a;
      color: #bfdbfe;
      border: 1px solid #2563eb;
      padding: 3px 9px;
      border-radius: 4px;
      font-size: 11px;
      font-weight: 600;
      cursor: pointer;
    }
    .afr-btn-chat:hover { background: #2563eb; color: #fff; }
    .afr-btn-mail {
      background: #064e3b;
      color: #a7f3d0;
      border: 1px solid #059669;
      padding: 3px 9px;
      border-radius: 4px;
      font-size: 11px;
      font-weight: 600;
      cursor: pointer;
    }
    .afr-btn-mail:hover { background: #059669; color: #fff; }
    .afr-action-minor {
      display: flex;
      gap: 3px;
    }
    .afr-btn-tiny {
      background: transparent;
      border: 1px solid #2d3b4e;
      color: #94a3b8;
      padding: 2px 6px;
      border-radius: 4px;
      font-size: 10px;
      cursor: pointer;
    }
    .afr-btn-tiny:hover { background: #334155; color: #fff; }

    /* Empty States */
    .afr-empty-state {
      text-align: center;
      padding: 60px 20px;
      color: #64748b;
    }
    .afr-empty-title {
      font-size: 15px;
      font-weight: 600;
      color: #94a3b8;
      margin-bottom: 6px;
    }
    .afr-empty-sub {
      font-size: 12px;
      max-width: 420px;
      margin: 0 auto;
    }

    /* Contacted Table */
    .afr-table {
      width: 100%;
      border-collapse: collapse;
      font-size: 12px;
    }
    .afr-table th {
      background: #182234;
      color: #94a3b8;
      font-weight: 600;
      padding: 8px 10px;
      text-align: left;
      border-bottom: 1px solid #283548;
    }
    .afr-table td {
      padding: 8px 10px;
      border-bottom: 1px solid #182234;
      color: #cbd5e1;
    }
    .afr-table tr:hover td {
      background: #182234;
    }

    /* Log Console */
    .afr-log-console {
      background: #020617;
      border: 1px solid #1e293b;
      border-radius: 4px;
      padding: 10px;
      font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
      font-size: 11px;
      color: #94a3b8;
      height: 100%;
      overflow-y: auto;
      display: flex;
      flex-direction: column-reverse;
      gap: 4px;
    }
    .afr-log-item { display: flex; gap: 8px; line-height: 1.4; }
    .afr-log-item.info { color: #94a3b8; }
    .afr-log-item.target { color: #34d399; font-weight: 700; }
    .afr-log-item.warning { color: #f59e0b; }
    .afr-log-item.error { color: #ef4444; }
    .afr-log-item.success { color: #60a5fa; }
    .afr-log-time { color: #475569; }

    /* Toast Notification */
    #afr-toast {
      position: fixed;
      bottom: 75px;
      right: 20px;
      background: #182234;
      color: #f1f5f9;
      border: 1px solid #3b82f6;
      border-radius: 4px;
      padding: 8px 14px;
      font-size: 12px;
      font-weight: 600;
      box-shadow: 0 10px 25px rgba(0,0,0,0.5);
      z-index: 999999;
      display: none;
      align-items: center;
      gap: 8px;
    }
    /* ---------- a1ry faction recruit additions ---------- */
    #afr-workstation { position: relative; }
    .afr-title-badge {
      background: #7f1d1d; color: #fecaca; border: 1px solid #b91c1c; font-size: 10px; font-weight: 700;
      padding: 1px 6px; border-radius: 4px; text-transform: uppercase; letter-spacing: 0.05em;
    }
    .afr-btn-danger { background: #7f1d1d; color: #fecaca; }
    .afr-btn-danger:hover { background: #b91c1c; color: #fff; }
    .afr-deck-section { display: flex; flex-wrap: wrap; gap: 12px; align-items: flex-end; }
    .afr-deck-section + .afr-deck-section { border-top: 1px dashed #283548; padding-top: 8px; }
    .afr-section-title {
      width: 62px; align-self: center; color: #f87171; font-size: 10px; font-weight: 800;
      text-transform: uppercase; letter-spacing: 0.08em;
    }
    .afr-input-group input.afr-wide { width: 170px; }
    .afr-input-group input.afr-num { width: 56px; }
    .afr-input-group .afr-unit { font-size: 10px; color: #64748b; }
    .afr-div-grid {
      display: grid; grid-template-columns: auto repeat(4, auto); gap: 1px 8px; align-items: center;
      font-size: 10px; color: #cbd5e1;
    }
    .afr-div-grid .h { color: #64748b; font-weight: 700; text-align: left; }
    .afr-div-grid .t { font-weight: 700; cursor: pointer; user-select: none; }
    .afr-div-grid .t:hover { text-decoration: underline; }
    .afr-div-grid label { display: flex; align-items: center; gap: 3px; cursor: pointer; color: #94a3b8; font-weight: 400; text-transform: none; letter-spacing: 0; }
    .afr-div-grid input { margin: 0; accent-color: #dc2626; cursor: pointer; }
    .afr-div-grid .n { color: #475569; }
    .afr-tier-Platinum { color: #a5f3fc; }
    .afr-tier-Gold { color: #fcd34d; }
    .afr-tier-Silver { color: #e2e8f0; }
    .afr-tier-Bronze { color: #fdba74; }
    .afr-sel-summary { font-size: 11px; color: #cbd5e1; line-height: 1.5; flex: 1; min-width: 280px; }
    .afr-sel-summary b { color: #f8fafc; }
    .afr-sel-summary .warn { color: #fbbf24; }
    .afr-card-faction { font-size: 11px; color: #cbd5e1; display: flex; flex-wrap: wrap; gap: 4px 6px; align-items: center; }
    .afr-card-faction a { color: #fca5a5; text-decoration: none; font-weight: 700; }
    .afr-card-faction a:hover { text-decoration: underline; }
    .afr-stat-grid { display: grid; grid-template-columns: repeat(4, 1fr); gap: 4px; }
    .afr-stat { background: #0b111c; border: 1px solid #223046; border-radius: 4px; padding: 2px 4px; text-align: center; }
    .afr-stat .v { display: block; font-size: 13px; font-weight: 800; color: #34d399; }
    .afr-stat .l { display: block; font-size: 9px; color: #64748b; text-transform: uppercase; letter-spacing: 0.04em; }
    .afr-card-meta-row { font-size: 10px; color: #94a3b8; display: flex; flex-wrap: wrap; gap: 4px 8px; align-items: center; }
    .afr-pill-rank { background: rgba(148, 163, 184, 0.12); border: 1px solid rgba(148, 163, 184, 0.3); }
    .afr-pill-good { background: rgba(16, 185, 129, 0.12); color: #34d399; border: 1px solid rgba(16, 185, 129, 0.35); }
    .afr-pill-bad { background: rgba(239, 68, 68, 0.12); color: #f87171; border: 1px solid rgba(239, 68, 68, 0.35); }
    .afr-subpanel {
      position: absolute; inset: 0; background: rgba(10, 15, 24, 0.82); display: none; align-items: flex-start;
      justify-content: center; z-index: 5; padding: 40px 16px; overflow-y: auto;
    }
    .afr-subpanel.open { display: flex; }
    .afr-subpanel-inner {
      background: #111a2c; border: 1px solid #334155; border-radius: 8px; width: 100%; max-width: 860px;
      padding: 14px 16px; color: #e2e8f0; font-size: 12px;
    }
    .afr-subpanel-head { display: flex; justify-content: space-between; align-items: center; font-size: 14px; font-weight: 800; margin-bottom: 10px; }
    .afr-subpanel-note { color: #94a3b8; font-size: 11px; line-height: 1.5; margin-bottom: 10px; }
    .afr-subpanel h4 { margin: 14px 0 4px; font-size: 12px; color: #f8fafc; }
    .afr-subpanel textarea {
      width: 100%; min-height: 70px; background: #0b1220; color: #e2e8f0; border: 1px solid #334155;
      border-radius: 4px; padding: 6px; font-family: monospace; font-size: 11px;
    }
    .afr-subpanel input[type="number"], .afr-subpanel input[type="text"] {
      background: #0b1220; color: #e2e8f0; border: 1px solid #334155; border-radius: 4px; padding: 3px 6px; width: 80px;
    }
    .afr-row { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; margin: 8px 0; }
    .afr-muted { color: #64748b; }
    .afr-card.afr-card-warn { border-color: #dc2626; box-shadow: 0 0 0 1px rgba(220, 38, 38, 0.45); }
    .afr-card.afr-card-warn:hover { border-color: #f87171; }
    .afr-leader-warn {
      background: rgba(220, 38, 38, 0.16); border: 1px solid #dc2626; color: #fecaca; border-radius: 4px;
      padding: 4px 6px; font-size: 11px; font-weight: 700; line-height: 1.4;
    }
    .afr-leader-warn span { font-weight: 400; color: #fca5a5; }
    .afr-leader-warn a { color: #fff; text-decoration: underline; }
    .afr-leader-line { font-size: 10px; color: #94a3b8; display: flex; align-items: center; justify-content: space-between; gap: 6px; }
    .afr-leader-line a { color: #cbd5e1; text-decoration: none; }
    .afr-leader-line a:hover { text-decoration: underline; }
  `;

  // =========================================================================
  // DOM CREATION & EVENT LISTENERS
  // =========================================================================
  const INACTIVITY_OPTIONS = [
    [3, 'Active < 3 Hours'], [6, 'Active < 6 Hours'], [12, 'Active < 12 Hours'], [24, 'Active < 24 Hours'],
    [48, 'Active < 2 Days'], [72, 'Active < 3 Days'], [168, 'Active < 7 Days'], [0, 'Any activity']
  ];
  const SORTS = [
    ['xanax_desc', 'Xanax/day: High to Low'], ['play_desc', 'Playtime: High to Low'], ['travel_desc', 'Travel: High to Low'],
    ['networth_asc', 'Networth: Low to High'], ['networth_desc', 'Networth: High to Low'], ['faction', 'Faction'],
    ['level_desc', 'Level: High to Low'], ['active_recent', 'Activity: Most Recent'], ['found_desc', 'Newest Found']
  ];

  function optionsHtml(list, selected) {
    return list.map(([v, l]) => `<option value="${v}" ${String(v) === String(selected) ? 'selected' : ''}>${escapeHtml(l)}</option>`).join('');
  }

  /** <input> bound to settings[key] by bindSettingInputs(). kind: num | float | money | text | check */
  function field(key, kind, attrs = '') {
    if (kind === 'check') return `<input type="checkbox" data-set="${key}" data-kind="check" ${attrs}>`;
    const type = kind === 'num' || kind === 'float' ? 'number' : 'text';
    return `<input type="${type}" data-set="${key}" data-kind="${kind}" ${attrs}>`;
  }

  function initUI() {
    GM_addStyle(WORKSTATION_CSS);

    const toast = document.createElement('div');
    toast.id = 'afr-toast';
    document.body.appendChild(toast);

    const overlay = document.createElement('div');
    overlay.id = 'afr-modal-overlay';
    overlay.innerHTML = `
      <div id="afr-workstation">
        <div class="afr-header">
          <div class="afr-header-title">
            <span>a1ry Faction Recruit</span>
            <span class="afr-title-badge">HoF factions</span>
          </div>
          <div class="afr-header-right">
            <button class="afr-btn-header" id="afr-btn-toggle-filters" title="Show / hide filters">Filters</button>
            <button class="afr-btn-header" id="afr-btn-key" title="Manage Torn API keys">API Keys</button>
            <button class="afr-btn-header" id="afr-btn-data" title="Backup, import and caches">Data</button>
            <button class="afr-btn-header" id="afr-btn-close" title="Close (Esc)">Close</button>
          </div>
        </div>

        <div class="afr-control-deck ${settings.settingsCollapsed ? 'collapsed' : ''}" id="afr-control-deck">
          <div class="afr-deck-section">
            <div class="afr-section-title">Factions</div>
            <div class="afr-input-group">
              <label><span>HoF Divisions</span><span class="afr-rank-helper" id="afr-hof-age" title="Reload the faction Hall of Fame (~18 calls)">load HoF</span></label>
              <div class="afr-div-grid" id="afr-div-grid"></div>
            </div>
            <div class="afr-input-group">
              <label title="Percent of HoF places within each division, from its bottom (0) to its top (100)">Band in each division (% from bottom)</label>
              <div style="display:flex; gap:4px; align-items:center;">
                ${field('bandStart', 'num', 'min="0" max="100" class="afr-num"')}<span class="afr-unit">to</span>${field('bandEnd', 'num', 'min="0" max="100" class="afr-num"')}<span class="afr-unit">%</span>
              </div>
              <div class="afr-preset-bar">${BAND_PRESETS.map(([a, b, l]) => `<button class="afr-preset-btn" data-band="${a}-${b}">${l}</button>`).join('')}</div>
            </div>
            <div class="afr-input-group">
              <label title="0 = every faction in the band; otherwise a random pick of this many">Max Factions</label>
              ${field('maxFactions', 'num', 'min="0" class="afr-num" title="0 = all in the band, else a random pick"')}
            </div>
            <div class="afr-input-group">
              <label>Max Respect</label>
              ${field('maxFactionRespect', 'money', 'style="width:70px;" placeholder="0 = off" title="Skip factions with more HoF respect (accepts 1m, 500k...; 0 = off)"')}
            </div>
            <div class="afr-input-group">
              <label>Skip faction names containing</label>
              ${field('excludedFactionKeywords', 'text', 'class="afr-wide" placeholder="comma separated"')}
            </div>
            <div class="afr-input-group">
              <label>Skip faction IDs</label>
              ${field('excludedFactionIds', 'text', 'class="afr-wide" placeholder="comma separated"')}
            </div>
          </div>

          <div class="afr-deck-section">
            <div class="afr-section-title">Members</div>
            <div class="afr-input-group">
              <label>Skip positions containing</label>
              ${field('excludedPositionKeywords', 'text', 'class="afr-wide" placeholder="leader, council, staff"')}
            </div>
            <div class="afr-input-group">
              <label>Days in Faction (Min - Max)</label>
              <div style="display:flex; gap:4px;">${field('minDaysInFaction', 'num', 'min="0" class="afr-num"')}${field('maxDaysInFaction', 'num', 'min="0" class="afr-num" title="0 = no maximum"')}</div>
            </div>
            <div class="afr-input-group">
              <label>Level (0 = off)</label>
              <div style="display:flex; gap:4px;">${field('minLevel', 'num', 'min="0" class="afr-num" placeholder="Min"')}${field('maxLevel', 'num', 'min="0" class="afr-num" placeholder="Max"')}</div>
            </div>
            <div class="afr-input-group">
              <label>Max Inactivity</label>
              <select data-set="maxInactivityHours" data-kind="num" style="width:140px;">${optionsHtml(INACTIVITY_OPTIONS, settings.maxInactivityHours)}</select>
            </div>
            <div class="afr-input-group">
              <label><span class="afr-checkbox-label" title="2 calls a day instead of 2 per member: drops anyone at or below this average before any stats call">${field('snapshotGate', 'check')}<span>Snapshot gate</span></span></label>
              <div style="display:flex; gap:4px; align-items:center;">
                <span class="afr-unit">play &gt;</span>${field('snapshotMinPerDay', 'num', 'min="0" class="afr-num"')}<span class="afr-unit">min/d over</span>${field('snapshotDays', 'num', 'min="1" max="30" class="afr-num" title="Torn keeps about 30 days of snapshots"')}<span class="afr-unit">days</span>
              </div>
            </div>
          </div>

          <div class="afr-deck-section">
            <div class="afr-section-title">Activity</div>
            <div class="afr-input-group">
              <label>Over the last</label>
              <div style="display:flex; gap:4px; align-items:center;">${field('periodDays', 'num', 'min="1" class="afr-num"')}<span class="afr-unit">days</span></div>
            </div>
            <div class="afr-input-group">
              <label>Playtime &gt;</label>
              <div style="display:flex; gap:4px; align-items:center;">${field('minPlaytime', 'num', 'min="0" class="afr-num" title="0 = off"')}<span class="afr-unit">min/day</span></div>
            </div>
            <div class="afr-input-group">
              <label>Xanax &gt;</label>
              <div style="display:flex; gap:4px; align-items:center;">${field('minXanax', 'float', 'min="0" step="0.1" class="afr-num" title="0 = off"')}<span class="afr-unit">/day</span></div>
            </div>
            <div class="afr-input-group">
              <label>Travel &gt;</label>
              <div style="display:flex; gap:4px; align-items:center;">${field('minTravels', 'float', 'min="0" step="0.1" class="afr-num" title="Trips abroad per day; 0 = off"')}<span class="afr-unit">trips/day</span></div>
            </div>
            <div class="afr-input-group">
              <label>Networth (Min - Max)</label>
              <div style="display:flex; gap:4px;">${field('minNetworth', 'money', 'style="width:64px;" title="Accepts 500m, 1.5b ..."')}${field('maxNetworth', 'money', 'style="width:64px;" title="0 = no maximum"')}</div>
            </div>
          </div>

          <div class="afr-deck-section">
            <div class="afr-section-title">Outreach</div>
            <div class="afr-input-group">
              <label title="Everyone ever contacted from a faction, plus its members in the target list, counts towards this">Max per Faction (lifetime)</label>
              ${field('perFactionCap', 'num', 'min="0" class="afr-num" title="0 = no cap"')}
            </div>
            <div class="afr-input-group">
              <label>Stop at Targets</label>
              ${field('stopCandidateCount', 'num', 'min="0" class="afr-num" title="Stop when the list holds this many (0 = no limit)"')}
            </div>
            <div class="afr-input-group">
              <label>Cooldown</label>
              <div style="display:flex; gap:4px; align-items:center;">${field('cooldownDays', 'num', 'min="1" class="afr-num" title="Contacted players are not shown again for this long"')}<span class="afr-unit">days</span></div>
            </div>
            <div class="afr-input-group">
              <label>Recheck after</label>
              <div style="display:flex; gap:4px; align-items:center;">${field('recheckDays', 'num', 'min="0" class="afr-num" title="Players who failed the activity checks (or were dismissed) are skipped this long"')}<span class="afr-unit">days</span></div>
            </div>
            <div class="afr-input-group">
              <label title="Cards get a warning banner when the target's faction leader is above either limit (0 = off)">Warn if Leader Lvl &gt; / NW &gt;</label>
              <div style="display:flex; gap:4px; align-items:center;">${field('leaderWarnLevel', 'num', 'min="0" class="afr-num" title="Leader level; 0 = off"')}${field('leaderWarnNetworth', 'money', 'style="width:64px;" title="Leader networth, e.g. 15b; 0 = off"')}</div>
            </div>
          </div>

          <div class="afr-deck-subrow">
            <div class="afr-sel-summary" id="afr-sel-summary"></div>
            <div class="afr-action-group">
              <button class="afr-btn afr-btn-primary" id="afr-btn-scan">Start Scan</button>
              <button class="afr-btn afr-btn-warning" id="afr-btn-pause" style="display:none;">Pause</button>
              <button class="afr-btn afr-btn-danger" id="afr-btn-newrun" style="display:none;" title="Discard the saved run and build a new one from the current settings">New Run</button>
              <button class="afr-btn afr-btn-secondary" id="afr-btn-clear">Clear List</button>
              <button class="afr-btn afr-btn-secondary" id="afr-btn-copy-ids">Copy IDs</button>
              <button class="afr-btn afr-btn-secondary" id="afr-btn-export-csv">Export CSV</button>
            </div>
          </div>
        </div>

        <div class="afr-status-bar">
          <div class="afr-status-text info" id="afr-status-banner">Ready. Pick divisions and a band, adjust filters and click Start Scan.</div>
          <div class="afr-progress-wrap"><div class="afr-progress-bar" id="afr-progress-fill"></div></div>
        </div>

        <div class="afr-tabs-bar">
          <div class="afr-tabs">
            <div class="afr-tab active" data-tab="active"><span>Targets</span><span class="afr-tab-count" id="afr-tab-count-active">0</span></div>
            <div class="afr-tab" data-tab="contacted"><span>Contacted</span><span class="afr-tab-count" id="afr-tab-count-contacted">0</span></div>
            <div class="afr-tab" data-tab="blacklist"><span>Blacklist</span><span class="afr-tab-count" id="afr-tab-count-blacklist">0</span></div>
            <div class="afr-tab" data-tab="logs"><span>Activity Log</span></div>
          </div>
          <div class="afr-toolbar-right" id="afr-active-toolbar">
            <input type="text" class="afr-search-input" id="afr-search" placeholder="Search players / factions...">
            <select class="afr-sort-select" id="afr-sort">${optionsHtml(SORTS, activeSort)}</select>
          </div>
        </div>

        <div class="afr-body" id="afr-tab-content"></div>

        <div class="afr-subpanel" id="afr-subpanel">
          <div class="afr-subpanel-inner">
            <div class="afr-subpanel-head">
              <span id="afr-subpanel-title"></span>
              <button class="afr-btn-header" id="afr-subpanel-close">Close</button>
            </div>
            <div id="afr-subpanel-body"></div>
          </div>
        </div>
      </div>
    `;
    document.body.appendChild(overlay);

    renderDivisionGrid();
    bindEvents();
    syncDeckInputs();
    renderTabContent();
    updateCandidateCounters();
    updateControlButtons();
    updateSelectionSummary();
    updateProgressBar();
    injectDockButton();
  }

  /** Tier x division checkboxes, with HoF faction counts once the HoF is loaded. */
  function renderDivisionGrid() {
    const grid = document.getElementById('afr-div-grid');
    if (!grid) return;
    const counts = {};
    if (hofCache && hofCache.factions) hofCache.factions.forEach(f => { counts[f.rank] = (counts[f.rank] || 0) + 1; });
    const hasHof = !!(hofCache && hofCache.factions);
    let html = '<span></span>' + DIVISION_LABELS.map(l => `<span class="h">${l}</span>`).join('');
    TIERS.forEach(t => {
      html += `<span class="t afr-tier-${t}" data-tier="${t}" title="Tick / untick every ${t} division">${t}</span>`;
      DIVISIONS.forEach(d => {
        const r = t + d;
        html += `<label title="${escapeHtml(r)}"><input type="checkbox" data-rank="${escapeHtml(r)}" ${settings.ranks.includes(r) ? 'checked' : ''}>` +
          `<span class="n">${hasHof ? counts[r] || 0 : ''}</span></label>`;
      });
    });
    grid.innerHTML = html;
    grid.querySelectorAll('[data-rank]').forEach(cb => cb.addEventListener('change', () => {
      const set = new Set(settings.ranks);
      if (cb.checked) set.add(cb.dataset.rank); else set.delete(cb.dataset.rank);
      settings.ranks = SCANNABLE_RANKS.filter(r => set.has(r));
      saveSettings();
      onSelectionChanged();
    }));
    grid.querySelectorAll('[data-tier]').forEach(el => el.addEventListener('click', () => {
      const divs = DIVISIONS.map(d => el.dataset.tier + d);
      const allOn = divs.every(r => settings.ranks.includes(r));
      const set = new Set(settings.ranks);
      divs.forEach(r => { if (allOn) set.delete(r); else set.add(r); });
      settings.ranks = SCANNABLE_RANKS.filter(r => set.has(r));
      saveSettings();
      renderDivisionGrid();
      onSelectionChanged();
    }));
    const age = document.getElementById('afr-hof-age');
    if (age) age.textContent = hasHof ? `HoF ${formatRelativeTime(hofCache.fetchedAt).toLowerCase()} ↻` : 'load HoF';
  }

  /** Pushes settings into every [data-set] input. */
  function syncDeckInputs() {
    document.querySelectorAll('#afr-control-deck [data-set]').forEach(el => {
      const key = el.dataset.set;
      const v = settings[key];
      if (el.dataset.kind === 'check') el.checked = !!v;
      else if (el.dataset.kind === 'money') el.value = v ? formatCompactNumber(v) : '0';
      else if (el.tagName === 'SELECT') {
        if (![...el.options].some(o => Number(o.value) === Number(v))) {
          el.insertAdjacentHTML('beforeend', `<option value="${Number(v)}">Active < ${Number(v)} Hours</option>`);
        }
        el.value = String(Number(v) || 0);
      } else el.value = v ?? '';
    });
  }

  function readSettingInput(el) {
    const kind = el.dataset.kind;
    if (kind === 'check') return el.checked;
    if (kind === 'money') return parseCompactNumber(el.value);
    if (kind === 'num') return Math.max(0, Math.round(Number(el.value) || 0));
    if (kind === 'float') return Math.max(0, Number(el.value) || 0);
    return el.value.trim();
  }

  function bindSettingInputs() {
    document.querySelectorAll('#afr-control-deck [data-set]').forEach(el => {
      el.addEventListener('change', () => {
        const key = el.dataset.set;
        let v = readSettingInput(el);
        if (key === 'bandStart' || key === 'bandEnd') v = Math.min(100, v);
        if (key === 'snapshotDays') v = Math.max(1, Math.min(30, v || 30));
        if (key === 'periodDays') v = Math.max(1, v || 60);
        if (key === 'cooldownDays') v = Math.max(1, v || 90);
        settings[key] = v;
        if (key === 'bandStart' || key === 'bandEnd') {
          if (settings.bandStart >= settings.bandEnd) showToast('The band needs From < To.');
        }
        saveSettings();
        syncDeckInputs();
        if (key === 'leaderWarnLevel' || key === 'leaderWarnNetworth') renderTabContent();
        if (SELECTION_KEYS.includes(key)) onSelectionChanged();
        else updateSelectionSummary();
      });
    });
  }

  function onSelectionChanged() {
    updateSelectionSummary();
    if (runUnfinished()) showToast('Faction selection changed: click "New Run" to rebuild the faction list (the saved run still uses the old one).');
  }

  function updateSelectionSummary() {
    const el = document.getElementById('afr-sel-summary');
    if (!el) return;
    let html;
    if (!hofCache || !hofCache.factions) {
      html = 'Faction Hall of Fame not loaded yet: it loads at the start of the first scan (~18 calls), or click <b>load HoF</b>.';
    } else if (!settings.ranks.length) {
      html = '<span class="warn">Tick at least one HoF division.</span>';
    } else {
      const s = selectFactions(false);
      const start = Number(settings.bandStart) || 0, end = Number(settings.bandEnd) || 0;
      html = `<b>${s.matched}</b> factions in ${settings.ranks.length} division(s) · ${s.removed} excluded · band ${start}–${end}%: <b>${s.banded}</b>` +
        (s.pickCount < s.banded ? ` · random pick <b>${s.pickCount}</b>` : '') +
        (start >= end ? ' <span class="warn">(band is empty)</span>' : '');
      if (factionCap() > 0) {
        const usage = factionUsageMap();
        const nCapped = Object.keys(usage).filter(fid => usage[fid].size >= factionCap()).length;
        html += ` · ${nCapped} faction(s) at the cap of ${factionCap()}`;
      }
    }
    const p = runProgress();
    if (runState) {
      html += `<br>${runUnfinished()
        ? `Saved run: <b>${p.done}/${p.total}</b> factions done (${escapeHtml(runState.desc || '')}), started ${formatRelativeTime(runState.createdAt).toLowerCase()}.`
        : `Last run finished: ${p.total} factions (${escapeHtml(runState.desc || '')}). Start builds a new run.`}`;
    }
    el.innerHTML = html;
  }

  function bindEvents() {
    const $ = id => document.getElementById(id);
    $('afr-btn-close').addEventListener('click', closeWorkstation);
    $('afr-modal-overlay').addEventListener('click', e => { if (e.target.id === 'afr-modal-overlay') closeWorkstation(); });
    window.addEventListener('keydown', e => {
      if (e.key !== 'Escape' || !$('afr-modal-overlay').classList.contains('open')) return;
      if ($('afr-subpanel').classList.contains('open')) closeSubpanel();
      else closeWorkstation();
    });

    $('afr-btn-toggle-filters').addEventListener('click', () => {
      const deck = $('afr-control-deck');
      deck.classList.toggle('collapsed');
      settings.settingsCollapsed = deck.classList.contains('collapsed');
      saveSettings();
    });
    $('afr-btn-key').addEventListener('click', openKeysPanel);
    $('afr-btn-data').addEventListener('click', openDataPanel);
    $('afr-subpanel-close').addEventListener('click', closeSubpanel);
    $('afr-subpanel').addEventListener('click', e => { if (e.target.id === 'afr-subpanel') closeSubpanel(); });
    $('afr-hof-age').addEventListener('click', reloadHof);

    $('afr-btn-scan').addEventListener('click', startScan);
    $('afr-btn-pause').addEventListener('click', pauseScan);
    $('afr-btn-newrun').addEventListener('click', newRun);
    $('afr-btn-clear').addEventListener('click', () => {
      if (!targets.length) return;
      if (!confirm('Clear the target list? (Contacted history and Blacklist are kept. Cleared players can be found again by later scans.)')) return;
      targets = [];
      saveTargets();
      renderCandidatesList();
      updateCandidateCounters();
      updateSelectionSummary();
      showToast('Target list cleared.');
    });
    $('afr-btn-copy-ids').addEventListener('click', copyAllTargetIds);
    $('afr-btn-export-csv').addEventListener('click', exportTargetsCsv);

    bindSettingInputs();
    document.querySelectorAll('[data-band]').forEach(btn => btn.addEventListener('click', () => {
      const [a, b] = btn.dataset.band.split('-').map(Number);
      settings.bandStart = a;
      settings.bandEnd = b;
      saveSettings();
      syncDeckInputs();
      onSelectionChanged();
    }));

    $('afr-search').addEventListener('input', e => {
      searchQuery = e.target.value.toLowerCase().trim();
      renderTabContent();
    });
    $('afr-sort').addEventListener('change', e => {
      activeSort = e.target.value;
      renderTabContent();
    });

    document.querySelectorAll('.afr-tab').forEach(tab => {
      tab.addEventListener('click', () => {
        document.querySelectorAll('.afr-tab').forEach(t => t.classList.remove('active'));
        tab.classList.add('active');
        activeTab = tab.dataset.tab;
        $('afr-active-toolbar').style.display = activeTab === 'logs' ? 'none' : 'flex';
        $('afr-sort').style.display = activeTab === 'active' ? '' : 'none';
        renderTabContent();
      });
    });
  }

  function openWorkstation() {
    document.getElementById('afr-modal-overlay').classList.add('open');
    document.getElementById('afr-dock-btn')?.classList.add('opened');
    renderDivisionGrid();
    renderTabContent();
    updateCandidateCounters();
    updateSelectionSummary();
  }

  function closeWorkstation() {
    document.getElementById('afr-modal-overlay').classList.remove('open');
    document.getElementById('afr-dock-btn')?.classList.remove('opened');
  }

  function toggleWorkstation() {
    const overlay = document.getElementById('afr-modal-overlay');
    if (overlay && overlay.classList.contains('open')) closeWorkstation();
    else openWorkstation();
  }

  function updateControlButtons() {
    const scanBtn = document.getElementById('afr-btn-scan');
    const pauseBtn = document.getElementById('afr-btn-pause');
    const newBtn = document.getElementById('afr-btn-newrun');
    const dockBtn = document.getElementById('afr-dock-btn');
    const running = isScanning && !isPaused;
    const unfinished = runUnfinished();
    if (scanBtn) {
      scanBtn.style.display = running ? 'none' : 'inline-flex';
      scanBtn.textContent = unfinished ? `Resume Run (${runProgress().left} left)` : 'Start Scan';
    }
    if (pauseBtn) pauseBtn.style.display = running ? 'inline-flex' : 'none';
    if (newBtn) newBtn.style.display = !running && unfinished ? 'inline-flex' : 'none';
    if (dockBtn) dockBtn.classList.toggle('scanning', running);
  }

  function updateStatusBanner(text, type = 'info') {
    const el = document.getElementById('afr-status-banner');
    if (!el) return;
    el.className = `afr-status-text ${type}`;
    el.textContent = text;
  }

  function updateProgressBar() {
    const bar = document.getElementById('afr-progress-fill');
    if (!bar) return;
    const p = runProgress();
    bar.style.width = p.total ? `${Math.round((p.done / p.total) * 100)}%` : '0%';
  }

  function updateCandidateCounters() {
    const n = targets.length;
    const dockBadge = document.getElementById('afr-dock-badge');
    if (dockBadge) {
      dockBadge.textContent = n;
      dockBadge.style.display = n > 0 ? 'inline-flex' : 'none';
    }
    const set = (id, v) => { const el = document.getElementById(id); if (el) el.textContent = v; };
    set('afr-tab-count-active', n);
    set('afr-tab-count-contacted', Object.keys(contactsDb).length);
    set('afr-tab-count-blacklist', Object.keys(blacklistDb).length);
  }

  function showToast(msg) {
    const toast = document.getElementById('afr-toast');
    if (!toast) return;
    toast.textContent = msg;
    toast.style.display = 'flex';
    clearTimeout(showToast._t);
    showToast._t = setTimeout(() => { toast.style.display = 'none'; }, 3600);
  }

  // =========================================================================
  // SUB-PANELS: API KEYS, DATA
  // =========================================================================
  let subpanelKind = '';

  function openSubpanel(kind, title) {
    subpanelKind = kind;
    document.getElementById('afr-subpanel-title').textContent = title;
    document.getElementById('afr-subpanel').classList.add('open');
  }

  function closeSubpanel() {
    subpanelKind = '';
    document.getElementById('afr-subpanel').classList.remove('open');
  }

  function subBody() { return document.getElementById('afr-subpanel-body'); }

  // ---- API keys ----
  function openKeysPanel() {
    if (!document.getElementById('afr-modal-overlay').classList.contains('open')) openWorkstation();
    openSubpanel('keys', 'API Keys');
    renderKeysPanel();
  }

  function renderKeysPanel() {
    if (subpanelKind !== 'keys') return;
    const owners = {};
    apiKeys.forEach(k => { if (k.ownerId) owners[k.ownerId] = (owners[k.ownerId] || 0) + 1; });
    const rows = apiKeys.map((k, i) => `
      <tr>
        <td style="font-family:monospace;">${maskKey(k.key)}${i === 0 ? ' <span class="afr-muted">(primary)</span>' : ''}</td>
        <td>${k.ownerId ? `<a href="https://www.torn.com/profiles.php?XID=${Number(k.ownerId)}" target="_blank" style="color:#93c5fd;">${escapeHtml(k.ownerName || k.ownerId)}</a> [${Number(k.ownerId)}]${owners[k.ownerId] > 1 ? ' <span class="afr-muted">(shares limit)</span>' : ''}` : '<span class="afr-muted">unknown – run Test</span>'}</td>
        <td>${k.off ? `<span class="afr-pill afr-pill-bad">OFF: ${escapeHtml(k.off)}</span>` : '<span class="afr-pill afr-pill-good">active</span>'}</td>
        <td><button class="afr-btn-tiny" data-key-remove="${i}">Remove</button></td>
      </tr>`).join('');
    const nOwners = activeOwnerCount();
    subBody().innerHTML = `
      <div class="afr-subpanel-note">
        Torn allows 100 requests/minute per <b>player</b>; all keys of one player share that. Keys from different players add speed:
        factions are scanned in parallel across them. <b>Public</b> access is enough. Keys are kept in this script's Tampermonkey storage only.
        A key that fails (bad key, too little access, paused, owner inactive/jailed) is switched off automatically.
        Only use other players' keys with their consent.<br>
        Note: this script and a1ry Company Recruit keep separate rate-limit counters, so don't scan with the same key in both at once.
      </div>
      ${apiKeys.length ? `<table class="afr-table"><thead><tr><th>Key</th><th>Owner</th><th>Status</th><th></th></tr></thead><tbody>${rows}</tbody></table>`
        : '<div class="afr-muted">No keys saved yet.</div>'}
      <div class="afr-subpanel-note" style="margin-top:8px;">Active: ${activeKeys().length} key(s) from ${nOwners} player(s) → up to ${nOwners} factions in parallel.</div>
      <textarea id="afr-keys-input" placeholder="Paste one or more 16-character keys (separated by commas, spaces or new lines)"></textarea>
      <div class="afr-row">
        <button class="afr-btn afr-btn-primary" id="afr-keys-add">Add keys</button>
        <button class="afr-btn afr-btn-secondary" id="afr-keys-test">Test all keys</button>
        <button class="afr-btn afr-btn-secondary" id="afr-keys-reenable">Re-enable all</button>
      </div>
      <div class="afr-row">
        <span>Max calls / minute per player</span>
        <input type="number" id="afr-keys-limit" min="10" max="100" value="${Number(settings.maxCallsPerMinute) || 90}">
        <span>Min gap between calls (ms)</span>
        <input type="number" id="afr-keys-gap" min="0" max="5000" value="${Number(settings.scanDelayMs) || 0}">
      </div>
      <div id="afr-keys-result" class="afr-subpanel-note"></div>
    `;
    const $ = id => document.getElementById(id);
    $('afr-keys-add').addEventListener('click', () => {
      const found = [...new Set(($('afr-keys-input').value.match(/[A-Za-z0-9]{16}/g) || []))];
      if (!found.length) { showToast('No 16-character keys found.'); return; }
      let added = 0;
      found.forEach(key => {
        const existing = apiKeys.find(k => k.key === key);
        if (existing) existing.off = null;
        else { apiKeys.push({ key, ownerId: 0, ownerName: '', off: null, addedAt: Date.now() }); added++; }
      });
      saveApiKeys();
      renderKeysPanel();
      testAllKeys();
      showToast(`${added} key(s) added. Testing...`);
    });
    $('afr-keys-test').addEventListener('click', testAllKeys);
    $('afr-keys-reenable').addEventListener('click', () => {
      apiKeys.forEach(k => { k.off = null; });
      saveApiKeys();
      renderKeysPanel();
      showToast('All keys switched back on.');
    });
    $('afr-keys-limit').addEventListener('change', e => {
      settings.maxCallsPerMinute = Math.max(10, Math.min(100, Number(e.target.value) || 90));
      saveSettings();
    });
    $('afr-keys-gap').addEventListener('change', e => {
      settings.scanDelayMs = Math.max(0, Number(e.target.value) || 0);
      saveSettings();
    });
    subBody().querySelectorAll('[data-key-remove]').forEach(btn => {
      btn.addEventListener('click', () => {
        const i = Number(btn.dataset.keyRemove);
        if (!confirm(`Remove key ${maskKey(apiKeys[i].key)}?`)) return;
        apiKeys.splice(i, 1);
        saveApiKeys();
        renderKeysPanel();
      });
    });
  }

  /** Checks every key: who owns it, and that it can read personal stats. 2 calls per key. */
  async function testAllKeys() {
    if (!apiKeys.length) { showToast('No keys to test.'); return; }
    const out = document.getElementById('afr-keys-result');
    if (out) out.textContent = 'Testing...';
    const lines = [];
    for (const k of apiKeys) {
      recordDirectCall(k);
      const r = await probeKeyOwner(k.key);
      if (!r.id) {
        const msg = `${r.code || '?'}: ${(r.error && r.error.error) || 'failed'}`;
        if (r.code && KEY_FATAL_CODES.includes(r.code)) k.off = msg;
        lines.push(`${maskKey(k.key)} – PROBLEM (${msg})`);
        await sleep(600);
        continue;
      }
      k.ownerId = r.id;
      k.ownerName = r.name;
      await sleep(600);
      recordDirectCall(k);
      try {
        const d = await httpGetJson(buildUrl(`/v2/user/${r.id}/personalstats?stat=xantaken`, k.key));
        if (d && d.error) {
          const code = Number(d.error.code);
          if (KEY_FATAL_CODES.includes(code)) k.off = `${code}: ${d.error.error}`;
          lines.push(`${maskKey(k.key)} (${r.name}) – PROBLEM (${code}: ${d.error.error})`);
        } else {
          k.off = null;
          lines.push(`${maskKey(k.key)} (${r.name}) – OK`);
        }
      } catch (e) {
        lines.push(`${maskKey(k.key)} (${r.name}) – network problem: ${e.message}`);
      }
      await sleep(600);
    }
    saveApiKeys();
    renderKeysPanel();
    const res = document.getElementById('afr-keys-result');
    if (res) res.innerHTML = lines.map(escapeHtml).join('<br>');
    addLog(`Key test: ${lines.join(' | ')}`, 'info');
  }

  // ---- Data: backup, caches, mail subject ----
  function openDataPanel() {
    openSubpanel('data', 'Data, Backup & Caches');
    const nChecked = Object.keys(checkedDb).length;
    const snap = GM_getValue(KEYS.SNAPSHOT, null);
    subBody().innerHTML = `
      <h4>Backup</h4>
      <div class="afr-subpanel-note">
        Contacted (${Object.keys(contactsDb).length}), blacklist (${Object.keys(blacklistDb).length}) and checked players (${nChecked}).
        Download a backup, or paste one below to merge it in (the newer contact date wins).
      </div>
      <div class="afr-row"><button class="afr-btn afr-btn-primary" id="afr-data-export">Download backup (.json)</button></div>
      <textarea id="afr-data-input" placeholder="Paste a backup or a Tampermonkey storage dump of this script here"></textarea>
      <div class="afr-row"><button class="afr-btn afr-btn-secondary" id="afr-data-import">Import / merge</button></div>

      <h4>Mail</h4>
      <div class="afr-row"><span>Subject for the Mail button</span><input type="text" id="afr-mail-subject" style="width:260px;" value="${escapeHtml(settings.mailSubject || '')}"></div>

      <h4>Caches</h4>
      <div class="afr-subpanel-note">
        Faction HoF: ${hofCache && hofCache.factions ? `${hofCache.factions.length} factions, loaded ${formatRelativeTime(hofCache.fetchedAt).toLowerCase()}` : 'not loaded'}.<br>
        Snapshot playtime: ${snap && snap.key ? `${escapeHtml(snap.oldDate)} → ${escapeHtml(snap.nowDate)} (${Number(snap.days)} days)` : 'not downloaded yet'}.<br>
        Checked players (failed the activity checks or dismissed, skipped for ${Number(settings.recheckDays) || 0} days): ${nChecked}.<br>
        Faction leaders (level / networth for the warning, refreshed after 3 days): ${Object.keys(leaderCache).length}.
      </div>
      <div class="afr-row">
        <button class="afr-btn afr-btn-secondary" id="afr-data-hof">Reload HoF</button>
        <button class="afr-btn afr-btn-secondary" id="afr-data-snap">Forget snapshot</button>
        <button class="afr-btn afr-btn-secondary" id="afr-data-checked">Forget checked players</button>
        <button class="afr-btn afr-btn-secondary" id="afr-data-leaders">Forget leaders</button>
      </div>`;
    const $ = id => document.getElementById(id);
    $('afr-data-export').addEventListener('click', exportBackup);
    $('afr-data-import').addEventListener('click', () => {
      const t = $('afr-data-input').value.trim();
      if (t) { importBackup(t); openDataPanel(); }
    });
    $('afr-mail-subject').addEventListener('change', e => { settings.mailSubject = e.target.value.trim(); saveSettings(); showToast('Mail subject saved.'); });
    $('afr-data-hof').addEventListener('click', async () => { await reloadHof(); if (subpanelKind === 'data') openDataPanel(); });
    $('afr-data-snap').addEventListener('click', () => {
      GM_setValue(KEYS.SNAPSHOT, null);
      snapshotMem = null;
      showToast('Snapshot forgotten; the next scan downloads it again.');
      openDataPanel();
    });
    $('afr-data-leaders').addEventListener('click', () => {
      leaderCache = {};
      saveLeaders();
      renderTabContent();
      showToast('Leader cache cleared; leaders are checked again as targets are found.');
      openDataPanel();
    });
    $('afr-data-checked').addEventListener('click', () => {
      if (!confirm(`Forget all ${Object.keys(checkedDb).length} checked players? They will be checked again (2 calls each).`)) return;
      checkedDb = {};
      saveChecked();
      showToast('Checked players forgotten.');
      openDataPanel();
    });
  }

  // =========================================================================
  // CONTENT TAB RENDERERS
  // =========================================================================
  function renderTabContent() {
    if (activeTab === 'active') renderCandidatesList();
    else if (activeTab === 'contacted') renderContactedList();
    else if (activeTab === 'blacklist') renderBlacklistList();
    else if (activeTab === 'logs') renderLogsList();
  }

  function sortTargets(list) {
    const nw = v => (v === null || v === undefined ? Infinity : v);
    return list.sort((a, b) => {
      switch (activeSort) {
        case 'play_desc': return (b.playMinPerDay || 0) - (a.playMinPerDay || 0);
        case 'travel_desc': return (b.travelsPerDay || 0) - (a.travelsPerDay || 0);
        case 'networth_asc': return nw(a.networth) - nw(b.networth);
        case 'networth_desc': return (b.networth || 0) - (a.networth || 0);
        case 'faction': return String(a.factionName || '').localeCompare(String(b.factionName || '')) || (b.xanPerDay || 0) - (a.xanPerDay || 0);
        case 'level_desc': return (b.level || 0) - (a.level || 0);
        case 'active_recent': return (b.lastActionTs || 0) - (a.lastActionTs || 0);
        case 'found_desc': return (b.foundAt || 0) - (a.foundAt || 0);
        default: return (b.xanPerDay || 0) - (a.xanPerDay || 0);
      }
    });
  }

  function factionLinkHtml(id, name) {
    return id
      ? `<a href="https://www.torn.com/factions.php?step=profile&ID=${Number(id)}" target="_blank">${escapeHtml(name || '#' + id)}</a>`
      : '<span class="afr-muted">?</span>';
  }

  function rankPill(rank) {
    return rank ? `<span class="afr-pill afr-pill-rank afr-tier-${escapeHtml(tierOf(rank))}">${escapeHtml(rank)}</span>` : '';
  }

  function matchesSearch(values) {
    return !searchQuery || values.some(v => v !== null && v !== undefined && String(v).toLowerCase().includes(searchQuery));
  }

  /** Top of a card: a red banner if the faction leader is above a limit, else a quiet leader line. */
  function leaderHtml(fid) {
    const l = leaderCache[fid];
    if (!l) {
      return `<div class="afr-leader-line"><span class="afr-muted">Leader not checked</span>
        <button class="afr-btn-tiny" data-check-leader="${Number(fid)}" title="2–3 API calls">Check leader</button></div>`;
    }
    const link = `<a href="https://www.torn.com/profiles.php?XID=${Number(l.id)}" target="_blank">${escapeHtml(l.name || '#' + l.id)}</a>`;
    const facts = `Lvl ${l.level ?? '?'} · NW $${l.networth === null ? '?' : formatCompactNumber(l.networth)}`;
    const warn = leaderWarnings(fid);
    if (warn.length) {
      return `<div class="afr-leader-warn" title="Leader checked ${formatRelativeTime(l.ts).toLowerCase()}">
        ⚠ Strong leader: ${link} · ${facts}<br><span>${escapeHtml(warn.join(' and '))} above your limit — careful before contacting.</span></div>`;
    }
    return `<div class="afr-leader-line" title="Leader checked ${formatRelativeTime(l.ts).toLowerCase()}">Leader ${link} · ${facts}</div>`;
  }

  function renderCandidatesList() {
    const container = document.getElementById('afr-tab-content');
    if (!container || activeTab !== 'active') return;
    const list = sortTargets(targets.filter(t => matchesSearch([t.name, t.id, t.factionName, t.factionId, t.factionRank, t.position, t.notes])));

    if (!list.length) {
      container.innerHTML = `
        <div class="afr-empty-state">
          <div class="afr-empty-title">No Targets</div>
          <div class="afr-empty-sub">${targets.length === 0
            ? 'Click "Start Scan" to find active, high-xanax members of the chosen Hall of Fame factions, at most a few per faction.'
            : 'No targets matched your search.'}</div>
        </div>`;
      return;
    }

    const usage = factionUsageMap();
    const cap = factionCap();
    let html = '<div class="afr-card-grid">';
    for (const t of list) {
      const prev = t.previousContactedAt
        ? `<span class="afr-pill afr-pill-recontact" title="Contacted before">Follow-up · last ${formatRelativeTime(t.previousContactedAt)}</span>` : '';
      const used = factionUsage(t.factionId, usage);
      html += `
        <div class="afr-card${leaderWarnings(t.factionId).length ? ' afr-card-warn' : ''}" data-id="${Number(t.id)}">
          ${leaderHtml(t.factionId)}
          <div class="afr-card-top">
            <div class="afr-card-user">
              <a href="https://www.torn.com/profiles.php?XID=${Number(t.id)}" target="_blank" class="afr-card-name">${escapeHtml(t.name)}</a>
              <span style="font-size:10px; color:#64748b;">[${Number(t.id)}]</span>
            </div>
            ${rankPill(t.factionRank)}
          </div>
          <div class="afr-card-faction">
            ${factionLinkHtml(t.factionId, t.factionName)}
            <span class="afr-muted">·</span><span>${escapeHtml(t.position || '?')}</span>
            <span class="afr-muted">·</span><span>${formatNumber(t.daysInFaction)}d in faction</span>
          </div>
          <div class="afr-stat-grid">
            <div class="afr-stat" title="Xanax taken per day over the last ${Number(t.periodDays)} days"><span class="v">${fmt(t.xanPerDay, 2)}</span><span class="l">Xanax/d</span></div>
            <div class="afr-stat" title="${Math.round(t.playMinPerDay || 0)} minutes played per day over the last ${Number(t.periodDays)} days"><span class="v">${fmt((t.playMinPerDay || 0) / 60, 1)}h</span><span class="l">Play/d</span></div>
            <div class="afr-stat" title="Trips abroad per day (${fmt(t.travelHoursPerDay, 1)} h/day travelling)"><span class="v">${fmt(t.travelsPerDay, 2)}</span><span class="l">Trips/d</span></div>
            <div class="afr-stat" title="$${formatNumber(t.networth)}"><span class="v">${formatCompactNumber(t.networth)}</span><span class="l">Networth</span></div>
          </div>
          <div class="afr-card-meta-row">
            <span>Lvl ${Number(t.level)}</span>
            <span>Active ${t.lastActionTs ? formatRelativeTime(t.lastActionTs).toLowerCase() : '?'}</span>
            ${t.snapshotMinPerDay != null ? `<span title="Snapshot average">Snap ${Math.round(t.snapshotMinPerDay)} min/d</span>` : ''}
            ${cap > 0 ? `<span title="Contacted + listed from this faction / lifetime cap">Faction cap ${used}/${cap}</span>` : ''}
            ${prev}
          </div>
          ${t.notes ? `<div class="afr-card-note">${escapeHtml(t.notes)}</div>` : ''}
          <div class="afr-card-actions">
            <div style="display:flex; gap:4px;">
              <button class="afr-btn-chat" data-act="chat" data-id="${Number(t.id)}" title="Open chat & move to Contacted">Chat</button>
              <button class="afr-btn-mail" data-act="mail" data-id="${Number(t.id)}" title="Open mail & move to Contacted">Mail</button>
            </div>
            <div class="afr-action-minor">
              <button class="afr-btn-tiny" data-act="note" data-id="${Number(t.id)}">Note</button>
              <button class="afr-btn-tiny" data-act="blacklist" data-id="${Number(t.id)}">Block</button>
              <button class="afr-btn-tiny" data-act="dismiss" data-id="${Number(t.id)}" title="Remove; skipped by scans for the recheck period">Dismiss</button>
            </div>
          </div>
        </div>`;
    }
    html += '</div>';
    container.innerHTML = html;

    container.querySelectorAll('[data-check-leader]').forEach(btn => {
      btn.addEventListener('click', e => { e.stopPropagation(); checkLeaderNow(btn.dataset.checkLeader, btn); });
    });

    container.querySelectorAll('[data-act]').forEach(btn => {
      btn.addEventListener('click', e => {
        e.stopPropagation();
        const id = btn.dataset.id;
        const t = targets.find(x => String(x.id) === String(id));
        if (!t) return;
        const a = btn.dataset.act;
        if (a === 'chat') triggerChat(t);
        else if (a === 'mail') triggerMail(t);
        else if (a === 'note') editNote(id, false);
        else if (a === 'blacklist') blacklistPlayer(t);
        else if (a === 'dismiss') dismissTarget(id);
      });
    });
  }

  function renderContactedList() {
    const container = document.getElementById('afr-tab-content');
    if (!container || activeTab !== 'contacted') return;
    const all = Object.values(contactsDb);
    if (!all.length) {
      container.innerHTML = `
        <div class="afr-empty-state">
          <div class="afr-empty-title">No Contacted Players Yet</div>
          <div class="afr-empty-sub">Players you Chat or Mail appear here. They count towards their faction's lifetime cap, and are hidden from scans during the cooldown.</div>
        </div>`;
      return;
    }
    const list = all.filter(c => matchesSearch([c.name, c.id, c.factionName, c.factionId, c.factionRank, c.notes, c.status]))
      .sort((a, b) => (b.contactedAt || 0) - (a.contactedAt || 0));
    if (!list.length) {
      container.innerHTML = '<div class="afr-empty-state"><div class="afr-empty-title">No Matching Contacted Players</div></div>';
      return;
    }
    const usage = factionUsageMap();
    const cap = factionCap();
    const cdMs = cooldownMs();
    let html = `
      <table class="afr-table">
        <thead><tr><th>Player</th><th>Faction</th><th>When Found</th><th>Contacted</th><th>Status</th><th>Notes</th><th>Actions</th></tr></thead>
        <tbody>`;
    for (const c of list) {
      const elapsed = Date.now() - (c.contactedAt || 0);
      const daysAgo = Math.floor(elapsed / 86400000);
      const status = c.status === 'joined'
        ? '<span class="afr-pill afr-pill-good">Joined</span>'
        : (elapsed < cdMs
          ? `<span class="afr-pill afr-pill-cooldown">Cooldown (${Math.max(1, Math.ceil((cdMs - elapsed) / 86400000))}d left)</span>`
          : '<span class="afr-pill afr-pill-recontact">Eligible for follow-up</span>');
      const stats = c.xanPerDay != null
        ? `xan ${fmt(c.xanPerDay, 2)}/d · ${fmt((c.playMinPerDay || 0) / 60, 1)}h/d · ${fmt(c.travelsPerDay, 2)} trips/d<br><span class="afr-muted">NW ${formatCompactNumber(c.networth)} · lvl ${Number(c.level) || '?'}</span>`
        : '<span class="afr-muted">–</span>';
      html += `
        <tr>
          <td><a href="https://www.torn.com/profiles.php?XID=${Number(c.id)}" target="_blank" style="color:#60a5fa; font-weight:700; text-decoration:none;">${escapeHtml(c.name)}</a>
            <span style="font-size:10px; color:#64748b; margin-left:4px;">[${Number(c.id)}]</span></td>
          <td class="afr-card-faction" style="display:table-cell;">${factionLinkHtml(c.factionId, c.factionName)} ${rankPill(c.factionRank)}
            ${cap > 0 && c.factionId ? `<br><span class="afr-muted">cap ${factionUsage(c.factionId, usage)}/${cap}</span>` : ''}</td>
          <td style="font-size:11px;">${stats}</td>
          <td>${daysAgo === 0 ? 'Today' : `${daysAgo}d ago`}${(c.contactCount || 1) > 1 ? ` <span class="afr-muted">(${Number(c.contactCount)}×)</span>` : ''}<br><span class="afr-muted">${escapeHtml(c.method || '')}</span></td>
          <td>${status}</td>
          <td><span style="font-size:11px; color:#cbd5e1; cursor:pointer;" data-edit-note="${Number(c.id)}" title="Click to edit">${c.notes ? escapeHtml(c.notes) : '<span style="color:#475569;">+ Add note</span>'}</span></td>
          <td><div style="display:flex; gap:4px; flex-wrap:wrap;">
            <button class="afr-btn-tiny" data-rechat="${Number(c.id)}">Chat</button>
            <button class="afr-btn-tiny" data-remail="${Number(c.id)}">Mail</button>
            <button class="afr-btn-tiny" data-joined="${Number(c.id)}">${c.status === 'joined' ? 'Not joined' : 'Joined'}</button>
            <button class="afr-btn-tiny" data-del-contact="${Number(c.id)}">Delete</button>
          </div></td>
        </tr>`;
    }
    html += '</tbody></table>';
    container.innerHTML = html;

    container.querySelectorAll('[data-edit-note]').forEach(el => el.addEventListener('click', () => editNote(el.dataset.editNote, true)));
    container.querySelectorAll('[data-rechat]').forEach(el => el.addEventListener('click', () => { const c = contactsDb[el.dataset.rechat]; if (c) triggerChat(c); }));
    container.querySelectorAll('[data-remail]').forEach(el => el.addEventListener('click', () => { const c = contactsDb[el.dataset.remail]; if (c) triggerMail(c); }));
    container.querySelectorAll('[data-joined]').forEach(el => el.addEventListener('click', () => toggleJoined(el.dataset.joined)));
    container.querySelectorAll('[data-del-contact]').forEach(el => {
      el.addEventListener('click', () => {
        const id = el.dataset.delContact;
        if (!confirm(`Remove ${contactsDb[id]?.name} from the contacted history? They no longer count towards their faction's cap and can show up in scans again.`)) return;
        delete contactsDb[id];
        saveContacts();
        renderContactedList();
        updateCandidateCounters();
        updateSelectionSummary();
        showToast('Contact removed.');
      });
    });
  }

  function renderBlacklistList() {
    const container = document.getElementById('afr-tab-content');
    if (!container || activeTab !== 'blacklist') return;
    let list = Object.values(blacklistDb);
    if (!list.length) {
      container.innerHTML = `<div class="afr-empty-state"><div class="afr-empty-title">Blacklist is Empty</div>
        <div class="afr-empty-sub">Players you Block never appear in scans again and are listed here.</div></div>`;
      return;
    }
    list = list.filter(b => matchesSearch([b.name, b.id, b.reason, b.factionName]));
    if (!list.length) {
      container.innerHTML = '<div class="afr-empty-state"><div class="afr-empty-title">No Matching Blacklisted Players</div></div>';
      return;
    }
    let html = '<table class="afr-table"><thead><tr><th>Player</th><th>Faction</th><th>Reason</th><th>Date Added</th><th>Action</th></tr></thead><tbody>';
    for (const b of list) {
      html += `
        <tr>
          <td><a href="https://www.torn.com/profiles.php?XID=${Number(b.id)}" target="_blank" style="color:#f87171; font-weight:700; text-decoration:none;">${escapeHtml(b.name)}</a>
            <span style="font-size:10px; color:#64748b; margin-left:4px;">[${Number(b.id)}]</span></td>
          <td class="afr-card-faction" style="display:table-cell;">${b.factionId ? factionLinkHtml(b.factionId, b.factionName) : '<span class="afr-muted">–</span>'}</td>
          <td>${escapeHtml(b.reason || 'None stated')}</td>
          <td>${b.date ? new Date(b.date).toLocaleDateString() : '?'}</td>
          <td><button class="afr-btn-tiny" data-unblacklist="${Number(b.id)}">Unblock</button></td>
        </tr>`;
    }
    html += '</tbody></table>';
    container.innerHTML = html;
    container.querySelectorAll('[data-unblacklist]').forEach(btn => {
      btn.addEventListener('click', () => {
        delete blacklistDb[btn.dataset.unblacklist];
        saveBlacklist();
        renderBlacklistList();
        updateCandidateCounters();
        showToast('Player removed from the Blacklist.');
      });
    });
  }

  function renderLogsList() {
    const container = document.getElementById('afr-tab-content');
    if (!container || activeTab !== 'logs') return;
    const reversed = [...scanLogs].reverse();
    container.innerHTML = '<div class="afr-log-console">' + (reversed.length
      ? reversed.map(log => `<div class="afr-log-item ${escapeHtml(log.type)}"><span class="afr-log-time">[${escapeHtml(log.timeFormatted)}]</span><span>${escapeHtml(log.message)}</span></div>`).join('')
      : '<div style="color:#475569;">No scan logs recorded yet.</div>') + '</div>';
  }

  // =========================================================================
  // DOCK BUTTON
  // =========================================================================
  function injectDockButton() {
    let btn = document.getElementById('afr-dock-btn');
    if (!btn) {
      btn = document.createElement('button');
      btn.id = 'afr-dock-btn';
      btn.type = 'button';
      btn.className = 'root___zZRe1 root___mRtyn';
      btn.title = 'a1ry Faction Recruit (Alt+G)';
      btn.setAttribute('data-prevent-flyout-swipe', 'true');
      btn.setAttribute('aria-label', 'a1ry Faction Recruit');
      btn.innerHTML = `
        <svg class="afr-dock-svg" viewBox="0 0 24 24" width="20" height="20" aria-hidden="true">
          <defs>
            <linearGradient id="afrFlagGrad" x1="0%" y1="0%" x2="0%" y2="100%">
              <stop offset="0%" stop-color="#fefce8" />
              <stop offset="40%" stop-color="#fde047" />
              <stop offset="100%" stop-color="#ca8a04" />
            </linearGradient>
          </defs>
          <path fill="url(#afrFlagGrad)" d="M14.4 6L14 4H5v17h2v-7h5.6l.4 2h7V6z" />
        </svg>
        <span class="afr-dock-badge" id="afr-dock-badge" style="display:none;"></span>`;
      btn.addEventListener('click', e => { e.preventDefault(); e.stopPropagation(); toggleWorkstation(); });
    }
    const badge = btn.querySelector('#afr-dock-badge');
    if (badge) {
      badge.textContent = targets.length;
      badge.style.display = targets.length > 0 ? 'inline-flex' : 'none';
    }

    const anchor = document.getElementById('notes_panel_button') ||
      document.querySelector('button[title="Notes" i], [aria-label="Notes" i], [id*="notes_panel_button"]') ||
      document.getElementById('people_panel_button') ||
      document.querySelector('#chatRoot button[id*="_panel_button"]');
    if (anchor && anchor.parentNode) {
      btn.classList.remove('afr-floating-dock');
      if (btn.parentNode !== anchor.parentNode) anchor.parentNode.insertBefore(btn, anchor);
      if (anchor.offsetHeight > 0) {
        btn.style.height = `${anchor.offsetHeight}px`;
        btn.style.width = `${anchor.offsetWidth || anchor.offsetHeight}px`;
      }
      return;
    }
    btn.classList.add('afr-floating-dock');
    if (btn.parentNode !== document.body && document.body) document.body.appendChild(btn);
  }

  let domDebounceTimer = null;
  const pageObserver = new MutationObserver(() => {
    if (domDebounceTimer) clearTimeout(domDebounceTimer);
    domDebounceTimer = setTimeout(injectDockButton, 200);
  });

  // =========================================================================
  // BOOTSTRAP
  // =========================================================================
  function init() {
    initUI();
    pageObserver.observe(document.body, { childList: true, subtree: true });
    if (typeof GM_registerMenuCommand === 'function') {
      GM_registerMenuCommand('Open a1ry Faction Recruit (Alt+G)', toggleWorkstation);
      GM_registerMenuCommand('API Keys', openKeysPanel);
    }
    window.addEventListener('keydown', e => {
      // e.code so it also works on macOS, where Option+G types a symbol
      if (e.altKey && !e.ctrlKey && !e.metaKey && e.code === 'KeyG') {
        e.preventDefault();
        toggleWorkstation();
      }
    });
    setInterval(injectDockButton, 1000);
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
