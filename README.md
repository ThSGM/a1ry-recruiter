# a1ry Faction Recruit

A Tampermonkey userscript for finding faction recruits in Torn. It scans members of
Hall of Fame ranked factions (Platinum down to Bronze) and keeps the active ones: high
daily playtime, xanax use and travel, with networth in a range you choose. It contacts
at most a few people per faction, so no one faction gets bombed with messages, and
opens a chat or mail to each in one click.

**Author:** a1ry [3583932]

**Notes:** Tested on desktop only. It needs a Torn API key with **Public** access.

## Install

1. Install [Tampermonkey](https://www.tampermonkey.net/).
2. Open `a1ry-faction-recruit.user.js` in this repo → click **Raw** → Tampermonkey
   picks it up and prompts to install.
3. Updates: Tampermonkey checks this repo automatically (via `@updateURL`), or
   trigger it manually from the Tampermonkey dashboard → **Utilities → Check
   for userscript updates**.

## Use

1. On any Torn page, click the flag button in the bottom dock (or press **Alt+G**).
2. Click **API Keys** and paste a Public key (keys from several players scan factions
   in parallel; Torn's 100 calls/minute limit is per player).
3. **Factions:** tick HoF divisions (click a tier name to tick all of it), pick a band
   within each division (Bottom 25%, 25–50%, 50–75%, Top 25%, All), and optionally a
   random number of factions, names / IDs to skip and a respect cap.
4. **Members / Activity:** set the position keywords to skip (leader, council, staff),
   days in faction, the snapshot playtime gate, and the playtime / xanax / travel /
   networth thresholds over the last N days.
5. **Outreach:** set **Max per Faction** (lifetime: everyone ever contacted from a
   faction counts) and click **Start Scan**.
6. Each target card has **Chat** and **Mail**. Either one opens the message and
   moves the player to **Contacted**.
7. **Leader warning:** cards turn red, with a "Strong leader" banner, when the target's
   faction leader is above **Warn if Leader Lvl > / NW >** (default level 90 / $15b;
   0 switches a limit off). The leader is looked up once per faction (1–2 API calls,
   cached for 3 days). Older cards show a **Check leader** button instead.

A scan can be paused, or interrupted by a reload or the daily API limit. **Resume
Run** continues where it stopped. **New Run** rebuilds the faction list from the
current settings.

## How it works (cheapest checks first)

1. **Faction Hall of Fame** (`/torn/factionhof?cat=rank`): ~18 calls, cached for 3 days.
2. **Per-faction cap:** a faction already at its cap costs nothing. Otherwise its members
   are shuffled and the scan moves on once the cap is reached.
3. **Faction members** (1 call per faction): free filters on position, days in faction,
   level and last action.
4. **Snapshot gate:** `/user/snapshot` today minus N days ago gives everyone's average
   playtime for 2 calls a day in total (cached for the day).
5. **Personal stats** now and N days ago (2 calls per survivor). Players who fail are
   skipped for the "Recheck after" period, so reruns don't pay for them again.

## API usage / ToS

- Data storage: only in this userscript's Tampermonkey storage, on your device
- Data sharing: none
- Purpose of use: personal use, finding members for your faction
- Key storage: Tampermonkey storage for this script (use others' keys only with their consent)
- Key access level: Public

## Backup

**Data → Download backup** saves the contacted list, blacklist and checked players
as JSON; paste a backup back in to merge it.
