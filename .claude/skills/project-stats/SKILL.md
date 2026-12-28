---
name: project-stats
description: Report the current numbers for the Lean4MFG project — results proved, in progress and queued, by part and chapter; what's in the book; what awaits a person or an audit; lines of Lean; delegated work; the Codex budget; recent activity; and paper and book coverage. Use this whenever someone asks for statistics, status, numbers, a dashboard or a progress summary, or asks how much is proved, what's pending, what's running, or how many runs are left, even if they don't say "statistics". It isn't for judging whether the project is on track or the statements are right: that's the project-audit skill.
---

# Project statistics

Run the script, and report what it prints. It only reads files. It never builds, and changes nothing.

```bash
python3 .claude/skills/project-stats/scripts/stats.py
```

Add `--json` for the same data in a form other tools can read.

## How to report

- Lead with the headline: results proved out of the total, and what's in the book.
- Show the tables that answer what was asked. If the question is narrow, such as "how many Codex runs are left?", give just that.
- Say anything the script flags as stale. The results come from `docs/ledger.csv`, which is only as current as the last `mfg.py` refresh. If the script says the Lean is newer than the ledger, say so, and offer to run `python3 tools/mfg.py refresh`, which does write files.
- Report numbers, not judgements. Don't call progress good or bad, and don't estimate how long anything will take, unless you're asked.
- If a number looks wrong, say what you checked. Don't fix anything as part of this skill.

Coverage of a book counts notes citing it, against its inventory. A note citing a book doesn't mean that it covers one of its numbered results, so call this an upper-bound indicator until per-result mapping exists.
