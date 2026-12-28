# Delegated tasks

Self-contained tasks that another system develops independently, in its own clone. Nothing reaches the main project until it has passed every gate on a trial merge.

| File | Purpose |
|---|---|
| `<ID>/TASK.md` | The instructions, complete enough to work without other context |
| `<ID>/packet.toml` | Who it's assigned to, the task records it covers, and the only files it may change. `land = false` marks work never meant to reach `main`: `watch` says so, and `land` refuses it. `writes_interface = true`, with a `writes_interface_reason`, is required for a packet that may write an `Interface/` file, and no packet may write a `Spec/` file |
| `<ID>/source/` | Existing code to start from |
| `<ID>/REPORT.md` | Written by the worker when finished |

**To start a task,** run `python3 tools/mfg.py delegate <ID>`, which creates a clone in `~/WorkLocal/lean4mfg/delegated/<ID>/` with pushing disabled. Then run `python3 tools/mfg.py dispatch <ID>`. For a Codex task, that starts Codex in the background, once a person has set a budget, and `--dry-run` shows the command. For an Antigravity task, which has no command line here, it prints the prompt to paste into that folder.

**To build,** run `python3 <path to the main checkout>/tools/mfg.py with-slot -- lake build X` from your clone. The machine builds one Lean project at a time, and this waits for its turn. Never run `lake build` bare.

**To see how it's going,** run `python3 tools/mfg.py watch`, which changes nothing.

**Before reporting,** a worker runs `python3 tools/mfg.py preflight` in its clone. It checks the notes and challenge configurations the branch changes, in seconds and without compiling, and prints one line per problem. Put it in a packet's "When you're done" section: packets' `TASK.md` are written by hand or by a draft's own generator, and no template in `tools/` or `tasks/` produces them. The two rules workers break most: front matter values are JSON, so double every backslash (`\\to`, not `\to`); and `lean`, `sources`, `tags` and `aliases` are lists, even with one entry.

**To check it,** run `python3 tools/mfg.py collect <ID>`. It fetches the work, refuses any change outside the allowed files, and runs every gate on a trial merge. It doesn't merge.

**To land it,** run `python3 tools/mfg.py land <ID>`, which does the same checks, and refuses unless each note the work proves has what section 7 of `plan.md` requires before proof. Then it merges into `main` locally, and updates the records. It never pushes, and on any refusal `main` is unchanged.

**Records.** These commands keep `tasks/*.toml` true, for every task the packet's `tasks` list names. An attempt is counted when a worker starts: by `dispatch` for Codex, and otherwise by `delegate` and by a `collect` that fails. Attempts never fall, and at 3 a task needs a person's decision.

Target statements are written and audited separately, so a worker proves a fixed contract and can't change it.

**Audits.** `python3 tools/mfg.py dispatch-audit <note>...` starts Codex auditing notes in the main checkout, within the budget. Its sandbox can't write to `.git`, so it only writes comparisons. `python3 tools/mfg.py audit-collect` then records each pass against the fingerprint taken before the run started, and a comparison older than the run never counts. Delegated Codex work may also be left uncommitted for the same reason, and is committed for it after a person or Claude has looked at it.
