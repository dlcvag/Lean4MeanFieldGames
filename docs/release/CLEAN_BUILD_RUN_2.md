# Clean build run 2: the corrected recipe, from an empty home

Date: 27 December 2026. Source: commit `3f27482c8` of the branch `release/v0.1`, through the
snapshot of [dry run 10](SNAPSHOT_DRY_RUN_10.md). [Run 1](CLEAN_BUILD_RUN_1.md) found three
faults in the instructions, which were then corrected. This run follows the corrected
instructions exactly, to see whether they now work as written.

**Result.** Every step passed at the first attempt, with no step added and none repeated, and
the clone's `git status` was empty after the builds and at the end.

## What was done

1. The tree of dry run 10 (16,413 paths) was committed as the one commit of a new local
   repository, which stood in for the public one.
2. Every command ran with an empty `HOME`, a `PATH` of system folders, elan, Python and TeX only,
   and no other variable of the machine, as in run 1.
3. The steps of `docs/SETUP.md` ("Creating a store") and of the README ("Build") were run in
   order by one script, which stopped at the first build that failed. None did. The builds of
   the project ran with `LEAN_NUM_THREADS=4`, as the README now says.

Machine and versions as in run 1: Apple M3 Max, 16 cores, 48 GB of memory, Lean 4.35.0, Lake
5.0.0, Python 3.12.0.

## Steps and times

| Step | Result | Time |
|---|---|---|
| Clone into `store-build` | passed | 3 s |
| `lake exe cache get` | passed | 6 min |
| TauCeti prebuild, `LEAN_NUM_THREADS=4` | passed, 7,551 jobs | 31 min |
| `lake build Mathlib`, the step run 1 found missing | passed, 9,049 jobs | 6 s |
| Move the packages and `chmod -R a-w` | store of 14 GB | 9 s |
| `mfg.py link-store`, `mfg.py doctor` | "all checks passed" | 7 s |
| `lake build`, four jobs | passed at the first attempt, 11,185 jobs | 60 min |
| `lake build Challenges`, four jobs | passed, 9,939 jobs | 16 min |
| `lake build` in `examples/AlmadehBakaryanGomesUcer2026` | passed | 1.5 min |
| `lake build` in `examples/AshrafyanGomes2026` | passed | 2.5 min |
| `lake build` in `examples/FerreiraGomesUcer2025` | passed | 2 min |
| `lake build` in the two `GomesPimentelSanchezMorgado` packages | passed | under 1 min each |
| `lake build` in `examples/GomesRicciardi2026` | passed | 7.5 min |
| `lake build` in `examples/GomesUcer2026` | passed | 9 min |
| `mfg.py doctor`, after the builds | "all checks passed" | 6 s |
| `mfg.py check` | exit 0 | 35 min |
| `python3 -m unittest discover -s tests` | 1,199 tests, OK | 6.5 min |
| `mfg.py verify-paper GomesUcer2026` | 9 of 9 targets pass in its two challenges, `check_axioms` OK | 1.5 min |
| `mfg.py verify-paper FerreiraGomesUcer2025` | 7 of 7 targets pass in its two challenges, `check_axioms` OK | 1 min |
| `mfg.py coherence`, `state --check`, `papers --check` | 1,880 notes and 0 problems, current, current | 15 s |

From the clone to the last check: 3 hours and 2 minutes.

`mfg.py check` reported `check_replay: OK (44908 declarations in 2579 modules)`, 574 challenges
checked and none trusted on a receipt, `check_axioms: OK (38596 declarations)`, and built
`book_of_results.pdf` and `status_edition.pdf`. These are the figures of the gate on the branch
at `3f27482c8`, so the snapshot loses nothing the checks read.

The log has no "permission denied" and no error line. The first paper package took 1.5 minutes
here and 21 minutes in run 1. Why wasn't looked into.

## Disk and memory

Sizes at the end: the store 14 GB, the clone's `.lake` 23 GB, the seven paper packages' `.lake`
folders 4.3 GB together, and Mathlib's download cache 0.5 GB: about 42 GB, as in run 1, so the
README's "about 45 GB" holds.

Free disk, read at the end of each step, fell from 80 GB at the start to 34 GB at the end, by
46 GB, and never rose between two steps: the build's own files account for all but about 4 GB
of it. In run 1 the 16-core build
took about 30 GB of swap besides. Swap wasn't measured during this run. At its end the machine
had 5 GB of swap allocated.

## Findings

None new. Of run 1's findings, 1, 2 and 3 are confirmed fixed by this run. Findings 4, 5 and 6
are open as they were: `docs/SETUP.md` still gives the private repository's clone address, the
warning about the module system was printed 3,210 times for 2,431 files, and
[CLEAN_BUILD.md](CLEAN_BUILD.md) below its first paragraph is still the inspection of 20
November.

## What this doesn't show

- **The built commit isn't the branch's tip.** After the snapshot was taken, two merges brought
  rewording into the branch (`64184d37c` and `e7e54ccf5`): 14 files about one book, and the
  Fidelity, "Why it matters" and "Proof idea" text of 80 notes. No file under `lean/`,
  `Challenges/`, `examples/` or `reviews/` differs between `3f27482c8` and `e7e54ccf5`, nor does
  the ledger, so what was compiled and replayed here is what the tip holds. The book's PDFs and
  the unit tests weren't rebuilt and rerun on the tip from an empty home, and the release's own
  snapshot, of a later commit still, wasn't built.
- Elan and the Lean toolchain were already installed and were reused. Installing them wasn't
  tested, nor was any machine but this one, nor Linux, nor a machine with less memory.
- The clone came from a local stand-in. The public repository's address, its default branch and
  what GitHub shows weren't exercised.
- A bare `lake build` with no job limit wasn't tried again, so whether a machine with more memory
  needs the limit isn't known.
- `mfg.py cache-populate` and the downstream example of `docs/release/downstream-example/`
  weren't run.

The build folder, `~/WorkLocal/lean4mfg/clean-build-v0.1-run2/`, 42 GB, is outside the
repository, with its logs.
