# Clean build run 1: a snapshot of `release/v0.1` built from an empty home

Date: 26 December 2026. Source: commit `d8e195f88` of the branch `release/v0.1`. This is the
first time the clean build was run: [CLEAN_BUILD.md](CLEAN_BUILD.md) is a source inspection of 20
November 2026 and ran nothing.

**Result.** After one step that `docs/SETUP.md` lacks (finding 1), everything the README's
"Build" section and `docs/SETUP.md` ask a reader to run passed, and the clone's `git status` was
empty at the end.

## What was done

1. A fresh snapshot of `d8e195f88` was made with `tools/release/snapshot.py` (16,298 paths kept,
   545 removed), and committed as the one commit of a new local repository. That repository
   stood in for the public one, which doesn't exist yet.
2. Every command ran with an empty `HOME`, a `PATH` of system folders, elan, Python and TeX only,
   and no other variable of the machine, so that no Mathlib store, Lake cache, build lock, replay
   receipt or Git configuration of the machine was seen.
3. The steps of `docs/SETUP.md` ("Creating a store") and of the README ("Build") were followed
   in order, from a clone of the stand-in repository.

Machine: Apple M3 Max, 16 cores, 48 GB of memory, macOS 26.7.3. Lean 4.35.0 and Lake 5.0.0 from
the pinned toolchain, Python 3.12.0, Git 2.51.1.

## Steps and times

| Step | Result | Time |
|---|---|---|
| Clone into `store-build` | all ten packages at the manifest's revisions | 3 s |
| `lake exe cache get` | 9,034 Mathlib files downloaded and unpacked | 6 min |
| TauCeti prebuild, `LEAN_NUM_THREADS=4` | passed, 7,551 jobs | 28 min |
| Move the packages and `chmod -R a-w` | store of 14 GB | 14 s |
| `mfg.py link-store`, `mfg.py doctor` | "all checks passed" | 10 s |
| `lake build`, first attempt | **failed**, "permission denied" (finding 1) | 10 s |
| `lake build Mathlib` in `store-build`, on the thawed store, then frozen again | passed, 9,049 jobs, three files written | 13 s |
| `lake build`, on 16 cores | passed, 11,184 jobs (finding 2) | 69 min |
| `lake build Challenges`, `LEAN_NUM_THREADS=4` | passed, 9,937 jobs | 18 min |
| `lake build` in `examples/AlmadehBakaryanGomesUcer2026` | passed | 21 min |
| `lake build` in `examples/AshrafyanGomes2026` | passed | 5 min |
| `lake build` in `examples/FerreiraGomesUcer2025` | passed | 2 min |
| `lake build` in the two `GomesPimentelSanchezMorgado` packages | passed | under 1 min each |
| `lake build` in `examples/GomesRicciardi2026` | passed | 8 min |
| `lake build` in `examples/GomesUcer2026` | passed | 9 min |
| `mfg.py doctor`, after the builds | "all checks passed" | 7 s |
| `mfg.py check` | exit 0 | 35 min |
| `python3 -m unittest discover -s tests` | 1,199 tests, OK | 6 min |
| `mfg.py verify-paper GomesUcer2026` | 4 of 4 targets pass, `check_axioms` OK (4,581 declarations) | 38 s |
| `mfg.py coherence`, `state --check`, `papers --check` | 1,859 notes and 0 problems, current, current | 7 s |

`mfg.py check` reported `check_replay: OK (44652 declarations in 2568 modules)`, 571 challenges
checked and none trusted on a receipt, `check_axioms: OK (38340 declarations)`, and built
`book_of_results.pdf` and `status_edition.pdf`. These are the figures of the gate on the branch
itself, so the snapshot loses nothing the checks read. From the clone to the last check, about
three and a half hours of work.

Sizes at the end: the store 14 GB, the clone's `.lake` 23 GB, the seven paper packages' `.lake`
folders 4.1 GB together, and Mathlib's download cache 0.5 GB: about 42 GB.

## Findings

1. **The store recipe of `docs/SETUP.md` leaves three files unwritten, and a frozen store then
   stops the first build.** `lake build` failed in ten seconds with "permission denied (error
   code: 13)" for the hash files of `Mathlib.RingTheory.Ideal.Basis` (`.c.hash`),
   `Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting` (`.ir.hash`) and
   `Mathlib.CategoryTheory.Monoidal.Rigid.Braided` (`.olean.server.hash`). Lake wanted to
   write them into the store, which `lake exe cache get` and the TauCeti prebuild had left
   without them. Why those three weren't looked into. Running `lake build Mathlib` in
   `store-build` before the move writes exactly those three files, in 13 seconds, and the build
   then passes. The recipe needs that line before the `mv`.
2. **A bare `lake build` on 16 cores doesn't fit in 48 GB.** It took about 30 GB of swap, and
   free disk fell from 71 GB to 24 GB while it ran. `lake build Challenges` started the same
   way and was stopped at 34 GB of swap and 20 GB free. With `LEAN_NUM_THREADS=4` everything
   after it ran with free disk steady between 36 and 41 GB. The README gives no job limit and
   no memory requirement.
3. **The disk figure is low.** The README and the release notes say about 25 GB (13 GB for the
   store and 10 GB for a build). Measured: 14 GB for the store, 23 GB for the library and
   challenges, 4 GB for the paper packages, 0.5 GB for the download cache, so about 42 GB,
   before any swap.
4. **`docs/SETUP.md` gives the private repository's clone address.** It must name the public
   repository once that exists.
5. **Every project file prints a warning,** "imports `Mathlib` from package `mathlib`, which is
   designed for use with the module system". It is harmless, and it was printed for each of about 2,400 files, more
   than once for some.
6. **[CLEAN_BUILD.md](CLEAN_BUILD.md) is out of date.** It describes 20 November and says no build was
   run. It now opens with a pointer to this record, and the rest of it wasn't revised.

Findings 1, 2 and 3 were fixed on 27 December 2026, by the owner's decision, in `docs/SETUP.md`,
the README, the release notes and `CONTRIBUTING.md`: the store recipe has the `lake build Mathlib`
step, the build commands carry `LEAN_NUM_THREADS=4`, and the disk figure is about 45 GB. The
corrected recipe was then run from an empty home, and passed with no step added:
[CLEAN_BUILD_RUN_2.md](CLEAN_BUILD_RUN_2.md). Findings 4, 5 and 6 are open.

## What this doesn't show

- Elan and the Lean toolchain were already installed and were reused. Installing them wasn't
  tested, nor was any machine but this one, nor Linux, nor a machine with less memory.
- The clone came from a local stand-in. The public repository's address, its default branch and
  what GitHub shows weren't exercised.
- The snapshot was of `d8e195f88`. The release's snapshot will be of a later commit, which
  holds at least this record, and that snapshot wasn't built.
- `mfg.py cache-populate` and the downstream example of `docs/release/downstream-example/`
  weren't run.
- The build folder, `~/WorkLocal/lean4mfg/clean-build-v0.1/`, was deleted after this record was
  written, by the owner's decision. The logs are kept outside the repository.
