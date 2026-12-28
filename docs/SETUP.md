# Machine setup

## Where things live

| Item | Location | Why |
|---|---|---|
| Main checkout | `<repository>` | Syncs `vault/` and `literature/` |
| `.git`, `.lake` in the main checkout | Excluded from Dropbox | Syncing them risks corruption and gigabytes of churn |
| Mathlib store | `~/WorkLocal/lean4mfg/mathlib-store/<lean version>-<mathlib revision>/` | One read-only copy, shared by all checkouts |
| Build slot | `~/WorkLocal/lean4mfg/build.lock` | One lock for the machine's one Lean build at a time. See `mfg.py slot` and `with-slot`. `MFG_BUILD_LOCK` names another file, for tests |
| Light place and records lock | `light.lock` and `records.lock`, beside the build lock | One small build beside the slot's holder (`with-slot --light`), and one commit on `main` at a time, which waits for a landing and not for a check (`with-slot --records`) |
| Agent worktrees, from Stage 3 | `~/WorkLocal/lean4mfg/worktrees/<worker>/` | Build churn stays out of Dropbox |

On another machine, clone from GitHub rather than relying on Dropbox for the repository, since Dropbox doesn't deliver `.git`.

**Excluded folders lose their exclusion if deleted and recreated.** So never delete `.lake` or `.git` by hand without restoring it, and run `doctor` afterwards. To exclude a folder:

```bash
xattr -w com.dropbox.ignored 1 .lake
```

## A new clone, when the store exists

```bash
python3 tools/mfg.py link-store
```

```bash
LEAN_NUM_THREADS=4 lake build
```

```bash
python3 tools/mfg.py doctor
```

**Limit the jobs of a first build.** Lake starts one compilation for each core, and one `lean` process can take 5 GB. On a machine with 16 cores and 48 GB of memory, a bare `lake build` of the library took about 30 GB of swap, and `LEAN_NUM_THREADS=4` kept it within memory. Four jobs fit in 48 GB; raise the number if you have more memory. The challenges and the paper packages were built with four jobs in about an hour. A checkout with the library, the challenges and every paper package built takes about 27 GB, besides the store.

## Creating a store

A store is named after the Lean version and Mathlib revision, and contains Lake's `packages` folder: Mathlib, TauCeti and the packages they depend on. Create one once per pin. This example is for the current pin, from a temporary checkout outside Dropbox:

```bash
git clone https://github.com/dlcvag/Lean4MeanFieldGames.git ~/WorkLocal/lean4mfg/store-build
```

```bash
cd ~/WorkLocal/lean4mfg/store-build && lake exe cache get
```

TauCeti has no shared cache we use, and a read-only store can't build anything later, so build the TauCeti folders the interface may import before moving the store. Its `Analysis`, `MeasureTheory` and `Probability` folders and what they import, about 2,800 modules, took 20 to 30 minutes here with `LEAN_NUM_THREADS=4`:

```bash
cd ~/WorkLocal/lean4mfg/store-build && LEAN_NUM_THREADS=4 lake build $(cd .lake/packages/TauCeti && find TauCeti/Analysis TauCeti/MeasureTheory TauCeti/Probability -name '*.lean' | sed 's/\.lean$//; s|/|.|g')
```

Then build Mathlib itself. Its compiled files are already there, so this takes seconds, but Lake writes a few hash files that the steps above leave out, and a frozen store without them stops the first `lake build` of every checkout with "permission denied" (found by the clean build of 26 December 2026, `docs/release/CLEAN_BUILD_RUN_1.md`):

```bash
cd ~/WorkLocal/lean4mfg/store-build && lake build Mathlib
```

```bash
mkdir -p ~/WorkLocal/lean4mfg/mathlib-store && mv ~/WorkLocal/lean4mfg/store-build/.lake/packages ~/WorkLocal/lean4mfg/mathlib-store/v4.35.0-074063781836
```

```bash
chmod -R a-w ~/WorkLocal/lean4mfg/mathlib-store/v4.35.0-074063781836
```

The name above must match what `doctor` reports. The store on the original machine was made by copying the packages of the dependency probe, `docs/DEPENDENCY_PROBE.md`, whose manifest has the same revisions. It's 13 GB there, and 14 GB when made by this recipe. If the interface needs a TauCeti module outside those folders, a new store is made with it built.

## The shared build cache

Lake can keep every compiled file in one folder and reuse it in any checkout whose source and imports are the same, so what a worktree compiled isn't compiled again by the landing's trial merge or by `main`. Switch it on once for each store:

```bash
python3 tools/mfg.py cache-populate
```

It works in a writable copy of the store, which on APFS takes no space, and never writes the store. Afterwards every `lake` command of the tools, and every `with-slot` command, uses the cache at `~/WorkLocal/lean4mfg/lake-cache/<store name>/`. Compiled files appear in `.lake/build` as read-only hard links, so don't edit them. `tidy` deletes the library's cached files that no build folder has used for two weeks, and the caches of stores that are gone. Set `MFG_ARTIFACT_CACHE=0` to build without it. A bare `lake`, outside `with-slot`, doesn't use it.

**Never change a store.** An upgrade creates a new store, so any worktree still using the old one keeps working. To delete a store that nothing uses, first restore write permission with `chmod -R u+w`.

## Checking one paper

To check a single paper and not the whole project, once `doctor` passes:

```bash
python3 tools/mfg.py verify-paper GomesUcer2026
```

It builds the checkers and that paper's package against the library, compares each proved theorem with its challenge (`check_challenge`), and lists the axioms the proofs use (`check_axioms`). The first build of a checkout compiles the library modules the paper imports, which takes about an hour; later runs take minutes. It changes no record, so what it prints is what your machine found. Each package's `README.md` has a table of its theorems, written from the ledger, and `formalization.yaml` has the same facts for a program.
