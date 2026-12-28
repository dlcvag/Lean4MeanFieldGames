# Building from a clean checkout

**A clean build was run on 26 December 2026, and passed after one added step:
[CLEAN_BUILD_RUN_1.md](CLEAN_BUILD_RUN_1.md) is its record. The instructions were corrected, and a
second run on 27 December passed as written: [CLEAN_BUILD_RUN_2.md](CLEAN_BUILD_RUN_2.md).** What follows is the earlier source
inspection, which ran nothing, and it wasn't revised after the run.

Source inspection dated 20 November 2026, at commit
`c83f798c09a951ff8bc6988d22e2ff8696f9875f`.

The source pins are portable, but the setup tools require a machine-local,
prebuilt dependency store. `link-store` only attaches that store; it does not
create it. A stranger needs a cold-store bootstrap before following
`docs/SETUP.md`'s existing-store instructions. Ordinary checkout-local Lake
packages can be used during bootstrap, but do not satisfy the current `doctor`.

This guide records findings and a proposed execution procedure. No Lean/Lake
command, project build/export command, test suite, dependency download, or store
modification was performed for this investigation. The commands below are for a
later, separately scheduled build. They are not evidence that this revision
builds successfully.

## Evidence and missing inputs

Build evidence was restricted to the root `lakefile.toml`, `lake-manifest.json`,
`lean-toolchain`, `tools/`, `tests/`, `docs/SETUP.md`, and each paper's
`lakefile.toml`. The task and project instructions were read separately. Git
metadata and filesystem metadata were used to identify tracked files, ignore
rules, missing inputs, and the package symlink; dependency-store contents were
not inspected.

Both requested CI inputs are absent from this checkout and from its tracked-file
listing:

- `docs/drafts/2026-11-18-ci.yml`
- `docs/drafts/2026-11-18-ci-notes.md`

There is also no tracked file under `.github/workflows/` in this snapshot.
Consequently, no existing CI draft's runner, cache key, permissions, or commands
could be checked. The CI procedure below is a proposal, not a description of an
installed workflow. Restore the two drafts for comparison before adopting a
workflow; their absence has no source line to cite.

The inspected clone's `.lake/packages` is an absolute symlink to
`~/WorkLocal/lean4mfg/mathlib-store/v4.35.0-074063781836`.
Its target exists. Git does not supply this symlink or its target to a fresh clone.
No claim is made here about the target's contents or permissions.

### Pins and package layout

| Input | Value and source |
|---|---|
| Lean | `leanprover/lean4:v4.35.0`, `lean-toolchain:1` |
| Mathlib | `074063781836922cb02701cd12943c9f51731afa`, `lakefile.toml:18`, `lake-manifest.json:22` |
| TauCeti | Requested tag `v4.35.0`, `lakefile.toml:23`; resolved commit `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, `lake-manifest.json:10` |
| Transitive packages | `plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`; exact resolved revisions at `lake-manifest.json:34`, `:46`, `:58`, `:70`, `:82`, `:94`, `:106`, `:118` |
| Root package directory | Relative `.lake/packages`, `lake-manifest.json:3`; there is no maintainer-specific absolute path in this manifest |
| Current store name | `v4.35.0-074063781836`, derived by `tools/mfg.py:115–118` |

Preserve the committed manifest, including resolved revisions whose `inputRev`
is a branch or tag. Do not run `lake update`, edit the toolchain, or move the pins
as a setup workaround.

Every paper below sets `packagesDir = "../../.lake/packages"` on line 5,
requires `Lean4MFG` by `path = "../.."` on lines 15–17, and declares its proof
and challenge libraries on lines 20–28:

| Configuration | Proof target | Challenge target |
|---|---|---|
| `examples/FerreiraGomesUcer2025/lakefile.toml` | `FerreiraGomesUcer2025` | `FerreiraGomesUcer2025Challenges` |
| `examples/GomesPimentelSanchezMorgado2015/lakefile.toml` | `GomesPimentelSanchezMorgado2015` | `GomesPimentelSanchezMorgado2015Challenges` |
| `examples/GomesPimentelSanchezMorgado2016/lakefile.toml` | `GomesPimentelSanchezMorgado2016` | `GomesPimentelSanchezMorgado2016Challenges` |
| `examples/GomesUcer2026/lakefile.toml` | `GomesUcer2026` | `GomesUcer2026Challenges` |

These are relocatable within a complete checkout, not standalone folders that
can be copied away from the library. All five paper manifests and toolchain files
are tracked. `tools/mfg.py:199–237` checks their layout and derived pins;
`tools/project.py:180–192` specifies their manifests. Proposed fix: explain this
repository-relative dependency in release instructions and distribute the full
checkout. Use `sync-packages` only to repair a diagnosed mismatch in a separate
change: it writes tracked files (`tools/mfg.py:243–253`), so CI should not silently
run it to make a failing input pass.

## Dependencies on machine state

Each proposed fix below is documentation or future implementation work; no tool,
test, or configuration was changed by this task.

### Store, tools, and operating system

| Dependency and evidence | What a fresh clone encounters | Proposed fix / present requirement |
|---|---|---|
| Fixed store root: `tools/mfg.py:31`; naming: `:115–118`; setup: `docs/SETUP.md:9`, `:34–60` | No `~/WorkLocal/lean4mfg/mathlib-store/<key>` exists. `link-store` returns failure. | Add configurable store location and a cold-bootstrap command. Until then, create a new store at the required location using the procedure below. |
| Symlink-only setup: `tools/mfg.py:523–540`, `:558–563` | `link-store` refuses an existing ordinary `.lake/packages` directory or another link. `doctor` rejects ordinary Lake packages even if they compile. | Add explicit support for private checkout packages. With current tools, populate privately, move once into a new store, and then link. Preserve an existing directory rather than deleting it blindly. |
| Incomplete store identity: `tools/mfg.py:115–118`, versus pins at `tools/project.py:333–338` | The key omits TauCeti, transitive revisions, platform, architecture, and built-module/artifact coverage. Two different stores can have the same name. | Key future stores by complete manifest/toolchain, platform, and prewarm inputs. For now, verify every dependency revision and use an isolated per-host store; reject a conflicting existing key. |
| Limited store validation: `tools/mfg.py:132–140`, `:558–563` | `doctor` only checks link destination and effective writability of files under `*/.lake/build`. This does not prove a nonempty, complete, correctly pinned store, nor read-only sources. | Check package presence, revisions, required artifacts, and integrity explicitly. Run as an unprivileged user; mode bits alone do not make a store unwritable to root. |
| Prebuilt TauCeti requirement: `docs/SETUP.md:46–60`; actual build scope: `tools/mfg.py:855–882` | Mathlib's cache does not supply the TauCeti build described by setup. Freezing early causes first-use builds to attempt writes into the store. | Warm all root targets, checkers, and every paper's libraries while the new private dependencies are writable. The setup's three-folder TauCeti prebuild is a broader historical recipe, not proof of the current complete artifact closure. Validate the frozen store afterwards. |
| Python runtime: `tools/mfg.py:17`, `:506`; `tools/project.py:11`; `tools/book.py:7`; `tools/coherence.py:13` | Older Python cannot import `tomllib` or provide `hashlib.file_digest`. | Require Python 3.11 or newer. The inspected Python tooling uses the standard library and sibling modules; no pip dependencies were found. |
| Executable search: `tools/mfg.py:104–112`; `tools/book.py:403–409`; `tests/test_lean_checkers.py:17` | The wrappers prepend `~/.elan/bin`, `/Library/TeX/texbin`, and sometimes `/opt/homebrew/bin`. They do not install anything. An alternative Elan location works only if reachable through inherited `PATH`. | Prefer configured executables/normal `PATH` in future tools. Explicitly expose the selected Elan and TeX binaries for both Python wrappers and plain shell commands now. Missing Mac directories on Linux are not by themselves fatal. |
| Full doctor executable list: `tools/mfg.py:552–557` | Missing `git`, `lake`, `lean`, or `latexmk` fails doctor. Missing `gh` only prints a note. | Split Lean and book diagnostics in future. For current full validation, install the TeX toolchain as well as Lean. GitHub CLI is optional. |
| Dropbox detection and attributes: `tools/mfg.py:121–129`, `:530–531`, `:547–551`; `docs/SETUP.md:7–18` | Any path containing `Dropbox` invokes `xattr`, even on Linux. A Git clone does not inherit Dropbox exclusion attributes. Dropbox synchronization is not a substitute for `.git`. | Use a checkout outside Dropbox for clean builds/CI. Make future detection platform-aware. For an intentional macOS Dropbox checkout, explicitly exclude `.git` and `.lake` and verify them with doctor. |
| Symlinks and generated executables: `tools/mfg.py:609–654` | The combined compiled view links root and paper outputs, and checkers execute native binaries. Restricted/no-exec filesystems or unavailable symlinks break this. | Require writable build/temp directories with execution and symlinks. Recreate the view per checkout; do not transport its absolute links between hosts. |
| Memory/concurrency: `tools/mfg.py:658–674`; `docs/SETUP.md:46`, `:60` | Four checker processes may map Mathlib concurrently. The setup's approximately 13 GB store and 20-minute prebuild are observations from one machine, not runner sizing guarantees. | Start with `LEAN4MFG_JOBS=1` and a modest `LEAN_NUM_THREADS`. Measure disk, RAM, and cold-build time before setting CI limits; the two variables control different work. |

The committed dependency URLs also require network access for a cold fetch, and
Elan/cache acquisition requires its upstream distribution services. Offline use
requires a separately provisioned, matching toolchain and dependency artifacts.
Repository access credentials may be needed for the clone URL; none are embedded
in this guide. Availability of the remote repository, release binaries, cache,
and system package installers was not tested.

### Ignored files and generated state

Ignore status below was checked with `git check-ignore -v` on representative
paths; the ignore-file contents were not separately read.

| Local files and evidence | Fresh-clone behavior | Proposed fix / regeneration |
|---|---|---|
| Root `.lake/` and paper `examples/*/.lake/`, ignored by `.gitignore:2–3`; consumers `tools/mfg.py:578–654`, `:868–882` | No package link, compiled modules, or checker executables arrive with Git. | Fetch/build dependencies and project artifacts from pinned sources. Treat caches as optional acceleration. |
| `.lake/build/lean4mfg/{production,challenges,checks}.json`, `inputs.sha`, name lists, and `view/`: `tools/mfg.py:677–685`, `:767–799`, `:886–908` | Missing/stale marker causes tools to rebuild/export. A matching marker restored without the JSON files can instead fail when those files are read. | Regenerate through `export`/`check`; do not restore partial export state or its marker. The symlink view is recreated by normal checker execution. |
| `book/<Library>/**/*.tex`, `book/_build/`, `vault/_generated/`, ignored by `.gitignore:9–14`; producers `tools/mfg.py:958–1008`, `:1051–1072`, `tools/book.py:399–414` | Book fragments, PDFs, manifests, and the review queue are absent. They are outputs, not missing private source inputs. | Generate them in a disposable checkout. Preserve the tracked `book/_template/preamble.tex`, structure, bibliography, and `.gitkeep` directory placeholders. |
| Existing book fragments/manifest: `tools/coherence.py:418–432` | Stale local `.tex` or `book/_build/manifest.json` can introduce failures that an empty build directory does not. | Do not cache generated book state as a correctness input. Regenerate for the exact source commit. |
| Tracked generated note sections and `docs/ledger.csv`: `tools/mfg.py:942–955`, `:1016–1023`, `:1061–1072` | `check` refreshes them and can repair stale committed output before returning. A successful exit alone does not establish that the checkout was already consistent. | In CI, require a clean Git diff after checking; report changes instead of committing them. |
| Private `literature/`, ignored by `.gitignore:6`; `tools/mfg.py:469–507`; `tests/test_doctor.py:292–300` | Missing paper source files are allowed. If present, a wrong SHA-256 fails validation. A recorded `inventory_file`, however, must exist. | Keep private PDFs out of build prerequisites. Distribute required inventories as tracked data; keep source-level review availability distinct from compilability. Do not copy a maintainer's literature directory into CI. |

The full test suite does **not** need preexisting project exports, private PDFs,
a real budget, or the maintainer's book PDFs: its relevant fixtures fabricate
these inputs. Root/paper manifests, toolchains, audit fixtures, and the directory
placeholders are tracked. This distinction prevents an unnecessary dependency
on copying the original machine's ignored files.

Even reporting commands can need this generated state: `status`, `queue`,
`coherence`, `fingerprint`, `generate`, and `refresh --no-pdf` can reach
`compute → load_state → ensure_current` and build/export on a cold clone
(`tools/mfg.py:886–908`, `:935–945`, `:1016–1047`, `:3038–3052`). They are not
safe probes during a build-free investigation. `watch` instead reads existing
state without refreshing it (`:2608–2617`, `:2774–2776`) and reports less when
that state is absent or stale.

### Tests and optional local workflows

| Dependency and evidence | Fresh-clone behavior | Proposed fix / present requirement |
|---|---|---|
| Actual Lean integration tests: `tests/test_lean_checkers.py:20–45`, `:58–61`, `:430–464` | Full unittest discovery builds four checker executables, obtains `LEAN_PATH` through Lake, compiles temporary Lean, executes checkers, and builds temporary packages. It is not a Python-only test run. | Bootstrap the pinned toolchain/dependencies first. Split or explicitly label this integration suite in future CI. |
| Git fixtures: `tests/test_landing.py:43–44`, `:52–78`, `:95–98`, `:1581–1599` | Tests initialize, commit, branch, and clone temporary repositories, including `git init -b main`. Temp `.git` must be writable. | Install a sufficiently recent Git and permit temporary repositories. Fixtures set their own temporary HOME and test identity; no personal commit identity is needed. Isolate inherited Git configuration/environment in CI. |
| POSIX fixtures: `tests/test_landing.py:172–181`, `:704–707`, `:994–1000` | Fake executables use `/bin/sh`, `/usr/bin:/bin`, executable permissions, and `true`. Native Windows/no-exec temp directories are unsuitable as-is. | Use Linux/macOS for current tests, or replace these fixtures with portable Python processes. No real Codex is needed for them. |
| Symlink fixtures: `tests/test_doctor.py:164–182` | Tests create real compiled-view symlinks from temporary inputs. | Permit symlinks; this test does not require the real shared store. |
| Loopback networking: `tests/test_review_app.py:26–32`, `:47–80` | Tests bind a local HTTP server and connect to `127.0.0.1`, with a five-second startup wait. A restrictive sandbox can fail. | Permit local bind/connect; improve startup failure reporting in future. No interactive browser or external service is required for these tests. |
| Real repository policy data: `tests/test_landing.py:1548–1575`, `tests/test_coherence.py:712–722` | Tests read actual delegated packets/tasks/challenges, including the tracked `TORUS-TRIAL` packet. A stripped release archive may fail or omit glob-based checks. | Test a complete checkout. Move historical-packet assertions to fixtures and separate repository policy checks from unit tests in future. |
| Audit fixture files: `tests/test_landing.py:1230–1244` | Tests expect tracked `tests/fixtures/audit/*/{source.md,note.md,statement.lean.txt,expected.toml}`. | Include these text fixtures. They are not private literature and are not Lean build sources. |
| Mocked tests: `tests/test_landing.py:73–78`, `:863–877`; `tests/test_coherence.py:60–98`; `tests/test_book.py:214–233` | Landing/check/export/book behavior is mocked or supplied as fixture data. Book unit tests generate text without invoking TeX. | Do not provision real automation credentials, budgets, exports, or PDF outputs just for these tests. |
| Optional automation state: `tools/mfg.py:1513–1518`, `:1658–1676`, `:2063–2101`, `:2159–2179` | Delegation, trial clones, logs, and `budget.toml` use `~/WorkLocal/lean4mfg`; dispatch also needs installed/authenticated Codex. | Make automation paths configurable in future. They are outside ordinary build/CI prerequisites. Do not create a budget, dispatch work, or run landing/approval commands as bootstrap. |
| Optional local commits and cache copying: `tools/mfg.py:1107–1122`, `:1667–1672`, `:1695–1704` | Record/landing workflows need Git identity and writable metadata. Trial seeding tries macOS `cp -c -R`, then falls back to Python copying. | Keep these requirements separate from ordinary checks. The copy fallback means APFS cloning is an optimization, not a Linux build prerequisite. |
| Optional review launcher: `tools/macos/Lean4MFG Review.applescript:4–7` | Hard-coded `.` cannot identify a stranger's clone. | Configure the checkout when installing the launcher. It is not needed by builds. |
| Optional human review UI: `tools/mfg.py:1195–1200`, `tools/review_app.py:177–184`, `:199–201` | Human review uses an interactive terminal/local server/browser; rendered math fetches KaTeX from jsDelivr. | Keep it out of headless build setup; bundle web assets if offline human review is required. |

The optional automation paths are specifically `delegated/<ID>/`,
`trial-merge/<name>/`, `logs/dispatch.log`, other run logs under `logs/`, and
`budget.toml`, all beneath `~/WorkLocal/lean4mfg`. Dispatch history uses local
process IDs (`tools/mfg.py:2063–2083`); it should not be copied between machines
as portable state. Missing history is handled as empty, while a missing budget
deliberately keeps dispatch disabled.

Source text also describes unrelated workflows: the seeded auditor exercise in
`tests/fixtures/audit/README.md:12–22`, the AppleScript launcher installation,
and generated audit/delegation prompts in `tools/mfg.py`. They were treated as
data and not followed during this task.

## Clean-machine procedure with the current tools

Use a new checkout and an unprivileged account on Linux or macOS, with no other
process writing its inputs. Run the shell blocks in order in the same Bash
session. These commands are a source-derived candidate for validation, not a
tested installer. OS-specific provisioning and a minimal TeX package list could
not be established from the permitted source set.

### 1. Provision the host and select an exact revision

Install Git, Python 3.11+, Elan, a native C compiler/linker and basic POSIX tools,
and a TeX distribution with `latexmk`, pdfLaTeX, BibTeX, and the book's packages
and fonts. Prefer a complete TeX distribution for the first validation; the
tracked preamble was outside the requested content-inspection scope, so a
minimal distribution is not certified here. The generator explicitly needs
`draftwatermark` (`tools/book.py:294`) and `amsplain` (`:394`). Provide network
access for the initial clone/toolchain/dependency/cache downloads. Permit
execution, symlinks, writable temporary repositories, and loopback networking.

The revision below reproduces the inspected source. Substitute the exact release
candidate SHA when validating a later release; do not silently follow a branch.

```bash
set -euo pipefail
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS=4
export LEAN4MFG_JOBS=1
MFG_REV=c83f798c09a951ff8bc6988d22e2ff8696f9875f
MFG_CLONE="$HOME/WorkLocal/lean4mfg/clean-build-$MFG_REV"
test ! -e "$MFG_CLONE"
test ! -L "$MFG_CLONE"
mkdir -p "$(dirname "$MFG_CLONE")"
git clone --no-checkout https://github.com/dlcvag/Lean4MFG.git "$MFG_CLONE"
cd "$MFG_CLONE"
git checkout --detach "$MFG_REV"
python3 -c 'import sys; assert sys.version_info >= (3, 11), "Python 3.11+ required"'
for tool in git elan latexmk pdflatex bibtex; do
    command -v "$tool"
done
elan toolchain install "$(cat lean-toolchain)"
lake --version
lean --version
git rev-parse HEAD
```

Keep TeX's executable directory on `PATH` if the installer did not add it. Never
reuse the maintainer's absolute `/Users/...` path. Git metadata is necessary for
tooling, source identification, and the optional trusted-layer comparison; a
source directory delivered by Dropbox is insufficient.

### 2. Select an existing verified store or create a new one

Compute the path exactly as the current tool does:

```bash
MFG_STORE_KEY="$(python3 - <<'PY'
import json
from pathlib import Path
manifest = json.loads(Path('lake-manifest.json').read_text())
mathlib = next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib')
lean = Path('lean-toolchain').read_text().strip().split(':')[-1]
print(f'{lean}-{mathlib[:12]}')
PY
)"
MFG_STORE="$HOME/WorkLocal/lean4mfg/mathlib-store/$MFG_STORE_KEY"
```

If that path already contains an independently verified store for this exact
manifest, platform, and build coverage, run `python3 tools/mfg.py link-store`
and continue at step 4. Its name alone is insufficient verification. If it is
incomplete or belongs to another dependency graph, stop and resolve that
conflict separately. Do not replace, thaw, or repair a store another checkout
may be using.

For a host with no store, populate this new checkout's private package directory:

```bash
test ! -e "$MFG_STORE"
test ! -L "$MFG_STORE"
test ! -e .lake/packages
test ! -L .lake/packages
lake exe cache get
python3 tools/mfg.py export
git diff --exit-code -- lakefile.toml lake-manifest.json lean-toolchain examples
```

`cache get` is the dependency-cache command documented in `docs/SETUP.md:43`.
It must succeed before proceeding; a cache miss/download failure is not permission
to change pins. No cold-cache behavior was executed here.

`export` runs the source refusal checks, builds the root defaults
(`AnalysisBase`, `PDEBase`, `MFG`), `Challenges`, all four checker/exporter
executables, and both libraries of every paper before exporting
(`tools/mfg.py:845–882`, `:2998–3002`). This warms the dependencies needed by
the current project, including native dependencies of the checker programs.
It is not a replacement for the complete verification gate. Do not freeze a
store based only on `lake build` or Mathlib's cache: those omit required targets.

### 3. Verify the fetched revisions, then freeze and link

Still in the new checkout, verify every manifest dependency against the fetched
Git repository, not just Mathlib and TauCeti:

```bash
python3 - <<'PY'
import json
import subprocess
from pathlib import Path
manifest = json.loads(Path('lake-manifest.json').read_text())
for package in manifest['packages']:
    assert package['type'] == 'git', package['name']
    folder = Path('.lake/packages') / package['name']
    actual = subprocess.check_output(
        ['git', '-C', str(folder), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == package['rev'], (package['name'], actual, package['rev'])
    subprocess.run(['git', '-C', str(folder), 'diff', '--exit-code', 'HEAD'], check=True)
    print(package['name'], actual)
PY
test ! -L .lake/packages
test -d .lake/packages
test ! -e "$MFG_STORE"
test ! -L "$MFG_STORE"
mkdir -p "$(dirname "$MFG_STORE")"
mv .lake/packages "$MFG_STORE"
chmod -R a-w "$MFG_STORE"
python3 tools/mfg.py link-store
```

The move/freezing procedure follows `docs/SETUP.md:53–57`, with additional
prewarming and refusal to overwrite. It changes only the newly created private
dependency set into a store. Git diff checks do not certify ignored build
artifacts; the post-freeze gate below is still essential.

Relocation may expose trace paths or additional artifact writes that source
inspection cannot predict. If later commands want to write into the frozen
store, fail the trial and record the missing artifact/target. Do not make an
in-use store writable. A replacement store/bootstrap improvement belongs in
separate authorized work.

### 4. Validate the consumer checkout

For change validation, set `MFG_BASE` to the fetched comparison commit. Use the
pull request base SHA in CI or the agreed previous release commit. Omit it only
for standalone build validation, where no trusted-layer diff is being claimed.

```bash
python3 tools/mfg.py doctor
if [ -n "${MFG_BASE:-}" ]; then
    git rev-parse --verify "$MFG_BASE^{commit}"
    python3 tools/mfg.py check --base "$MFG_BASE"
else
    python3 tools/mfg.py check
fi
python3 -m unittest discover -s tests
git diff --exit-code
git diff --cached --exit-code
test -z "$(git ls-files --others --exclude-standard)"
python3 tools/mfg.py book --all
python3 tools/mfg.py coherence
git diff --exit-code
git diff --cached --exit-code
test -z "$(git ls-files --others --exclude-standard)"
test -s book/_build/book_of_results.pdf
test -s book/_build/status_edition.pdf
test -s book/_build/manifest.json
```

Stop on failures and retain the diagnostics. A generated tracked diff is a
release-input problem to fix in a reviewed source change, not something CI
should commit automatically. `check` itself does not call `doctor`
(`tools/mfg.py:2846–2899`), so both commands are deliberate.

The explicit `book --all` is required: `check` calls `refresh`, which catches
PDF compilation errors and can still return success
(`tools/mfg.py:1067–1072`, `:2896–2899`). The standalone book command lets those
errors fail the process (`:1001–1008`). `check --no-pdf` is not implemented:
its CLI accepts only `--base` (`:2907–2908`). `refresh --no-pdf` exists, but
still writes generated data and can build/export.

Passing these commands establishes implementation/check results for the tested
inputs; it does not grant human approval or a new fidelity review. The emitted
book may properly exclude results whose required reviews are missing or stale.

## CI runner procedure

Start with the same host prerequisites and an unprivileged runner outside any
path containing `Dropbox`. A hosted runner can supply the checkout rather than
repeating the clone command above. Fetch complete history, or at minimum both
the selected revision and the comparison commit, and preserve the whole tracked
tree, including `delegated/`, `tasks/`, and `tests/fixtures/`.

1. Check out the exact event commit, record `git rev-parse HEAD`, and require a
   clean initial worktree. For a pull request, explicitly choose its head or
   tested merge commit and use that same commit in artifact labels.
2. Set `MFG_BASE` from the fetched pull request base SHA; for a release, use the
   agreed comparison release. Verify it exists before any long build. Never use
   `HEAD` as a dummy comparison merely to suppress the trusted-layer guard
   (`tools/mfg.py:2812–2824`).
3. Export the PATH/concurrency settings from step 1 and install the toolchain
   recorded in `lean-toolchain`. Provision TeX before doctor/full validation.
4. On a cold runner, execute steps 2 and 3 above, from an absent store/package
   directory. On a verified dependency-cache hit, restore at the required
   per-runner store path, verify its full manifest/platform identity and
   read-only state, and call `link-store`. A cache miss must follow the cold path.
5. Run step 4 verbatim, with `MFG_BASE` required. Do not hide failed commands with
   `continue-on-error`, run builds concurrently against one store being created,
   or silently repair paper pins or tracked generated data.
6. Publish successful PDFs and `book/_build/manifest.json` as artifacts named
   with the tested commit. Retain command logs, resolved dependency revisions,
   tool versions, and generated diffs when a run fails. Uploading artifacts does
   not require a repository commit or push; give the workflow read-only repository
   permissions. No budget, Codex login, human identity, review, audit, or landing
   command belongs in this job.

For an optional earlier test job that runs no Lean commands, provision Python,
Git, POSIX execution, symlinks, writable temp directories, loopback, and the full
tracked checkout, then select the six non-Lean test modules explicitly:

```bash
set -euo pipefail
for suite in test_book.py test_coherence.py test_doctor.py test_landing.py \
             test_lean_source.py test_review_app.py; do
    python3 -m unittest discover -s tests -p "$suite"
done
```

That optional job neither replaces the full suite nor proves a Lean build.
Its Git/process/server/repository-policy fixtures also mean it is not a purely
in-memory unit test job. Ordinary full discovery includes `test_lean_checkers.py`.

### Cache policy to implement

Use no cache for the first acceptance run. A later dependency cache key should
include OS, architecture, the complete `lean-toolchain` and root manifest
contents, prewarm recipe version, and the source/configuration inputs defining
the warmed import/target closure. At present that closure depends on both the
root and paper libraries and the checker sources. Changing only TauCeti must
invalidate the cache, even though the current store directory name stays the
same. Avoid broad fallback keys that can substitute a different graph.

Do not cache `.lake/build/lean4mfg`, its absolute `view/` links, generated book
state, or human review state as validation inputs. Do not cache just the
`.lake/packages` symlink without its target. Preserve dependency source Git
metadata and the built artifacts, and verify read-only permissions after
restoring. Root/paper build caching would need additional correctness and
relocation testing; rebuilding them is the conservative first CI configuration.

## Deferred acceptance checks

The following require the later build slot or inputs unavailable to this task:

- An empty-host run with an empty Elan/cache/store, followed by the frozen-store
  consumer build and full tests; record any attempted writes into dependencies.
- Linux and macOS validation of dependency-cache relocation and native artifact
  compatibility. No Windows compatibility is claimed for the existing fixtures.
- Actual Lean/cache/repository download availability, disk usage, peak RAM,
  duration, and the smallest complete TeX installation.
- Verification that this revision's entire project, challenge checks, kernel
  replay, coherence, generated diffs, and PDFs pass. Source inspection cannot
  establish that result or whether all current challenge/review states permit it.
- Comparison with the two missing CI drafts once they are supplied.

The main follow-up implementation priorities are configurable, fully identified
stores with cold bootstrap/integrity checks; explicit setup profiles and test
groups; and a strict PDF failure path in the release gate. This guide supplies
current-command workarounds while leaving those changes for separate tasks.

## Using Lean4MFG from another package

**To be run and timed in the same fresh environment as the clean build above. The example's Lean
was checked locally on 15 December 2026 (below); the run from Git has not been done.**

The folder `docs/release/downstream-example/` is a minimal Lake package that lives outside the
repository, requires the release by Git, and applies one approved theorem,
`PDEBase.Parabolic.heatKernel_pos` (positivity of the heat kernel; ledger status: proof checked,
review approved). It has three files: `lakefile.toml`, `lean-toolchain` (a copy of the
project's) and `DownstreamExample.lean`.

At tag time, replace `<REPO-URL>` and `rev = "v0.1"` in its `lakefile.toml` by the public URL and
the release tag, and check that `lean-toolchain` still equals the project's.

Steps, from an empty directory with Elan installed:

```bash
cp -r <checkout>/docs/release/downstream-example ./downstream-example
cd downstream-example
lake update          # fetches Lean4MFG, Mathlib and TauCeti at the pinned revisions
lake exe cache get   # downloads Mathlib's compiled files
lake build           # builds PDEBase.Parabolic.HeatCauchy and its imports, then the example
```

The build succeeds if `DownstreamExample.lean` compiles. To record on 13 December: wall-clock time
of each command, download size, peak memory, and whether `lake exe cache get` also covers
TauCeti (if not, `lake build` compiles it). Note any error and whether the example needs a change.

**Local test, 15 December 2026.** The example was built on the owner's machine as a package
outside the repository: a copy of the folder, with the requirement changed to
`path = "<checkout>"` in place of the Git URL (no `rev`), and its `.lake/packages` linked to the
shared Mathlib store, so nothing was downloaded. `lake build`, through
`mfg.py with-slot --light`, finished in 23 seconds: `DownstreamExample.lean` compiled unchanged,
both examples checked, and Lean4MFG's modules were replayed from the checkout's compiled files.
Nothing in the checkout or the store changed. This checks the example's Lean and that a
dependent package resolves `Lean4MFG` and its pins; it does not check the Git requirement, the
download, or `lake exe cache get`, which the clean build above still has to record.
