# GR-SIGNED-RIESZ report

Date: 4 November 2026. Branch verified first: `work/GR-SIGNED-RIESZ`.

## Deliverables

The four G7 targets are implemented in
`lean/AnalysisBase/FunctionalAnalysis/SignedRiesz.lean`, with independent challenges,
the four-target JSON configuration, and one vault note per target:

- `AnalysisBase.FunctionalAnalysis.signed_riesz_representation`
- `AnalysisBase.FunctionalAnalysis.signed_riesz_norm`
- `AnalysisBase.FunctionalAnalysis.coordinate_riesz_representation`
- `AnalysisBase.FunctionalAnalysis.coordinate_signed_integral_exists`

The production file has 389 lines and no `sorry`. All auxiliary declarations are private.
Each public signature matches the compiled G7 plan verbatim modulo whitespace. No hypothesis
was added or removed, no conclusion was weakened, and no definition was changed. These are
new challenge files; no existing challenge, `Spec`, or `Interface` file was changed.

## Proofs and reuse

The pinned Mathlib supplies positive RMK, but the search found no full signed representation
theorem. The scalar proof splits a continuous functional into two positive linear functionals
using `exists_extension_of_le_sublinear`, applies `RealRMK.integral_rieszMeasure` to each,
and subtracts the two finite measures.

The norm upper bound uses Mathlib's vector-measure integral estimate. For the lower bound,
Hahn decomposition supplies a measurable sign function whose signed integral is the total
variation mass. `Integrable.exists_boundedContinuous_integral_sub_le` approximates it in L¹;
clipping the approximants to `[-1,1]` preserves the approximation bound. Scalar uniqueness
then follows by applying the norm theorem to the zero functional represented by the
difference of two candidate measures.

Coordinate representation applies scalar representation to continuous coordinate insertions
and sums them. The converse constructs a bounded scalar integral functional for each measure
and composes it with `EuclideanSpace.proj`, using `ContinuousLinearMap.compLeftContinuous`.
The proof covers `n = 0` and empty compact spaces without additional assumptions.

Only Mathlib is imported. Existing `AnalysisBase` signed-measure work was searched; its Lp
duality construction does not give this continuous dual representation. No pending packet
was imported or copied, and no external proof code was ported.

## Fidelity and provenance

The exact source is G7 of
`~/WorkLocal/lean4mfg/delegated/GR-VARIATIONAL-PLAN/docs/GR_VARIATIONAL_PLAN.md`.
Its source B6 cites Brezis, Theorem 4.31, printed p. 116, and the discussion on pp. 115–116,
using the existing key `brezisFunctionalAnalysisSobolev2010`. The compact metric formulation
and finite-coordinate assembly are the extensions stated in that plan. The application is
Gomes–Ricciardi, `final_version.tex`, lines 1196–1211. No bibliography key was invented.

Following point 1 for the owner, the contracts use compact metric Borel spaces. A cylinder
application uses `[0,T] × closure Ω`, retaining boundary-supported signed measures. No duality
claim for an unspecified topology on an open cylinder is introduced. No coordinate-sum formula
for the Euclidean vector total variation norm is asserted.

Continuous scalar tests on compact spaces are integrable against the finite total variation
measure; the proofs establish this where needed. There is no reliance on the default-zero
value of a nonintegrable vector-measure integral. No false or vacuous target was found.

The notes have `review: "agent"`. No approval or fidelity audit was recorded. Their `task`
fields are empty because the packet task has no single-note backlink. The notes' generated
sections correctly report "Proved (wording under review)". The packet itself is unchanged.
No source encountered instructed action outside the authorized task.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- Source, import, structure, dependency, and registry scans: passed.
- Exact plan/challenge/production signature comparison: all four passed.
- Vault statement syntax checks and `git diff --check`: passed.
- Challenge and checker build: passed, with the four expected challenge `sorry` warnings.
- `lake build AnalysisBase.FunctionalAnalysis.SignedRiesz
  Challenges.AnalysisBase.FunctionalAnalysis.SignedRiesz check_challenge check_axioms`: passed.
- `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/SignedRiesz.json`:
  all four targets passed.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.SignedRiesz`: passed, 26 declarations.
- `python3 tools/mfg.py check` with `LEAN_NUM_THREADS=1 LEAN4MFG_JOBS=1`: ran to completion,
  exit 1 solely on the four task-link coherence errors below. All challenge comparisons passed;
  kernel replay passed for 1,238 declarations in 49 modules, and the project-wide axiom check
  passed for all 1,238 declarations. Both book PDFs were generated in the verification copy.
- `python3 -m unittest discover -s tests`: 361 tests ran; 359 passed and two failed.
  Both failures were reproduced by running just those tests in a fresh `git archive HEAD`
  extraction of the unchanged baseline `c9cb0a5117d0dd4d8dfab16a12454cf4d3d08407`:
  - `test_packets_only_allow_paths_outside_the_trusted_layers`: an existing packet allows
    `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`.
  - `test_every_note_of_a_delegated_challenge_is_covered`: the existing `SPEC-SOBOLEV-BV`
    packet omits `PERIODIC-YOUNG-L1` from its task list.
  Neither failure was introduced by this task. Logs: `/tmp/gr-signed-riesz-tests.log` and
  `/tmp/gr-signed-riesz-baseline-tests.log`.

`mfg.py check` regenerates notes, book fragments, the ledger, and review queues. It runs
in a temporary verification copy so that only the eight authorized files change in this clone.
That copy uses the same toolchain and read-only Mathlib store; existing build artifacts were
copied from the main checkout to reduce recompilation. All 88 pre-existing Lean sources matched that checkout byte for byte; Lake still validates its
build traces. The full-check log is `/tmp/gr-signed-riesz-full-check.log`.

## Remaining integration issue

The full check reported exactly:

```text
FAIL: Coordinate-Riesz-Representation: a stated target has no task
FAIL: Coordinate-Signed-Integral-Exists: a stated target has no task
FAIL: Signed-Riesz-Norm: a stated target has no task
FAIL: Signed-Riesz-Representation: a stated target has no task
coherence: 134 notes, 4 problems
```

The existing `tasks/GR-SIGNED-RIESZ.toml` has `note = ""` and `challenge = ""`.
Linking all four notes to it instead would fail the task-backlink checks: each task must point
back to the particular note. `tools/coherence.py` currently requires a task unconditionally
in its local-challenge branch, even after setting the evidence to "proof checked". This conflicts
with `plan.md` section 3 (a task is never required for an already proved result) and is stricter
than the proved-result row in section 4, which says an open task is not needed.

No permitted-file edit can supply the missing per-note task records or fix that checker rule.
The integration follow-up is either to align the checker with the plan or to provide four
per-note task records and matching note backlinks. Both touch files outside this packet's
explicit allowance, so neither was attempted. The Lean proofs, contracts, and required target
checks are complete; the full project gate remains blocked by this metadata issue.

## Git

Git-visible changes are confined to the eight authorized files.
`git add -- <the eight allowed files>` failed with exit 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The work is therefore uncommitted on `work/GR-SIGNED-RIESZ`, as permitted by the task.
Suggested commit message: `feat(functional-analysis): prove signed Riesz representation`,
with trailer `Agent: codex`. No push or landing was performed.
