# P-ENDPOINT-REGULARITY-DENSITY report

Date: 5 December 2026. Agent: codex (OpenAI).
Branch verified before reading task files: `work/P-ENDPOINT-REGULARITY-DENSITY`.

## Changes

Only the six authorized paths are changed.

- `lean/AnalysisBase/Lp/RegularityInequalities.lean` restates
  `exists_integral_abs_log_rpow_le` for `1 ≤ p` as an `ℝ≥0∞` lower-integral inequality,
  removing the sublevel log-integrability premise and the old integrability conjunct.
  The witness remains `C = p ^ p`. The proof splits along the null-measurable set
  `{m ≤ 1}`, identifies the logarithms there a.e., bounds the complementary integral
  by `C` using unit mass, and uses `1 ≤ C`. Divergent sublevel moments are permitted.
- Both weighted targets now accept `1 ≤ p`, `1 ≤ r`, keeping every other hypothesis,
  both integrability conclusions, and `q = p * r / (r + p - 1)` unchanged.
  The private helper `integral_mul_rpow_endpoint_p_one` handles the identity and
  nonnegative-addend estimates at `p = 1`, including the corner `p = r = 1`.
  The private helper `integral_mul_rpow_endpoint_r_one` handles `r = 1`, `p > 1`:
  weighted Hölder gives the multiplicative bound, and `θ ≤ θ^p + 1` gives domination,
  integrability and the additive bound. The measurability required for domination
  comes from the same Hölder helper. Both public targets split into these endpoint
  cases and the original interior argument.
- `Challenges/AnalysisBase/Lp/RegularityInequalities.lean` has precisely these three
  signature changes and explanatory docstrings. The other seven target declarations
  are unchanged (the packet's reference to eight other theorems is a counting typo;
  the configuration lists ten targets in total).
- Both allowed notes now describe the extended ranges, explain the source coverage
  and our endpoint contributions, retain the original objections, and request fresh
  audits. Codex is added to authorship. The logarithmic note explains the finite
  real-integral consequence without assuming it in the new target. The weighted
  note cites §4.5, Lemma 4.24 and (4.38)–(4.42), and distinguishes the multiplicative
  strengthening from the printed additive bound. Both generated blocks are byte-for-byte
  unchanged and still need regeneration by the record tools.
- `docs/SPEC_CHANGES.md` has one dated entry for the challenge file, citing W11,
  both objecting comparisons, and the owner's rulings R12 and R15. It explicitly
  explains the log-bound restatement, recovery of the old finite conclusion under
  the old hypotheses, and stronger coverage. It records no approval.

## Proof provenance

No external proof was ported, and no dependency or import was added.

- `log_rpow_le_rpow_mul` is reused unchanged from this file.
- `integral_mul_rpow_holder_of_one_lt` is the former proof of
  `integral_mul_rpow_le_rpow_mul_rpow`, moved into a private helper and generalized
  from `r > 1` to `r ≥ 1`; its proof body is unchanged. The strict Hölder weight bound
  uses `p > 1`, so `r = 1` needs no replacement argument.
- `integral_mul_rpow_weighted_holder` and `memLp_rpow_of_integrable_nonneg` are reused
  unchanged from this file. The existing interior additive Young argument is retained.
- Mathlib was searched before the new proof was written. The new argument applies
  `lintegral_add_compl₀`, `lintegral_congr_ae`, `lintegral_mono_ae`,
  `lintegral_const_mul'`, `setLIntegral_le_lintegral`,
  `ofReal_integral_eq_lintegral_ofReal`, `Real.rpow_le_rpow_of_exponent_le`,
  `Integrable.mono'`, and `integral_mono_ae` directly; no Mathlib implementation is copied.

## Source coverage and remaining work

The source premises and locations used here are those supplied in the task and the
requested objection comparisons. No new source misprint or extra premise was found.
GPV Lemma 9.2, printed p. 84, assumes no logarithmic integrability; removing that
premise restores coverage. Its `p = 1` endpoint and the weighted `p = 1`/`r = 1`
endpoints are our extensions. The weighted source's printed page number was not
independently rechecked; the note uses its lemma and equation locators instead.
No copyrighted statement or proof text was copied into the repository.

All requested mathematical changes compile. Challenge and axiom validation is recorded below.
The finite real-valued logarithmic consequence is explained in prose, not added as
an extra public target. Fresh audits and regeneration of note status blocks remain
outside this packet. No audit, approval, objection or refutation record was written;
no landing or push was attempted. No repository content encountered requested action
outside this task.

## Validation

- `python3 tools/mfg.py seed-build`: succeeded, copying compiled Lean from the main
  checkout; reported that the sandbox could not access the shared build lock.
- The first targeted build compiled the challenge and found local proof elaboration
  errors in the library (order-lemma names/orientation, `ofReal` conversion and
  endpoint simplification). These were corrected.
- Final targeted build (exit 0):
  `python3 tools/mfg.py with-slot --purpose P-ENDPOINT-REGULARITY-DENSITY -- lake build
  AnalysisBase.Lp.RegularityInequalities Challenges.AnalysisBase.Lp.RegularityInequalities
  check_challenge check_axioms` reported `Build completed successfully (9057 jobs).`
  The challenge built in 17 seconds and the library in 18 seconds. Warnings were the
  existing Mathlib module-system advisory and the expected `sorry` target proofs in
  the challenge; production code has no `sorry`.
- Challenge comparison (exit 0):
  `python3 tools/mfg.py with-slot --light --purpose P-ENDPOINT-REGULARITY-DENSITY --
  lake exe check_challenge Challenges/AnalysisBase/Lp/RegularityInequalities.json`
  reported `PASS` for all ten configured targets, including
  `AnalysisBase.Lp.exists_integral_abs_log_rpow_le`,
  `AnalysisBase.Lp.integral_mul_rpow_le_rpow_mul_rpow` and
  `AnalysisBase.Lp.integral_mul_rpow_le_add_integral`.
- Axiom check (exit 0):
  `python3 tools/mfg.py with-slot --light --purpose P-ENDPOINT-REGULARITY-DENSITY --
  lake exe check_axioms AnalysisBase.Lp.RegularityInequalities`
  reported `check_axioms: OK (19 declarations)`.
- Status: implemented and challenge checked; no new review is claimed.
- `python3 tools/mfg.py preflight`: exit 0, `Pre-flight: no problems found.`
- `git diff --check`: exit 0, no output.
- Static scope check found no calls to the three targets outside the two allowed Lean
  files. The library has 804 lines; both Lean files have no lines over 100 columns.
  Both generated note blocks were compared with `HEAD` and are unchanged.

Builds are invoked sequentially through `mfg.py with-slot --purpose
"P-ENDPOINT-REGULARITY-DENSITY"`. The wrapper reports `Can't reach the build slot at
~/WorkLocal/lean4mfg/build.lock (Operation not permitted), so going ahead
without it.` Its memory gate still runs; the second build waited for 14 GB available
memory. After ten minutes it reported `Only 12.1 GB of memory is available after
waiting, so going ahead: expect swapping.` Thus shared-slot locking could not be
certified in this sandbox. The already-built check executables are run sequentially
with `--light`; the light-lock path is likewise inaccessible to the sandbox.

## Commit

`git add` of exactly the six allowed files failed with exit 128:
`fatal: Unable to create '<clone>/.git/index.lock': Operation not permitted`.
The work is left uncommitted as authorized; no push was made. The owner can use
`commit-worker P-ENDPOINT-REGULARITY-DENSITY` outside this sandbox. Suggested commit:
`feat(lp): extend density regularity bounds to exponent one`, with trailer
`Agent: codex`.
