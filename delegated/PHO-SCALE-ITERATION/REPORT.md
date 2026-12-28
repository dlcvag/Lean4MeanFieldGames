# Report: PHO-SCALE-ITERATION

Clean room: I did not consult na0b/phigherorder-lean in any form.

## Summary of Implementation

1. **Interface restatement (`lean/AnalysisBase/Interface/ScaleIteration.lean`, namespace `AnalysisBase.Holder`):**
   - `campanato_iteration_general` and `campanato_iteration`: thin interface restatements of `TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add` (`TauCeti/Analysis/SpecificLimits/DecayIteration.lean`), covering both the `γ < α` form and the `γ = β` form of Giaquinta–Martinazzi Lemma 5.13 (`giaquinta2013introduction`) without duplicating TauCeti's proof.
2. **Good-radius sequences and finite-scale decay (`lean/AnalysisBase/Holder/ScaleIteration.lean`, namespace `AnalysisBase.Holder`, importing `AnalysisBase.Interface.ScaleIteration`):**
   - `exists_good_radii_from`, `exists_good_radii`, `exists_good_radii_pos_antitone`: dependent-choice construction of a sequence of good radii `R : ℕ → ℝ`, together with positivity, antitonicity, and two-sided geometric bounds when `0 < R₀`, `0 < θ`, `lam ≤ 1`.
   - `power_decay_of_finite_scale_decay`, `power_decay_of_finite_scale_decay_on`, `exists_power_decay_of_finite_scale_decay`, `power_decay_of_single_scale_decay`: monotone nonnegative `φ` decaying by `θ ^ (ℓ * σ)` at some scale `ℓ ∈ {1, …, N}` from every `s` satisfies `φ ρ ≤ θ ^ (-N * σ) * (ρ / r) ^ σ * φ r` for `0 < ρ ≤ r`.

## Reuse Audit and Generalizations

- **TauCeti / Mathlib / Lean4MFG:** Read TauCeti's `Analysis/SpecificLimits/DecayIteration.lean`, `FastGeometric.lean`, and `Absorption.lean`. Result 3 (`campanato_iteration*`) was already proved in `DecayIteration.lean` and is restated in `lean/AnalysisBase/Interface/ScaleIteration.lean` without copying proofs; `FastGeometric.lean` (De Giorgi superlinear recurrence) and `Absorption.lean` (Giaquinta V.3.1 hole-filling absorption) are distinct. Neither Mathlib nor `lean/` contained Results 1 or 2.
- **Generalizations:** `exists_good_radii_from` allows any initial radius `R₀ : ℝ`, drops positivity/contraction hypotheses in the choice step, and records `R (l + 1) = R l` when `¬ Cont (R l)`; `power_decay_of_finite_scale_decay*` weakens `σ > 0` to `σ ≥ 0`, works on any interval `(0, r]` or `(0, R₀]`, and exposes the explicit constant `θ ^ (-(N : ℝ) * σ)`. Nonnegativity `0 ≤ φ r` is genuinely needed since a negative monotone constant function violates `φ ρ ≤ C * (ρ / r) ^ σ * φ r` as `ρ → 0⁺` for `σ > 0` and `C > 0`.

## Changed Files, New Definitions, and Spec Log

- `lean/AnalysisBase/Interface/ScaleIteration.lean` (created; 50 lines, max line length ≤ 100 columns)
- `lean/AnalysisBase/Holder/ScaleIteration.lean` (created; 239 lines, max line length ≤ 100 columns)
- `docs/SPEC_CHANGES.md` (updated; logged the new interface file `lean/AnalysisBase/Interface/ScaleIteration.lean`)
- `docs/proposals/PHO-SCALE-ITERATION.md` (created; all 9 verbatim signatures verified)
- `delegated/PHO-SCALE-ITERATION/REPORT.md` (this report)

No new definitions (`0` new `def` or `structure` declarations), `bibliography/proposed.bib` needed no edits (`giaquinta2013introduction` already exists in `bibliography/mfgv10_nn.bib`), and nothing from the task brief is left unproved.

## Checks

All builds and axiom checks were run through `python3 tools/mfg.py with-slot --light`:

- `python3 tools/mfg.py with-slot --light --purpose "build ScaleIteration modules and check_axioms" -- lake build AnalysisBase.Interface.ScaleIteration AnalysisBase.Holder.ScaleIteration check_axioms`: exited 0 (`Build completed successfully (9056 jobs).`), zero errors, only the standard `import Mathlib` module-system warnings.
- `python3 tools/mfg.py with-slot --light --purpose "check axioms for ScaleIteration" -- bash -c "lake exe check_axioms AnalysisBase.Interface.ScaleIteration && lake exe check_axioms AnalysisBase.Holder.ScaleIteration"`: exited 0 (`check_axioms: OK (2 declarations)` and `check_axioms: OK (10 declarations)`).
- Line lengths & hygiene: `50` and `239` lines respectively, `0` lines over 100 columns in either file; static hygiene scans clean (`AnalysisBase/Holder/ScaleIteration.lean` has no direct `TauCeti` import/reference).
- `docs/proposals/PHO-SCALE-ITERATION.md`: Python check verified all 9 fenced Lean signatures match `Interface/ScaleIteration.lean` and `Holder/ScaleIteration.lean` verbatim in order.
- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.`

## Unsure

- Full `python3 tools/mfg.py check` was not run per `AGENTS.md` ("Don't run a full `mfg.py check` on a branch before landing it on this machine").
- `literature/` is absent in delegated clones, so `giaquinta2013introduction` Lemma 5.13 was checked against TauCeti's `DecayIteration.lean` docstring and `bibliography/mfgv10_nn.bib` rather than reading PDF files directly.
