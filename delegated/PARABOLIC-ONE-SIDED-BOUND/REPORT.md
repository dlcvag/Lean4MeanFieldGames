# Report: `PARABOLIC-ONE-SIDED-BOUND` (`PARABOLIC-WHOLE-SPACE-ONE-SIDED-BOUND`)

## Summary

Completed all requested items in `lean/PDEBase/Parabolic/WholeSpaceOneSidedBound.lean` (1,091 lines, 0 `sorry`) on branch `work/PARABOLIC-ONE-SIDED-BOUND`, together with the proof-first proposal `docs/proposals/PARABOLIC-ONE-SIDED-BOUND.md`. No edits were made to `bibliography/proposed.bib` because all required citations (`evansPartialDifferentialEquations2010`) already exist in `bibliography/mfgv10_nn.bib`.

## What was stated and proved

All 9 public theorems in `namespace PDEBase.Parabolic` (matching `docs/proposals/PARABOLIC-ONE-SIDED-BOUND.md` character for character):

1. **One-sided bounds (Item 1):**
   - `whole_space_parabolic_one_sided_bound_subquadratic`: for `P u = ∂ₜ u - ∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u - ∑ᵢ bᵢ ∂ᵢ u - c u ≤ K` on `ℝⁿ × (t₀, t₁]`, `u(·, t₀) ≤ M` (`K, M ≥ 0`), `c ≤ γ` (`γ ≥ 0`), and upper subquadratic growth `∀ ε > 0, ∃ C, u p ≤ C + ε * ‖p.1‖ ^ 2`, proves `u(x, t) ≤ exp(γ(t - t₀)) * (M + (t - t₀)K)` on `ℝⁿ × [t₀, t₁]`.
   - `whole_space_parabolic_one_sided_bound`: specialization to `u` bounded above (`BddAbove`) and bounded entries `|a p i j| ≤ Λ`, `|b p i| ≤ B`.
2. **Two-sided and supremum bounds (Item 2):**
   - `whole_space_parabolic_two_sided_bound_subquadratic`: under `|P u| ≤ K`, `|u(·, t₀)| ≤ M`, and `∀ ε > 0, ∃ C, |u p| ≤ C + ε * ‖p.1‖ ^ 2`, proves `|u(x, t)| ≤ exp(γ(t - t₀)) * (M + (t - t₀)K)`.
   - `whole_space_parabolic_two_sided_bound`: specialization to `|u| ≤ C`, `|a p i j| ≤ Λ`, `|b p i| ≤ B`.
   - `whole_space_parabolic_sSup_bound`: derives the global supremum estimate
     `sup_{ℝⁿ × [t₀, t₁]} |u| ≤ exp(γ(t₁ - t₀)) * (sup_{ℝⁿ} |u(·, t₀)| + (t₁ - t₀) * sup_{ℝⁿ × (t₀, t₁]} |P u|)`
     from boundedness of `u` and `P u` (including the degenerate `t₀ = t₁` case cleanly).
3. **Comparison and uniqueness (Item 3):**
   - `whole_space_parabolic_comparison_subquadratic`: `P u ≤ P v` on `ℝⁿ × (t₀, t₁]`, `u(·, t₀) ≤ v(·, t₀)`, `c ≤ γ` (arbitrary `γ : ℝ`), and `u - v ≤ C + ε * ‖x‖²` imply `u ≤ v` on `ℝⁿ × [t₀, t₁]`.
   - `whole_space_parabolic_comparison`: specialization to `BddAbove` `u`, `BddBelow` `v`, and bounded `a`, `b`.
   - `whole_space_parabolic_uniqueness_subquadratic`: `P u = P v` and `u(·, t₀) = v(·, t₀)` with `|u - v| ≤ C + ε * ‖x‖²` imply `u = v`.
   - `whole_space_parabolic_uniqueness`: two bounded solutions of `P u = f` and `P v = f` with `u(·, t₀) = v(·, t₀)` agree on `ℝⁿ × [t₀, t₁]`.

## Generalizations, regularity, and growth hypotheses

- **Arbitrary time interval `[t₀, t₁]`:** Stated for arbitrary `t₀ ≤ t₁` using `(x, t) : EuclideanSpace ℝ (Fin n) × ℝ` (space-first convention of `PDEBase/Parabolic/`), rather than `[0, T]` with `0 < T`.
- **Degenerate and discontinuous coefficients:** `a(x, t)` is symmetric positive semidefinite (degeneracy including `a = 0` is allowed), with no continuity required for `a`, `b`, or `c`. Boundedness is generalized in the `_subquadratic` variants to `∑ i, a p i i ≤ Λ * (1 + ‖x‖ ^ 2)` and `∑ i, b p i ^ 2 ≤ B * (1 + ‖x‖ ^ 2)`. No lower bound on `c` is required, only `c p ≤ γ`.
- **Arbitrary `γ : ℝ` for comparison/uniqueness:** While the explicit growth estimates (`one_sided_bound`, `two_sided_bound`, `sSup_bound`) require `γ ≥ 0` (so `exp(-γ(t - t₀)) ≤ 1` preserves the upper growth bound on `u` when multiplying and shifting), the comparison and uniqueness theorems allow any `γ : ℝ` because an arbitrary signed constant `γ` only rescales `exp(-γ(t - t₀))` by positive bounded factors `[min 1 (exp(-γ(t₁ - t₀))), max 1 (exp(-γ(t₁ - t₀)))]`.
- **Minimal solution regularity without derivative bounds:** Only `ContinuousOn u (Set.univ ×ˢ Icc t₀ t₁)`, `ContDiff ℝ 2 (fun x => u (x, t))` for `t ∈ Ioc t₀ t₁`, and `DifferentiableOn ℝ (fun s => u (x, s)) (Ioc t₀ t₁)` at each `x` are assumed (so `C¹` continuity in `t` is not needed, and no bounds on `∂ₜ u`, `Du`, or `D²u` are assumed).
- **Subquadratic spatial growth:** Boundedness of `u` suffices for the barrier `δ * exp(A(t - t₀)) * (1 + ‖x‖²)` and yields the bounded corollaries directly, while the exact same barrier proves the `_subquadratic` theorems for any `u` satisfying `∀ ε > 0, ∃ C, u p ≤ C + ε * ‖p.1‖ ^ 2` (or on `|u|`, `u - v`, `|u - v|`).

## Relationship to Mathlib, TauCeti, and existing library code

- **Reused library helpers:** `PDEBase.QuadraticBarrier` (`contDiff_quad`, `fderiv_quad_apply`, `fderiv_fderiv_sub_apply'`) and `PDEBase.SecondOrderTest` (`spatial_operator_nonneg_of_isLocalMax`).
- **Existing parabolic modules checked:**
  - `WeakMaximumPrinciple.lean` works on bounded open `U × (0, T]` with uniform ellipticity (`θ > 0`) and continuous coefficients, so it does not directly cover `ℝⁿ` with degenerate `a ≥ 0` and inhomogeneous RHS `K`.
  - `WholeSpaceComparison.lean` assumes constant positive isotropic viscosity `ε Δ` (`ε > 0`) and `c = 0` or `c ≥ 0` (which does not give `c ≤ γ` for `γ > 0` or inhomogeneous RHS `K`).
  - `HeatCauchyMaximum.lean` treats the homogeneous heat equation `uₜ - Δu = 0` with quadratic exponential growth.
- **TauCeti (`1f9b4414`):** Does not yet provide `TauCeti.Analysis.PDE.Parabolic.Holder.Operator`, so the proof is built directly in `PDEBase.Parabolic` using Mathlib calculus/compactness/supremum lemmas plus `QuadraticBarrier` and `SecondOrderTest`.

## New definitions and remaining work

- **New public definitions:** None (all 9 public declarations are theorems; auxiliary constructions are `private` or local `let` bindings).
- **Remaining / dropped results:** None; all requested results are stated and proved with zero `sorry`.
- **Notes:** `python3 tools/mfg.py preflight` notes one non-failing advisory warning that `lean/PDEBase/Parabolic/WholeSpaceOneSidedBound.lean` has 1,091 lines (over about 1,000, below the 1,500-line limit).

## Verification results

- `python3 tools/mfg.py with-slot --light --purpose "Build WholeSpaceOneSidedBound and run check_axioms" -- sh -c 'lake build PDEBase.Parabolic.WholeSpaceOneSidedBound check_axioms && lake exe check_axioms PDEBase.Parabolic.WholeSpaceOneSidedBound'`:
  - Exit code `0`, `Build completed successfully (9055 jobs).`, zero tactic/linter warnings on `WholeSpaceOneSidedBound.lean`, and `check_axioms: OK (48 declarations)`.
- Proposal verification script comparing `lean/PDEBase/Parabolic/WholeSpaceOneSidedBound.lean` against `docs/proposals/PARABOLIC-ONE-SIDED-BOUND.md` and `vault/`:
  - Exit code `0`: 9 Lean public declarations, 9 proposal code blocks, `Missing: []`, `Extra: []`, `Mismatched: []`, `Proposed notes: 9, duplicate names: False, vault collisions: []`, `PROPOSAL_VERIFICATION: ALL PASSED`.
