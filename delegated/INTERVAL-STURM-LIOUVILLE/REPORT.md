# Report: `INTERVAL-STURM-LIOUVILLE`

## 1. Summary of Results Stated and Proved

All six target theorems in `lean/PDEBase/Elliptic/IntervalSturmLiouville.lean` (`namespace PDEBase.Elliptic`) have been stated and proved with zero `sorry` and zero non-standard axioms, matching the exact Lean signatures in `docs/proposals/INTERVAL-STURM-LIOUVILLE.md` and the inline `H¹(0, 1)` / `H₀¹(0, 1)` conventions of `lean/PDEBase/Elliptic/IntervalDirichlet.lean`:

1. **`PDEBase.Elliptic.interval_sturm_liouville_dirichlet_weak_solution`** (`Interval-Sturm-Liouville-Dirichlet-Weak-Solution`, Brezis Section 8.4, starred Example 2, printed pp. 223–224, equations (18)–(19)):
   For `p ∈ C¹` with `p ≥ α > 0` on `[0, 1]`, `q` continuous on `[0, 1]` with `q ≥ 0`, and `f ∈ L²(0, 1)`, proves existence, uniqueness, and energy minimization in `H₀¹(0, 1)` for `∫₀¹ p u' v' + ∫₀¹ q u v = ∫₀¹ f v`. Coercivity on the closed subspace `H₀¹(0, 1) ⊆ L²(0, 1) × L²(0, 1)` uses Poincaré's inequality `∫₀¹ u² ≤ ∫₀¹ u'²` (`poincare_sq_primitive0`) since `q` is only assumed `≥ 0` (unlike `q = 1` in `IntervalDirichlet.lean`), and existence follows from Mathlib's Lax–Milgram equivalence `IsCoercive.continuousLinearEquivOfBilin`.
2. **`PDEBase.Elliptic.interval_sturm_liouville_dirichlet_h2_regularity`** (`Interval-Sturm-Liouville-Dirichlet-H2-Regularity`, Brezis Section 8.4, Example 2, printed p. 224):
   For `p ∈ C¹` with `p ≥ α > 0` on `[0, 1]`, `q` continuous on `[0, 1]`, and `f ∈ L²(0, 1)`, proves that any weak solution `(u, u')` satisfies `p u' ∈ H¹(0, 1)` and `u ∈ H²(0, 1)`: `u'` agrees a.e. on `(0, 1)` with a continuous function `u₁'` on `[0, 1]`, `p u₁'` has weak derivative `flux' ∈ L²(0, 1)` with `-flux' + q u = f` a.e., and `u₁'` has weak derivative `u'' ∈ L²(0, 1)` with `-(p' u₁' + p u'') + q u = f` a.e. on `(0, 1)`. Uses `interval_sobolev_continuous_representative` for `p u'` and `interval_sobolev_product_rule` against `(p_ext)⁻¹` constructed via a smooth bump extension (`exists_c1_pos_extension`).
3. **`PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity`** (`Interval-Sturm-Liouville-Dirichlet-Classical-Regularity`, Brezis Section 8.4, Example 2, printed p. 224):
   For continuous `f` on `[0, 1]`, proves existence and uniqueness on `[0, 1]` of a `ContDiff ℝ 2` solution satisfying `-deriv (fun y => p y * deriv u y) x + q x * u x = f x` on `[0, 1]` and `u 0 = u 1 = 0`, together with weak compatibility on `H₀¹(0, 1)`.
4. **`PDEBase.Elliptic.interval_neumann_homogeneous_solution`** (`Interval-Neumann-Homogeneous-Solution`, Brezis Section 8.4, Proposition 8.17, Example 3, printed p. 225, equations (21)–(23)):
   For `f ∈ L²(0, 1)`, proves existence and uniqueness of `u ∈ H²(0, 1)` (`u, u'` continuous on `[0, 1]`, `u' 0 = u' 1 = 0` evaluated on the continuous representative `u'`, `u'' ∈ L²(0, 1)`, `-u'' + u = f` a.e. on `(0, 1)`), together with the `H¹(0, 1)` weak formulation and energy minimization.
5. **`PDEBase.Elliptic.interval_neumann_inhomogeneous_solution`** (`Interval-Neumann-Inhomogeneous-Solution`, Brezis Section 8.4, Proposition 8.18, Example 4, printed p. 226, equation (24)):
   For `α, β ∈ ℝ` and `f ∈ L²(0, 1)`, proves existence and uniqueness of `u ∈ H²(0, 1)` solving `-u'' + u = f` a.e. on `(0, 1)` with `u' 0 = α` and `u' 1 = β`, together with the weak Neumann identity `∫₀¹ u' v' + ∫₀¹ u v = ∫₀¹ f v - α v(0) + β v(1)` and energy minimization of `½ ∫₀¹ (v'² + v²) - ∫₀¹ f v + α v(0) - β v(1)` over continuous `(v, v') ∈ H¹(0, 1)`, via Brezis's quadratic boundary lift `w₀(x) = α x + ((β - α) / 2) x²`.
6. **`PDEBase.Elliptic.interval_neumann_classical_regularity`** (`Interval-Neumann-Classical-Regularity`, Brezis Section 8.4, Propositions 8.17–8.18, printed pp. 225–226):
   For `α, β ∈ ℝ` and continuous `f` on `[0, 1]`, proves existence, weak compatibility, and uniqueness on `[0, 1]` of a `ContDiff ℝ 2` solution satisfying `-deriv (deriv u) x + u x = f x` on `[0, 1]`, `deriv u 0 = α`, and `deriv u 1 = β`.

## 2. Source Numbering Note

In `Brezis2011.pdf` (PDF offset `+15`), `TASK.md` item 1 ("Proposition 8.17 (Sturm–Liouville, Dirichlet)") corresponds to starred **Example 2 (Sturm–Liouville problem)** on printed pp. 223–224; **Proposition 8.17** (printed p. 225) is the homogeneous Neumann problem (Example 3), and **Proposition 8.18** (printed p. 226) is the inhomogeneous Neumann problem (Example 4). Both the Sturm–Liouville Dirichlet problem and Propositions 8.17–8.18 are proved in full.

## 3. What Mathlib and the Library Already Had

- **Mathlib:** Lax–Milgram (`IsCoercive`, `IsCoercive.continuousLinearEquivOfBilin`), Riesz representation (`InnerProductSpace.toDual`), `Lp` / `WithLp 2` Hilbert space structure, `ContDiffBump` and `IsCompact.exists_thickening_subset_open`, and FTC / integration by parts for `AbsolutelyContinuousOnInterval` and `intervalIntegral.integral_hasDerivAt_right`.
- **Lean4MFG (`AnalysisBase.Sobolev` and `PDEBase.Elliptic`):**
  - `AnalysisBase.Sobolev.interval_weak_derivative_zero_constant` and `AnalysisBase.Sobolev.interval_sobolev_continuous_representative` (`lean/AnalysisBase/Sobolev/IntervalWeakDerivative.lean`) for continuous representatives and FTC of `H¹(0, 1)` functions;
  - `AnalysisBase.Sobolev.interval_sobolev_product_rule` (`lean/AnalysisBase/Sobolev/IntervalCalculus.lean`) for the Sobolev product rule and Sobolev integration by parts (`∫ u v' + ∫ u' v = [u v]₀¹`);
  - `lean/PDEBase/Elliptic/IntervalDirichlet.lean` (Propositions 8.15–8.16 and Theorem 8.19 / Corollary 8.20 for constant-coefficient Dirichlet `-u'' + u = f`), whose inline `H¹` / `H₀¹` conventions were matched directly.

## 4. What Was Left Out and Why

- Unnumbered Examples 5, 6, and 7 at the end of Section 8.4 (printed pp. 226–227: mixed Dirichlet–Neumann, Robin, and periodic boundary conditions), which Brezis leaves as brief exercise sketches ("The proof is left to the reader as an exercise") rather than numbered propositions, were left out in accordance with `TASK.md` item 2 ("do the Neumann case first and the others only if time allows").

## 5. New Public Definitions Requiring Owner Approval

- **None.** All 6 declarations added to `PDEBase.Elliptic` are theorems; all helper submodules and operators in `IntervalSturmLiouville.lean` are `private`.

## 6. Uncertainties / Modeling Choices

- None regarding mathematical validity or vacuousness: every weak derivative is stated against `C_c¹(0, 1)` test functions, every weak boundary value (`u 0`, `u 1`, `v 0`, `v 1`, `u' 0`, `u' 1`) is evaluated on a function proved `ContinuousOn · (Set.Icc 0 1)`, and `deriv` is applied only to functions with an explicit `ContDiff ℝ 1` or `ContDiff ℝ 2` hypothesis.
