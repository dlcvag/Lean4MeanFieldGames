/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: an optimal-control upper bound for Hamilton–Jacobi subsolutions on the torus

Targets from `PDEBase.HamiltonJacobi.SubsolutionControlBound` (its modules `GaussianBounds` and
`ControlBound`): Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems*
(2016), §3.4, Proposition 3.12 (printed pp. 27–28): a counterexample to the bound as printed, and
the bound with the term linear in `‖V‖_{L^p}` that holds on the torus, and the endpoint
`p = ∞`. Each statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Real Set Filter Topology Metric ContinuousLinearMap Function AnalysisBase.Domains
open scoped BigOperators ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Refutation of the printed bound in GPV §3.4, Proposition 3.12 (pp. 27–28):**
For every `d ≥ 1`, `T > 0`, `γ > 1`, `p > d + 1`, and every candidate constant `C : ℝ`, there
exist smooth periodic `u ≥ 0` with `u(T, ·) = 0` and continuous periodic `V` solving (3.28)
`-u_t + (1 / γ) |Du|^γ + V ≤ 0` on `[0, T] × ℝ^d` such that
`C + C * ‖V‖_{L^p(𝕋^d × [0, T])}^{γ' p / (d + γ' p)} < u(0, 0)`. -/
theorem gpv_prop_3_12_printed_false
    {d : ℕ} (hd : 1 ≤ d) {T γ p : ℝ} (hT : 0 < T) (hγ : 1 < γ) (hp : (d : ℝ) + 1 < p)
    (C : ℝ) :
    let γ' : ℝ := γ / (γ - 1)
    let θ : ℝ := γ' * p / ((d : ℝ) + γ' * p)
    ∃ (u V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 u ∧
      Continuous V ∧
      (∀ t, IsPeriodic (fun x => u (t, x))) ∧
      (∀ t, IsPeriodic (fun x => V (t, x))) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x)) ∧
      (∀ x, u (T, x) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        -deriv (fun s => u (s, x)) t +
            (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤ 0) ∧
      C + C * ((∫ s in Set.Ioc 0 T, ∫ y in euclideanCell d, |V (s, y)| ^ p) ^ (1 / p)) ^ θ <
        u (0, 0) := by
  sorry

/-- **Corrected Proposition 3.12 of GPV §3.4 (pp. 27–28):**
Let `T > 0`, `γ > 1`, `p > d + 1`, and `M_T ≥ 0`. Let `γ' = γ / (γ - 1)`. There exists a constant
`C > 0`, depending only on `M_T`, `γ`, `p`, `T`, and `d`, such that for every `u ∈ C²(ℝ × ℝ^d)`
and continuous `V : ℝ × ℝ^d → ℝ`, both spatially integer-periodic on `[0, T] × ℝ^d`, with
`u ≥ 0` on `[0, T] × ℝ^d`, `u(T, x) ≤ M_T` for all `x`, and solving (3.28)
`-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ 0` on `[0, T] × ℝ^d`, we have for all `t ∈ [0, T]` and
`x ∈ ℝ^d`:
`u(t, x) ≤ C + C * ‖V‖_{L^p(𝕋^d × [0, T])}^{γ' p / (d + γ' p)} + C * ‖V‖_{L^p(𝕋^d × [0, T])}`.

See `gpv_prop_3_12_printed_false` for the counterexample showing that the linear `+ C * ‖V‖_{L^p}`
term (coming from the `+ 1` in the `L^{p'}(𝕋^d)` norm of the periodized Gaussian) is necessary on
the torus. -/
theorem subsolution_control_bound
    {d : ℕ} {T γ p M_T : ℝ} (hT : 0 < T) (hγ : 1 < γ) (hp : (d : ℝ) + 1 < p) (hMT : 0 ≤ M_T) :
    let γ' : ℝ := γ / (γ - 1)
    ∃ C : ℝ, 0 < C ∧
      ∀ (u V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ 2 u →
        ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) →
        (∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => u (t, x))) →
        (∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => V (t, x))) →
        (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x)) →
        (∀ x, u (T, x) ≤ M_T) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
          -deriv (fun s => u (s, x)) t +
              (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤ 0) →
        ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
          let NV : ℝ := (∫ s in Set.Ioc 0 T, ∫ y in euclideanCell d, |V (s, y)| ^ p) ^ (1 / p)
          u (t, x) ≤ C + C * NV ^ (γ' * p / ((d : ℝ) + γ' * p)) + C * NV := by
  sorry

/-- **Proposition 3.12 of GPV §3.4 (pp. 27–28) at the endpoint `p = ∞`:**
if `γ > 1`, `u ∈ C²(ℝ × ℝ^d)` solves (3.28) `-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ 0` on
`[0, T] × ℝ^d`, `u(T, x) ≤ M_T` for all `x`, and `|V| ≤ M` on `[0, T] × ℝ^d` (so `M` bounds
`‖V‖_{L^∞}`), then `u(t, x) ≤ M_T + (T - t) M` for all `t ∈ [0, T]` and `x`. Here the bound is
linear in `‖V‖_{L^∞}`, with constant `max M_T T`; the constant potential `V = -M`,
`u = M (T - t)` attains it. -/
theorem subsolution_control_bound_top
    {d : ℕ} {T γ M_T M : ℝ} (hγ : 1 < γ)
    {u V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x, |V (t, x)| ≤ M)
    (huT : ∀ x, u (T, x) ≤ M_T)
    (hsub : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u (s, x)) t +
          (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ M_T + (T - t) * M := by
  sorry

end PDEBase.HamiltonJacobi

end
