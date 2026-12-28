/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Challenge: an integral inequality for Hamilton–Jacobi subsolutions on the torus

Targets from `PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity`: Gomes, Pimentel and
Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §3.4, Lemma 3.17 (printed
p. 30) with the factor `1 / γ` of (3.27), and a counterexample to the display as printed. Each
statement is the proved one, with `sorry` for its proof.
-/

open MeasureTheory Real Set Filter Topology Metric ContinuousLinearMap AnalysisBase.Domains
open scoped BigOperators ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Integral identity for Hamilton–Jacobi subsolutions on the torus** (Gomes, Pimentel, and
Voskanyan, *Regularity Theory for Mean-Field Game Systems*, §3.4, Lemma 3.17, printed p. 30,
with the missing factor `1 / γ` from equation (3.27) restored).

Let `φ ∈ C²(ℝ)` be increasing (`Monotone φ`), `γ > 0`, and let `u ∈ C²(ℝ × ℝ^d)` be spatially
integer-periodic and nonnegative on `[0, T] × ℝ^d`, satisfying the subsolution inequality (3.27)
`-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ Δu` on `(0, T) × ℝ^d`, where `V` is continuous on
`[0, T] × ℝ^d`. Then for every `t ∈ (0, T)`, the function `s ↦ ∫_{𝕋^d} φ(u(s, x)) dx` is
differentiable at `t` with derivative `∫_{𝕋^d} φ'(u(t, x)) u_t(t, x) dx`, and
`-d/dt ∫_{𝕋^d} φ(u) dx + ∫_{𝕋^d} [(1 / γ) φ'(u) |Du|^γ + φ''(u) |Du|^2] dx
  ≤ ∫_{𝕋^d} |V| φ'(u) dx`. -/
theorem subsolution_integral_identity
    {d : ℕ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_mono : Monotone φ)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => u (t, x)))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x))
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
    (hsub : ∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u (s, x)) t +
          (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤
        ∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => u (t, y))) x)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in euclideanCell d, φ (u (s, x)))
      (∫ x in euclideanCell d, deriv φ (u (t, x)) * deriv (fun s => u (s, x)) t) t ∧
    -deriv (fun s => ∫ x in euclideanCell d, φ (u (s, x))) t +
        ∫ x in euclideanCell d,
          ((1 / γ) * deriv φ (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ +
            deriv (deriv φ) (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ 2) ≤
      ∫ x in euclideanCell d, |V (t, x)| * deriv φ (u (t, x)) := by
  sorry

/-- **Counterexample to the printed display of GPV §3.4, Lemma 3.17 (p. 30):**
the display without the factor `1 / γ` is false, already in dimension `d = 1`. The negated
statement has every hypothesis of the lemma (and of `subsolution_integral_identity`, with the
book's `γ > 1`): `φ ∈ C²` nondecreasing, `u ∈ C²` periodic and nonnegative on `[0, T] × ℝ`,
`V` continuous, and the subsolution inequality (3.27) on `(0, T) × ℝ`. The witness is `T = 1`,
`γ = 2`, `φ = id`, `u(t, x) = 6 + 5 sin(2πx)` and
`V(t, x) = -20π² sin(2πx) - 50π² cos²(2πx)`, for which (3.27) holds with equality at every time;
at `t = 1 / 2` the printed left side is `∫ |Du|² = 50π²` and the right side is
`∫ |V| ≤ 45π²`. -/
theorem gpv_lemma_3_17_printed_false :
    ¬ ∀ (T γ : ℝ) (φ : ℝ → ℝ) (u V : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ),
      0 < T → 1 < γ → ContDiff ℝ 2 φ → Monotone φ → ContDiff ℝ 2 u →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => u (t, x))) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x)) →
      ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin 1),
        -deriv (fun s => u (s, x)) t +
            (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤
          ∑ i : Fin 1, partialDeriv i (partialDeriv i (fun y => u (t, y))) x) →
      ∀ t ∈ Set.Ioo 0 T,
        -deriv (fun s => ∫ x in euclideanCell 1, φ (u (s, x))) t +
            ∫ x in euclideanCell 1,
              (deriv φ (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ +
                deriv (deriv φ) (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ 2) ≤
          ∫ x in euclideanCell 1, |V (t, x)| * deriv φ (u (t, x)) := by
  sorry

end PDEBase.HamiltonJacobi

end
