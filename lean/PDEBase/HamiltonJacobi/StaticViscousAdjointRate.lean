/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscousFinal

/-!
# Existence prerequisites for the static adjoint estimate

The spatial derivative bound and uniform superlinearity in Tran's condition
`Lec11-coercivity of H` imply the coercivity used by the existing static existence theory.
This supplies the two existence conclusions of Theorem 1.47, label
`Rate of convergence for static problem convex`, `chapter1-HJ.tex`, lines 2419–2428.
The estimate for averages is not asserted in this file.
-/

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
open PDEBase.Parabolic

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Uniform superlinearity and a linear bound on the spatial derivative imply coercivity of
`Φ = H²/2 + D_xH · p`. This verifies the existence hypothesis preceding Tran's Theorem 1.47
(`Lec11-coercivity of H`, `chapter1-HJ.tex`, lines 2256–2262). -/
theorem isCoercivePhi_of_uniform_superlinear {n : ℕ} {H : Eucl n → Eucl n → ℝ}
    (hH : Differentiable ℝ (hamF H))
    (hH_dx : ∃ C₁ : ℝ, ∀ x p : Eucl n,
      ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p : Eucl n,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    IsCoercivePhi H := by
  obtain ⟨C₁, hC₁⟩ := hH_dx
  let C := |C₁|
  have hC : 0 ≤ C := abs_nonneg _
  obtain ⟨R, hR⟩ := hH_sup (2 * (C + 1))
  intro N
  refine ⟨max R (|N| + 1), (by positivity), fun x p hp => ?_⟩
  have hpR : R ≤ ‖p‖ := (le_max_left _ _).trans hp
  have hpN : |N| + 1 ≤ ‖p‖ := (le_max_right _ _).trans hp
  have hp1 : 1 ≤ ‖p‖ := by linarith [abs_nonneg N]
  have hsq : (2 * (C + 1) * ‖p‖) ^ 2 ≤ H x p ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hR x p hpR) 2
  have hder : fderiv ℝ (fun y => H y p) x p =
      fderiv ℝ (hamF H) (x, p) (p, 0) := by
    have hpair : HasFDerivAt (fun y : Eucl n => (y, p))
        ((ContinuousLinearMap.id ℝ (Eucl n)).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
    have hd := (hH (x, p)).hasFDerivAt.comp x hpair
    simpa [Function.comp_def, hamF] using
      congrArg (fun L : Eucl n →L[ℝ] ℝ => L p) hd.fderiv
  have hbound : ‖fderiv ℝ (fun y => H y p) x‖ ≤ C * (1 + ‖p‖) :=
    (hC₁ x p).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
  have hlower : -(C * (1 + ‖p‖) * ‖p‖) ≤
      fderiv ℝ (hamF H) (x, p) (p, 0) := by
    rw [← hder]
    have hnorm := (fderiv ℝ (fun y => H y p) x).le_opNorm p
    have habs : |fderiv ℝ (fun y => H y p) x p| ≤ C * (1 + ‖p‖) * ‖p‖ :=
      hnorm.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg p))
    exact (abs_le.mp habs).1
  have herr : C * (1 + ‖p‖) * ‖p‖ ≤ 2 * C * ‖p‖ ^ 2 := by
    nlinarith [mul_nonneg hC (mul_nonneg (sub_nonneg.mpr hp1) (norm_nonneg p))]
  have hphi : ‖p‖ ^ 2 ≤ hjPhi H x p := by
    unfold hjPhi
    nlinarith [sq_nonneg (C * ‖p‖), mul_nonneg hC (sq_nonneg ‖p‖), sq_nonneg ‖p‖]
  apply le_trans _ hphi
  nlinarith [le_abs_self N, sq_nonneg (‖p‖ - 1)]

/-- The first two conclusions of Tran's Theorem 1.47 under its Hamiltonian hypotheses.
The viscosity-independent gradient bound is retained for the subsequent adjoint estimate
(`Rate of convergence for static problem convex`, `chapter1-HJ.tex`, lines 2419–2428). -/
theorem static_viscous_adjoint_existence {n : ℕ} {H : Eucl n → Eucl n → ℝ}
    (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H)
    (hH_dx : ∃ C₁ : ℝ, ∀ x p : Eucl n,
      ‖fderiv ℝ (fun y => H y p) x‖ ≤ C₁ * (1 + ‖p‖))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p : Eucl n,
      R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    (∃ u : Eucl n → ℝ, Continuous u ∧ (∃ C, ∀ x, |u x| ≤ C) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) ∧
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 →
      ∃ w : Eucl n → ℝ, ContDiff ℝ 2 w ∧ (∃ C, ∀ x, |w x| ≤ C) ∧
        (∀ x, ‖gradient w x‖ ≤ R) ∧
        ∀ x : Eucl n, w x + H x (gradient w x) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) = 0 := by
  have hΦ := isCoercivePhi_of_uniform_superlinear
    (hH.contDiff.differentiable (by norm_num)) hH_dx hH_sup
  obtain ⟨R, hR, hu, hw, -, -⟩ := tran_theorem_1_42 hn hH hΦ
  exact ⟨hu, R, hR, hw⟩

/-- The last calculus step in Tran's Theorem 1.47 (`chapter1-HJ.tex`, lines 2493–2499).
For a scalar average whose derivative is bounded on the positive parameter interval,
the fundamental theorem on `[δ, ε]` and the limit as `δ → 0` give the linear rate.
The existence and bound of that derivative remain separate hypotheses. -/
theorem static_adjoint_average_rate_of_derivative {F F' : ℝ → ℝ} {E C L : ℝ}
    (hC : 0 ≤ C) (hderiv : ∀ t ∈ Ioc 0 E, HasDerivAt F (F' t) t)
    (hcont : ContinuousOn F' (Ioc 0 E)) (hbound : ∀ t ∈ Ioc 0 E, |F' t| ≤ C)
    (hlim : Tendsto F (𝓝[>] 0) (𝓝 L)) {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ E) :
    |F ε - L| ≤ C * ε := by
  have hlimit : Tendsto (fun δ => |F ε - F δ|) (𝓝[>] 0) (𝓝 |F ε - L|) :=
    (tendsto_const_nhds.sub hlim).abs
  refine le_of_tendsto hlimit ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  have hsub : Icc δ ε ⊆ Ioc 0 E := fun t ht =>
    ⟨hδ.1.trans_le ht.1, ht.2.trans hεE⟩
  have hFTC : (∫ t in δ..ε, F' t) = F ε - F δ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      exact hderiv t (hsub (by simpa only [uIcc_of_le hδ.2.le] using ht))
    · exact ContinuousOn.intervalIntegrable_of_Icc hδ.2.le (hcont.mono hsub)
  have hnorm : |∫ t in δ..ε, F' t| ≤ C * |ε - δ| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Ioc δ ε := by simpa only [uIoc_of_le hδ.2.le] using ht
    simpa only [Real.norm_eq_abs] using hbound t (hsub ⟨ht'.1.le, ht'.2⟩)
  rw [hFTC, abs_of_pos (sub_pos.mpr hδ.2)] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left (by linarith [hδ.1]) hC)

end PDEBase.HamiltonJacobi

end
