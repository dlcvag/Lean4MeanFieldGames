/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLineJunction
import PDEBase.Spec.Control.EulerLagrangeFlow

/-!
# Calibrated lines: assembly

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.46 and 7.47 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 2009–2097).

The forward and backward halves (`PDEBase.Control.exists_forward_half`,
`PDEBase.Control.exists_backward_half`) have the same velocity at `y`
(`PDEBase.Control.deriv_eq_of_glued_halves`), so they are one Euler–Lagrange curve
(`PDEBase.Control.exists_line`). A `C¹` curve along which a function `u` changes by the action is
calibrated by `u` on `ℝ` and on every compact interval
(`PDEBase.Control.isCalibratedOn_univ_of_exact`, `PDEBase.Control.isCalibratedOn_Icc_of_exact`).

## Main declarations

* `PDEBase.Control.exists_line`
* `PDEBase.Control.isCalibratedOn_univ_of_exact`, `PDEBase.Control.isCalibratedOn_Icc_of_exact`
* `PDEBase.Control.exists_line_calibrated`
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal Interval

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- The action integrand of a `C¹` curve is continuous. -/
lemma continuous_lagrangian_curve (hL : IsPeriodicTonelli L θ) {γ : ℝ → Euc n}
    (hγ : ContDiff ℝ 1 γ) : Continuous fun s => L (γ s) (deriv γ s) :=
  hL.continuous_L.comp (hγ.continuous.prodMk (hγ.continuous_deriv le_rfl))

/-- A `C¹` curve along which `u` changes by the action is calibrated by `u` on `ℝ`. -/
lemma isCalibratedOn_univ_of_exact (hL : IsPeriodicTonelli L θ) (c : ℝ) {u : Euc n → ℝ}
    {γ : ℝ → Euc n} (hγ : ContDiff ℝ 1 γ)
    (hex : ∀ a b : ℝ, a ≤ b → u (γ b) - u (γ a) = ∫ s in a..b, (L (γ s) (deriv γ s) + c)) :
    IsCalibratedOn L c u γ Set.univ := by
  intro a _ b _ hab
  have hc := continuous_lagrangian_curve hL hγ
  refine ⟨subset_univ _, hγ.contDiffOn.absolutelyContinuousOnInterval, ?_, ?_⟩
  · simpa only [derivWithin_univ] using hc.intervalIntegrable a b
  · simpa only [derivWithin_univ] using hex a b hab

/-- A `C¹` curve along which `u` changes by the action is calibrated by `u` on `[A, B]`. -/
lemma isCalibratedOn_Icc_of_exact (hL : IsPeriodicTonelli L θ) (c : ℝ) {u : Euc n → ℝ}
    {γ : ℝ → Euc n} (hγ : ContDiff ℝ 1 γ) {A B : ℝ}
    (hex : ∀ a b : ℝ, a ≤ b → u (γ b) - u (γ a) = ∫ s in a..b, (L (γ s) (deriv γ s) + c)) :
    IsCalibratedOn L c u γ (Set.Icc A B) := by
  intro a ha b hb hab
  have hc := continuous_lagrangian_curve hL hγ
  have hae : ∀ᵐ s ∂(volume.restrict (Ι a b)),
      derivWithin γ (Icc A B) s = deriv γ s := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ B := by
      simpa using (Set.countable_singleton B).ae_notMem volume
    have hne' : ∀ᵐ s ∂(volume.restrict (Ι a b)), s ≠ B := ae_restrict_of_ae hne
    filter_upwards [hne', ae_restrict_mem measurableSet_uIoc] with s hs1 hs2
    rw [uIoc_of_le hab] at hs2
    have hsB : s < B := lt_of_le_of_ne (hs2.2.trans hb.2) hs1
    have hsA : A < s := lt_of_le_of_lt ha.1 hs2.1
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hsA hsB)
  refine ⟨Icc_subset_Icc ha.1 hb.2, hγ.contDiffOn.absolutelyContinuousOnInterval, ?_, ?_⟩
  · refine (hc.intervalIntegrable a b).congr_ae ?_
    filter_upwards [hae] with s hs
    rw [hs]
  · rw [hex a b hab]
    refine intervalIntegral.integral_congr_ae ?_
    have hae' : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι a b → derivWithin γ (Icc A B) s = deriv γ s :=
      (ae_restrict_iff' measurableSet_uIoc).1 hae
    filter_upwards [hae'] with s hs hs'
    rw [hs hs']

/-- **The calibrated line** (Tran, `chapter-weakkam.tex`, lines 2024–2068): for `y` in the projected
Aubry set there is a `C¹` curve `γ` through `y` with `S(γ t, y) = -S(y, γ t) = ∫₀ᵗ (L + c)` for
every `t`. It is an Euler–Lagrange curve. -/
theorem exists_line (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {y : Euc n}
    (hy : y ∈ projectedAubrySet (hamOfTonelli L) c) :
    ∃ γ : ℝ → Euc n, IsEulerLagrangeCurve L γ ∧ γ 0 = y ∧ ∀ t : ℝ,
      periodicMetricSubsolution (hamOfTonelli L) c (γ t) y =
          ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) ∧
        periodicMetricSubsolution (hamOfTonelli L) c y (γ t) =
          -∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) := by
  obtain ⟨γp, hp, hp0, hfp⟩ := exists_forward_half hL hc hy
  obtain ⟨γm, hm, hm0, hfm⟩ := exists_backward_half hL hc hy
  have hv := deriv_eq_of_glued_halves hL hc hp.1 hm.1 hp0 hm0 (fun t ht => (hfp t ht).1)
    (fun t ht => (hfm t ht).1)
  have hEq : ∀ t, γm t = γp t := fun t => by
    have h1 := eulerLagrangeFlow_eq hL hp (z := (y, deriv γp 0)) hp0 rfl t
    have h2 := eulerLagrangeFlow_eq hL hm (z := (y, deriv γp 0)) hm0 hv.symm t
    exact (congrArg Prod.fst (h2.symm.trans h1))
  have hfun : γm = γp := funext hEq
  subst hfun
  refine ⟨γm, hm, hm0, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · exact hfp t ht
  · obtain ⟨h1, h2⟩ := hfm t ht
    rw [intervalIntegral.integral_symm 0 t] at h1 h2
    exact ⟨by rw [h1, neg_neg], h2⟩

/-- **Theorem 7.47, with the calibration**: for `y` in the projected Aubry set there is a `C¹` curve
`γ` through `y` with `S(γ t, y) = -S(y, γ t) = ∫₀ᵗ (L + c)` such that every Lipschitz periodic
subsolution `u` changes along `γ` by the action: `u(γ b) - u(γ a) = ∫ₐᵇ (L + c)`. -/
theorem exists_line_calibrated (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {y : Euc n}
    (hy : y ∈ projectedAubrySet (hamOfTonelli L) c) :
    ∃ γ : ℝ → Euc n, ContDiff ℝ 1 γ ∧ γ 0 = y ∧
      (∀ t : ℝ, periodicMetricSubsolution (hamOfTonelli L) c (γ t) y =
          ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) ∧
        periodicMetricSubsolution (hamOfTonelli L) c y (γ t) =
          -∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c)) ∧
      ∀ u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c, ∀ a b : ℝ, a ≤ b →
        u (γ b) - u (γ a) = ∫ s in a..b, (L (γ s) (deriv γ s) + c) := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨γ, hγ, hγ0, hS⟩ := exists_line hL hc hy
  refine ⟨γ, hγ.1, hγ0, hS, fun u hu a b hab => ?_⟩
  have hcont := continuous_lagrangian_curve hL hγ.1
  have hval : ∀ t, u (γ t) = u y + ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) := fun t => by
    have h1 := le_periodicMetricSubsolution hH hu (γ t) y
    have h2 := le_periodicMetricSubsolution hH hu y (γ t)
    rw [(hS t).1] at h1
    rw [(hS t).2] at h2
    linarith
  rw [hval a, hval b]
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun s => L (γ s) (deriv γ s) + c) volume p q :=
    fun p q => (hcont.add continuous_const).intervalIntegrable p q
  have := intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  linarith

end PDEBase.Control

end
