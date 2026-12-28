/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLagrangianPerturbation
import AnalysisBase.Convex.FrechetDifferentials

/-!
# Subsolutions are differentiable inside calibrated curves

Helper file for `PDEBase.Control.AubryLagrangian`: the argument of the proof of Theorem 7.6 of Hung
V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines
236–280), for a Lipschitz periodic subsolution `u` in place of the solution of the cell problem,
as Remark 7.47 (lines 2087–2097) allows.

## Proof outline

If `γ` is `C¹` on `[a, b]` and calibrated by `u`, and `a < t < b`, `y = γ(t)`, the book touches `u`
at `y` from above by `φ(x) = u(γ(a)) + ∫ₐᵗ (L(ξ_x, ξ_x') + c) ds` and from below by
`ψ(x) = u(γ(b)) - ∫ₜᵇ (L(η_x, η_x') + c) ds`, where `ξ_x` and `η_x` are `γ` plus an affine multiple
of `x - y` that reaches `x` at time `t`. The action inequality (`action_inequality_Icc`) gives
`ψ ≤ u ≤ φ`, and the calibration gives equality at `y`. Both are differentiable
(`exists_hasFDerivAt_perturbedAction`), so `D⁺u(y)` and `D⁻u(y)` are nonempty and `u` is
differentiable at `y`. The book then computes `Dφ(y)` by the Euler–Lagrange equation. Here the
gradient is read off differently, without the Euler–Lagrange equation: the action inequality along
segments gives `⟪Du(y), w⟫ ≤ L(y, w) + c` for every `w`, calibration gives equality at `w = γ'(t)`,
so `γ'(t)` maximizes `w ↦ ⟪Du(y), w⟫ - L(y, w)` and `Du(y) = D_vL(y, γ'(t))`.

## Main declarations

* `PDEBase.Control.differentiableAt_of_calibrated`: the differentiability.
* `PDEBase.Control.gradient_eq_DvL_of_calibrated`: the formula for the gradient.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Convex

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- A function touched from above at `y` by a function differentiable at `y` has a supergradient
there. -/
lemma isSupergradient_of_le_hasFDerivAt {u φ : Euc n → ℝ} {y : Euc n} {D : Euc n →L[ℝ] ℝ}
    (hle : ∀ x, u x ≤ φ x) (heq : u y = φ y) (hφ : HasFDerivAt φ D y) :
    AnalysisBase.Convex.IsSupergradient u y ((InnerProductSpace.toDual ℝ (Euc n)).symm D) := by
  intro ε hε
  have h := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hφ).def hε
  filter_upwards [h] with h hh
  have h1 : u (y + h) ≤ φ (y + h) := hle _
  have h2 : inner ℝ ((InnerProductSpace.toDual ℝ (Euc n)).symm D) h = D h :=
    InnerProductSpace.toDual_symm_apply
  rw [h2]
  have h3 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hh)
  linarith

/-- A function touched from below at `y` by a function differentiable at `y` has a subgradient
there. -/
lemma isSubgradient_of_ge_hasFDerivAt {u ψ : Euc n → ℝ} {y : Euc n} {D : Euc n →L[ℝ] ℝ}
    (hle : ∀ x, ψ x ≤ u x) (heq : u y = ψ y) (hψ : HasFDerivAt ψ D y) :
    AnalysisBase.Convex.IsSubgradient u y ((InnerProductSpace.toDual ℝ (Euc n)).symm D) := by
  intro ε hε
  have h := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hψ).def hε
  filter_upwards [h] with h hh
  have h1 : ψ (y + h) ≤ u (y + h) := hle _
  have h2 : inner ℝ ((InnerProductSpace.toDual ℝ (Euc n)).symm D) h = D h :=
    InnerProductSpace.toDual_symm_apply
  rw [h2]
  have h3 := (neg_abs_le _).trans (by simpa [Real.norm_eq_abs] using hh)
  have h4 : -(ε * ‖h‖) ≤ ψ (y + h) - ψ y - D h := by
    have := (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hh)
    linarith
  linarith

/-- The action inequality for the curve `γ` perturbed by an affine multiple of `x - y`. -/
lemma action_perturbed_le (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) {γ : ℝ → Euc n} {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) {s₀ s₁ : ℝ} (h01 : s₀ < s₁) (has : a ≤ s₀) (hsb : s₁ ≤ b)
    (κ m : ℝ) (y x : Euc n) :
    u (γ s₁ + (κ * s₁ + m) • (x - y)) - u (γ s₀ + (κ * s₀ + m) • (x - y)) ≤
      perturbedAction L c γ (derivWithin γ (Icc a b)) (fun s => κ * s + m) κ y s₀ s₁ x := by
  set ξ : ℝ → Euc n := fun s => γ s + (κ * s + m) • (x - y) with hξ
  have hsub : Icc s₀ s₁ ⊆ Icc a b := Icc_subset_Icc has hsb
  have hξC : ContDiffOn ℝ 1 ξ (Icc s₀ s₁) := by
    refine (hγ.mono hsub).add ?_
    exact ((contDiff_const.mul contDiff_id).add contDiff_const).smul contDiff_const |>.contDiffOn
  have h := action_inequality_Icc hL hu h01.le hξC
  refine h.trans (le_of_eq ?_)
  unfold perturbedAction
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s : ℝ, s ≠ s₁ := by
    simpa using (Set.countable_singleton s₁).ae_notMem MeasureTheory.volume
  filter_upwards [hne] with s hs hmem
  rw [Set.uIoc_of_le h01.le] at hmem
  have hs1 : s < s₁ := lt_of_le_of_ne hmem.2 hs
  have hmem' : s ∈ Ioo a b := ⟨by linarith [hmem.1], by linarith⟩
  have hg : HasDerivAt γ (derivWithin γ (Icc a b) s) s := by
    have hd : DifferentiableAt ℝ γ s :=
      (hγ.contDiffAt (Icc_mem_nhds hmem'.1 hmem'.2)).differentiableAt one_ne_zero
    have := hd.hasDerivAt
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hmem'.1 hmem'.2)]
  have hlin : HasDerivAt (fun s : ℝ => (κ * s + m) • (x - y)) (κ • (x - y)) s := by
    have : HasDerivAt (fun s : ℝ => κ * s + m) κ s := by
      simpa using ((hasDerivAt_id s).const_mul κ).add_const m
    exact this.smul_const (x - y)
  have hξd : HasDerivAt ξ (derivWithin γ (Icc a b) s + κ • (x - y)) s := hg.add hlin
  have : derivWithin ξ (Icc s₀ s₁) s = derivWithin γ (Icc a b) s + κ • (x - y) :=
    hξd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h01 s ⟨hmem.1.le, hmem.2⟩)
  rw [this]

/-- **A subsolution is differentiable inside a calibrated curve** (the argument of Tran's proof of
Theorem 7.6, `chapter-weakkam.tex`, lines 236–280, for a subsolution): if `γ` is `C¹` on `[a, b]`
and `u` is calibrated along it, then `u` is differentiable at `γ(t)` for `a < t < b`. -/
theorem differentiableAt_of_calibrated (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c)
    {γ : ℝ → Euc n} {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hcal : ∀ a' ∈ Icc a b, ∀ b' ∈ Icc a b, a' ≤ b' →
      u (γ b') - u (γ a') = ∫ s in a'..b', (L (γ s) (derivWithin γ (Icc a b) s) + c)) :
    DifferentiableAt ℝ u (γ t) := by
  set y : Euc n := γ t with hy
  set g : ℝ → Euc n := derivWithin γ (Icc a b) with hg
  have hab : a < b := hat.trans htb
  have hgc : ContinuousOn g (Icc a b) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hγc : ContinuousOn γ (Icc a b) := hγ.continuousOn
  have hta : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have haa : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  -- the upper test function
  set κ₁ : ℝ := (t - a)⁻¹ with hκ₁
  set m₁ : ℝ := -a * (t - a)⁻¹ with hm₁
  set κ₂ : ℝ := -(b - t)⁻¹ with hκ₂
  set m₂ : ℝ := b * (b - t)⁻¹ with hm₂
  have hta' : t - a ≠ 0 := by linarith
  have hbt' : b - t ≠ 0 := by linarith
  have e1t : κ₁ * t + m₁ = 1 := by simp only [hκ₁, hm₁]; field_simp; ring
  have e1a : κ₁ * a + m₁ = 0 := by simp only [hκ₁, hm₁]; ring
  have e2t : κ₂ * t + m₂ = 1 := by simp only [hκ₂, hm₂]; field_simp; ring
  have e2b : κ₂ * b + m₂ = 0 := by simp only [hκ₂, hm₂]; field_simp; ring
  set φ : Euc n → ℝ := fun x =>
    u (γ a) + perturbedAction L c γ g (fun s => κ₁ * s + m₁) κ₁ y a t x with hφ
  set ψ : Euc n → ℝ := fun x =>
    u (γ b) - perturbedAction L c γ g (fun s => κ₂ * s + m₂) κ₂ y t b x with hψ
  have hup : ∀ x, u x ≤ φ x := by
    intro x
    have := action_perturbed_le hL hu hγ hat le_rfl htb.le κ₁ m₁ y x
    rw [e1t, e1a] at this
    simp only [one_smul, zero_smul, add_zero, hy, add_sub_cancel] at this
    simp only [hφ]
    linarith
  have hlow : ∀ x, ψ x ≤ u x := by
    intro x
    have := action_perturbed_le hL hu hγ htb hat.le le_rfl κ₂ m₂ y x
    rw [e2t, e2b] at this
    simp only [one_smul, zero_smul, add_zero, hy, add_sub_cancel] at this
    simp only [hψ]
    linarith
  have hφy : u y = φ y := by
    have := hcal a haa t hta hat.le
    simp only [hφ, perturbedAction, sub_self, smul_zero, add_zero]
    simp only [hg]
    linarith
  have hψy : u y = ψ y := by
    have := hcal t hta b hbb htb.le
    simp only [hψ, perturbedAction, sub_self, smul_zero, add_zero]
    simp only [hg]
    linarith
  obtain ⟨D₁, hD₁⟩ := exists_hasFDerivAt_perturbedAction (hL.contDiff.of_le (by norm_num)) c
    (P := γ) (Q := g) (lam := fun s => κ₁ * s + m₁) hat.le
    (hγc.mono (Icc_subset_Icc le_rfl htb.le)) (hgc.mono (Icc_subset_Icc le_rfl htb.le))
    (by fun_prop : Continuous fun s : ℝ => κ₁ * s + m₁).continuousOn κ₁ y y
  obtain ⟨D₂, hD₂⟩ := exists_hasFDerivAt_perturbedAction (hL.contDiff.of_le (by norm_num)) c
    (P := γ) (Q := g) (lam := fun s => κ₂ * s + m₂) htb.le
    (hγc.mono (Icc_subset_Icc hat.le le_rfl)) (hgc.mono (Icc_subset_Icc hat.le le_rfl))
    (by fun_prop : Continuous fun s : ℝ => κ₂ * s + m₂).continuousOn κ₂ y y
  have hsup := isSupergradient_of_le_hasFDerivAt hup hφy (hD₁.const_add (u (γ a)))
  have hsub := isSubgradient_of_ge_hasFDerivAt hlow hψy (hD₂.const_sub (u (γ b)))
  exact (frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt
    u y).mp ⟨⟨_, hsup⟩, ⟨_, hsub⟩⟩

/-- **The derivative of a subsolution is dominated by the Lagrangian**: if a Lipschitz periodic
subsolution `u` of `H(x, Du) = c` is differentiable at `y`, then `Du(y) · w ≤ L(y, w) + c` for all
`w` (the action inequality along the segment from `y` in the direction `w`). -/
lemma fderiv_le_of_subsolution (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) {y : Euc n}
    (hd : DifferentiableAt ℝ u y) (w : Euc n) :
    fderiv ℝ u y w ≤ L y w + c := by
  set f : ℝ → ℝ := fun s => L (y + s • w) w + c with hf
  have hfc : Continuous f := by
    have h1 : Continuous fun s : ℝ => (y + s • w, w) := by fun_prop
    exact (hL.continuous_L.comp h1).add continuous_const
  set Φ : ℝ → ℝ := fun h => (∫ s in (0 : ℝ)..h, f s) - (u (y + h • w) - u y) with hΦ
  have hΦ' : HasDerivAt Φ (f 0 - fderiv ℝ u y w) 0 := by
    have h1 : HasDerivAt (fun h => ∫ s in (0 : ℝ)..h, f s) (f 0) 0 :=
      (hfc.integral_hasStrictDerivAt 0 0).hasDerivAt
    have h2 : HasDerivAt (fun h : ℝ => u (y + h • w)) (fderiv ℝ u y w) 0 := by
      have h3 : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • w) := by
        simpa using hd.hasFDerivAt
      have hl : HasDerivAt (fun h : ℝ => y + h • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
      exact h3.comp_hasDerivAt 0 hl
    exact h1.sub (h2.sub_const _)
  have hnn : ∀ h : ℝ, 0 < h → 0 ≤ Φ h := by
    intro h hh
    have hC : ContDiffOn ℝ 1 (fun s : ℝ => y + s • w) (Icc 0 h) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    have := action_inequality_Icc hL hu hh.le hC
    have heq : ∫ s in (0 : ℝ)..h, (L (y + s • w) (derivWithin (fun s : ℝ => y + s • w) (Icc 0 h) s)
        + c) = ∫ s in (0 : ℝ)..h, f s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hh.le] at hs
      have hdw : HasDerivAt (fun s : ℝ => y + s • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add y
      have : derivWithin (fun s : ℝ => y + s • w) (Icc 0 h) s = w :=
        hdw.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hh s hs)
      simp only [this, hf]
    rw [heq] at this
    simp only [hΦ]
    simp only [zero_smul, add_zero] at this
    linarith
  have hslope := hasDerivAt_iff_tendsto_slope.mp hΦ'
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hlim : Tendsto (slope Φ 0) (𝓝[>] 0) (𝓝 (f 0 - fderiv ℝ u y w)) :=
    hslope.mono_left (nhdsWithin_mono _ (fun h hh => ne_of_gt hh))
  have hge : 0 ≤ f 0 - fderiv ℝ u y w := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [slope_def_field, hΦ0, sub_zero, sub_zero]
    exact div_nonneg (hnn h hh) hh.le
  have : f 0 = L y w + c := by simp [hf]
  linarith

/-- **The gradient of a subsolution inside a calibrated curve**: if `u` is differentiable at
`y = γ(t)` and calibrated along the `C¹` curve `γ` near `t`, then `Du(y) = D_vL(y, γ'(t))`. -/
theorem gradient_eq_DvL_of_calibrated (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c)
    {γ : ℝ → Euc n} {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hcal : ∀ a' ∈ Icc a b, ∀ b' ∈ Icc a b, a' ≤ b' →
      u (γ b') - u (γ a') =
        ∫ s in a'..b', (L (γ s) (derivWithin γ (Icc a b) s) + c))
    (hd : DifferentiableAt ℝ u (γ t)) :
    gradient u (γ t) = DvL L (γ t) (deriv γ t) := by
  set y : Euc n := γ t with hy
  set g : ℝ → Euc n := derivWithin γ (Icc a b) with hg
  have hab : a < b := hat.trans htb
  have hgc : ContinuousOn g (Icc a b) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hγc : ContinuousOn γ (Icc a b) := hγ.continuousOn
  have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
  have hdγ : DifferentiableAt ℝ γ t := (hγ.contDiffAt hnhds).differentiableAt one_ne_zero
  have hgt : g t = deriv γ t := derivWithin_of_mem_nhds hnhds
  have hγd : HasDerivAt γ (deriv γ t) t := hdγ.hasDerivAt
  -- the derivative of `u ∘ γ` at `t`
  set f : ℝ → ℝ := fun s => L (γ s) (g s) + c with hf
  have hfc : ContinuousOn f (Icc a b) := by
    have h1 : ContinuousOn (fun s => (γ s, g s)) (Icc a b) := hγc.prodMk hgc
    exact (hL.continuous_L.comp_continuousOn h1).add continuousOn_const
  have hta : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hG : HasDerivAt (fun s => ∫ r in a..s, f r) (f t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine (hfc.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hat.le]
      exact Icc_subset_Icc le_rfl htb.le
    · exact (hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨hat, htb⟩
    · exact hfc.continuousAt hnhds
  have hu_eq : ∀ᶠ s in 𝓝 t, u (γ s) = u (γ a) + ∫ r in a..s, f r := by
    filter_upwards [hnhds] with s hs
    have := hcal a ⟨le_rfl, hab.le⟩ s hs hs.1
    linarith
  have hcomp : HasDerivAt (fun s => u (γ s)) (f t) t :=
    (hG.const_add (u (γ a))).congr_of_eventuallyEq hu_eq
  have hcomp' : HasDerivAt (fun s => u (γ s)) (fderiv ℝ u y (deriv γ t)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t hγd
  have hv : fderiv ℝ u y (deriv γ t) = L y (deriv γ t) + c := by
    have := hcomp'.unique hcomp
    simp only [hf, hgt] at this
    exact this
  -- the first order condition
  have hmax : IsLocalMax (fun w => fderiv ℝ u y w - L y w) (deriv γ t) := by
    refine Filter.Eventually.of_forall fun w => ?_
    have := fderiv_le_of_subsolution hL hu hd w
    simp only
    linarith
  have hLd : DifferentiableAt ℝ (L y) (deriv γ t) :=
    ((hL.contDiff_right y).differentiable (by norm_num)) _
  have h0 := hmax.fderiv_eq_zero
  have h1 : fderiv ℝ (fun w => fderiv ℝ u y w - L y w) (deriv γ t) =
      fderiv ℝ u y - fderiv ℝ (L y) (deriv γ t) := by
    have h2 : HasFDerivAt (fun w => fderiv ℝ u y w - L y w)
        (fderiv ℝ u y - fderiv ℝ (L y) (deriv γ t)) (deriv γ t) :=
      (fderiv ℝ u y).hasFDerivAt.sub hLd.hasFDerivAt
    exact h2.fderiv
  rw [h1] at h0
  have h3 : fderiv ℝ u y = fderiv ℝ (L y) (deriv γ t) := sub_eq_zero.mp h0
  simp only [gradient, DvL, h3]

end PDEBase.Control

end
