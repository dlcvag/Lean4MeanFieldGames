/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceTime
import Papers.GomesRicciardi2026.DualityLayerEq
import Papers.GomesRicciardi2026.DualityLipschitz
import Papers.GomesRicciardi2026.DualityData
import Papers.GomesRicciardi2026.RelaxedExistenceBounds

/-!
# Integration by parts in time for the maximum of two `C¹` pairs (packet P16, 2316-2322)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`.

The paper takes `z^ε = u^ε ∨ v^ε`, the maximum of two smooth subsolutions, and writes (2318-2322)
`∫∫ (z^ε φ_t + H(x,∇z^ε) φ) = ∫∫ φ(-z^ε_t + H(x,∇z^ε)) + ∫ u_T φ(T)`. The function `z^ε` is
Lipschitz, not `C¹`: this is the tacit integration by parts, done here with Mathlib's integration by
parts for absolutely continuous functions.

* `selDt u v`, `selGrad u v`: the time derivative and the gradient of the selected function,
  `u` where `v < u` and `v` elsewhere (**new definitions**; the maximum `max(u,v)` has this
  derivative at every point where it is differentiable: `deriv_max_eq_selDt`).
* `max_time_ibp`: `∫∫ max(u,v) φ' = -∫∫ (selDt u v) φ + ∫ max(u,v)(T) φ(T) - ∫ max(u,v)(0) φ(0)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section MaxTime

/-- The maximum of two functions continuous on a set is continuous on it. -/
theorem continuousOn_max_real {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => max (f z) (g z)) s :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

variable {N : ℕ} {a b : Point N} {T : ℝ}

open scoped Classical in
/-- The time derivative of the selected function: that of `u` where `v < u`, that of `v`
elsewhere. -/
def selDt (u v : C1Cyl a b T) (z : SpaceTime N) : ℝ :=
  if v.val z < u.val z then u.dt z else v.dt z

open scoped Classical in
/-- The gradient of the selected function: that of `u` where `v < u`, that of `v` elsewhere. -/
def selGrad (u v : C1Cyl a b T) (z : SpaceTime N) : Point N :=
  if v.val z < u.val z then u.grad z else v.grad z

/-- **The derivative of a maximum** (the tacit step of 2318): at a point of the open cylinder where
`t ↦ max(u(t,x), v(t,x))` is differentiable, its derivative is the selected one. -/
theorem deriv_max_eq_selDt (u v : C1Cyl a b T) {t : ℝ} {x : Point N}
    (hz : (t, x) ∈ cylinder a b T)
    (hd : DifferentiableAt ℝ (fun s => max (u.val (s, x)) (v.val (s, x))) t) :
    deriv (fun s => max (u.val (s, x)) (v.val (s, x))) t = selDt u v (t, x) := by
  classical
  have hu := u.hasDerivAt_time hz
  have hv := v.hasDerivAt_time hz
  set fz : ℝ → ℝ := fun s => max (u.val (s, x)) (v.val (s, x)) with hfz
  unfold selDt
  rcases lt_trichotomy (v.val (t, x)) (u.val (t, x)) with h | h | h
  · rw [ite_eq_left h]
    have hev : ∀ᶠ s in 𝓝 t, v.val (s, x) < u.val (s, x) :=
      (hv.continuousAt.eventually_lt hu.continuousAt h)
    have heq : fz =ᶠ[𝓝 t] fun s => u.val (s, x) := by
      filter_upwards [hev] with s hs
      simp only [hfz, max_eq_left hs.le]
    rw [heq.deriv_eq]
    exact hu.deriv
  · rw [ite_eq_right (by rw [h]; exact lt_irrefl _)]
    -- `fz - v ≥ 0` has a minimum at `t`
    have hmin : IsLocalMin (fun s => fz s - v.val (s, x)) t := by
      refine Filter.Eventually.of_forall fun s => ?_
      have : fz t - v.val (t, x) = 0 := by
        simp only [hfz, h, max_self, sub_self]
      simp only [this]
      have : v.val (s, x) ≤ fz s := le_max_right _ _
      linarith
    have := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub hv)
    have h2 : deriv fz t = v.dt (t, x) := by linarith
    exact h2
  · rw [ite_eq_right (not_lt.2 h.le)]
    have hev : ∀ᶠ s in 𝓝 t, u.val (s, x) < v.val (s, x) :=
      (hu.continuousAt.eventually_lt hv.continuousAt h)
    have heq : fz =ᶠ[𝓝 t] fun s => v.val (s, x) := by
      filter_upwards [hev] with s hs
      simp only [hfz, max_eq_right hs.le]
    rw [heq.deriv_eq]
    exact hv.deriv

/-- **The fundamental theorem of calculus along a vertical line for the maximum**: for `x ∈ Ω` and
`g` of class `C¹` in time,
`∫₀ᵀ (selDt(t,x) g + max(u,v)(t,x) g') dt = max(u,v)(T,x) g(T) - max(u,v)(0,x) g(0)`. -/
theorem max_ftc_slice (hT : 0 < T) (hab : ∀ i, a i < b i) (u v : C1Cyl a b T) {g dg : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (dg t) t) (hdg : Continuous dg) {x : Point N} (hx : x ∈ boxOpen a b) :
    ∫ t in Ioo 0 T, (selDt u v (t, x) * g t + max (u.val (t, x)) (v.val (t, x)) * dg t) =
      max (u.val (T, x)) (v.val (T, x)) * g T - max (u.val (0, x)) (v.val (0, x)) * g 0 := by
  classical
  have hxc : x ∈ Icc a b := by rw [← boxClosed_eq_Icc]; exact boxOpen_subset a b hx
  obtain ⟨Ku, hKu⟩ := u.lipschitzOn hT hab
  obtain ⟨Kv, hKv⟩ := v.lipschitzOn hT hab
  set fz : ℝ → ℝ := fun s => max (u.val (s, x)) (v.val (s, x)) with hfz
  have hmem : ∀ s ∈ Icc (0 : ℝ) T, ((s, x) : SpaceTime N) ∈ closedCylinder a b T := fun s hs => by
    rw [closedCylinder_eq_Icc_gen]; exact ⟨hs, hxc⟩
  have hdist : ∀ s t : ℝ, dist ((s, x) : SpaceTime N) (t, x) = dist s t := fun s t => by
    simp [Prod.dist_eq]
  -- `fz` is Lipschitz on `[0,T]`
  have hLip : LipschitzOnWith (max Ku Kv) fz (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have h1 := hKu.dist_le_mul _ (hmem s hs) _ (hmem t ht)
    have h2 := hKv.dist_le_mul _ (hmem s hs) _ (hmem t ht)
    rw [hdist] at h1 h2
    have h3 : dist (fz s) (fz t) ≤ max (dist (u.val (s, x)) (u.val (t, x)))
        (dist (v.val (s, x)) (v.val (t, x))) := by
      simp only [Real.dist_eq, hfz]
      exact abs_max_sub_max_le_max _ _ _ _
    refine h3.trans (max_le ?_ ?_)
    · refine h1.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact_mod_cast le_max_left Ku Kv
    · refine h2.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact_mod_cast le_max_right Ku Kv
  have hfzAC : AbsolutelyContinuousOnInterval fz 0 T := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := max Ku Kv) ?_
    rwa [Set.uIcc_of_le hT.le]
  have hg1 : ContDiff ℝ 1 g := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hg t).differentiableAt, ?_⟩
    have : deriv g = dg := funext fun t => (hg t).deriv
    rw [this]; exact hdg
  have hgAC : AbsolutelyContinuousOnInterval g 0 T :=
    hg1.contDiffOn.absolutelyContinuousOnInterval
  have hFTC := hfzAC.integral_deriv_mul_eq_sub hgAC
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  have hcongr : ∫ t in (0 : ℝ)..T, (selDt u v (t, x) * g t + fz t * dg t) =
      ∫ t in (0 : ℝ)..T, (deriv fz t * g t + fz t * deriv g t) := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIcc (0 : ℝ) T → DifferentiableAt ℝ fz t :=
      hfzAC.ae_differentiableAt
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T :=
      (Set.countable_singleton T).ae_notMem volume
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae hne,
      ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3
    have ht : t ∈ Ioo 0 T := ⟨h3.1, lt_of_le_of_ne h3.2 h2⟩
    have hd := h1 (by rw [Set.uIcc_of_le hT.le]; exact Ioc_subset_Icc_self h3)
    rw [deriv_max_eq_selDt u v (t := t) (x := x) ⟨ht, hx⟩ hd, (hg t).deriv]
  rw [hcongr]
  exact hFTC

/-- `selDt u v · φ` is integrable on the cylinder (product form). -/
theorem integrable_selDt_mul_prod (u v : C1Cyl a b T) {φ : SpaceTime N → ℝ} (hφ : Continuous φ) :
    Integrable (fun z => selDt u v z * φ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
  classical
  have iu : Integrable (fun z => u.dt z * φ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    AnalysisBase.Domains.integrable_slab_of_continuousOn a b (s := 0) (t := T)
      (u.continuousOn_dt_Icc.mul hφ.continuousOn)
  have iv : Integrable (fun z => v.dt z * φ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    AnalysisBase.Domains.integrable_slab_of_continuousOn a b (s := 0) (t := T)
      (v.continuousOn_dt_Icc.mul hφ.continuousOn)
  have hmeasS : AEStronglyMeasurable (fun z => selDt u v z * φ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    have h1 : AEStronglyMeasurable (fun z => u.dt z * φ z)
        ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := iu.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z => v.dt z * φ z)
        ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := iv.aestronglyMeasurable
    have hset : MeasurableSet {z : SpaceTime N | v.val z < u.val z} :=
      measurableSet_lt v.measurable_val u.measurable_val
    have := (h1.indicator hset).add (h2.indicator hset.compl)
    refine this.congr (Eventually.of_forall fun z => ?_)
    by_cases hz : v.val z < u.val z <;> simp [selDt, hz, Set.indicator]
  refine Integrable.mono' (iu.abs.add iv.abs) hmeasS (Eventually.of_forall fun z => ?_)
  by_cases hz : v.val z < u.val z
  · simp only [selDt, hz, ite_true, Real.norm_eq_abs, Pi.add_apply]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · simp only [selDt, hz, ite_false, Real.norm_eq_abs, Pi.add_apply]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- `selDt u v · φ` is integrable on the cylinder. -/
theorem integrable_selDt_mul (u v : C1Cyl a b T) {φ : SpaceTime N → ℝ} (hφ : Continuous φ) :
    Integrable (fun z => selDt u v z * φ z) (cylMeasure a b T) := by
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  rw [hcm]; exact integrable_selDt_mul_prod u v hφ

/-- **Integration by parts in time for the maximum of two `C¹` pairs** (the tacit step of
2318-2322):
for a test `φ` of class `C^{1,0}`,
`∫∫ max(u,v) φ' = -∫∫ (selDt u v) φ + ∫ max(u,v)(T) φ(T) - ∫ max(u,v)(0) φ(0)`. -/
theorem max_time_ibp (hT : 0 < T) (hab : ∀ i, a i < b i) (u v : C1Cyl a b T)
    {φ dφ : SpaceTime N → ℝ} (hφ : Continuous φ) (hdφ : Continuous dφ)
    (hder : ∀ t x, HasDerivAt (fun s => φ (s, x)) (dφ (t, x)) t) :
    ∫ z, max (u.val z) (v.val z) * dφ z ∂(cylMeasure a b T) =
      -(∫ z, selDt u v z * φ z ∂(cylMeasure a b T)) +
        (∫ x, max (u.val (T, x)) (v.val (T, x)) * φ (T, x) ∂(boxMeasure a b)) -
        ∫ x, max (u.val (0, x)) (v.val (0, x)) * φ (0, x) ∂(boxMeasure a b) := by
  classical
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  have hcmax : ContinuousOn (fun z => max (u.val z) (v.val z)) (Icc 0 T ×ˢ Icc a b) :=
    continuousOn_max_real u.continuousOn_val_Icc v.continuousOn_val_Icc
  have i1 : Integrable (fun z => max (u.val z) (v.val z) * dφ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    AnalysisBase.Domains.integrable_slab_of_continuousOn a b (s := 0) (t := T)
      (hcmax.mul hdφ.continuousOn)
  have i2 : Integrable (fun z => selDt u v z * φ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    integrable_selDt_mul_prod u v hφ
  have hsum : ∫ z, (selDt u v z * φ z + max (u.val z) (v.val z) * dφ z)
      ∂((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) =
      ∫ x, (max (u.val (T, x)) (v.val (T, x)) * φ (T, x) -
        max (u.val (0, x)) (v.val (0, x)) * φ (0, x)) ∂(boxMeasure a b) := by
    have i3 : Integrable (fun z => selDt u v z * φ z + max (u.val z) (v.val z) * dφ z)
        ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := i2.add i1
    rw [integral_prod_symm _ i3]
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    have hct : Continuous fun t : ℝ => dφ (t, x) := hdφ.comp (continuous_id.prodMk continuous_const)
    exact max_ftc_slice hT hab u v (g := fun t => φ (t, x)) (dg := fun t => dφ (t, x))
      (fun t => hder t x) hct hx
  rw [integral_add i2 i1] at hsum
  have hT0 : Integrable (fun x => max (u.val (T, x)) (v.val (T, x)) * φ (T, x)) (boxMeasure a b) :=
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      ((hcmax.comp (Continuous.prodMk_right T).continuousOn
        (fun x hx => ⟨⟨hT.le, le_rfl⟩, hx⟩)).mul (hφ.comp (Continuous.prodMk_right T)).continuousOn)
  have hT1 : Integrable (fun x => max (u.val (0, x)) (v.val (0, x)) * φ (0, x)) (boxMeasure a b) :=
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      ((hcmax.comp (Continuous.prodMk_right 0).continuousOn
        (fun x hx => ⟨⟨le_rfl, hT.le⟩, hx⟩)).mul (hφ.comp (Continuous.prodMk_right 0)).continuousOn)
  rw [integral_sub hT0 hT1, ← hcm] at hsum
  linarith

end MaxTime

end GomesRicciardiChallenge
end
