/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLayerAssemble
import Papers.GomesRicciardi2026.RelaxedClass
import AnalysisBase.BoundedVariation.BoxBVDefs
import AnalysisBase.Domains.BoxPartialDerivative

/-!
# Smooth admissible functions of `var1` are in `𝒦` with the same value (packet P5, step 4)

Record: `docs/proposals/GR-RELAX-1.md`. The paper (1332–1337, and the first
line of the proof of `thm:duality`) says that `var3` is a relaxation of `var1`: a function `v ∈ 𝓘`
of
class `C¹(Q̄_T)` with `v(T) = u_T` gives the pair `(v, α)`, `α = -v_t + H(x,∇v)`, of `𝒦`, and
`𝒦(v,α) = 𝓘(v)`. The paper does not prove it (it is "clear"); here it is proved.

* `C1Cyl.green_time`, `C1Cyl.green_space`: the two Green identities of `IsAnisoBV` for a `C¹` pair
  (continuous up to the boundary, differentiable in the open cylinder), by the fundamental theorem
  of calculus in one variable and Fubini (no global `C¹` extension is needed);
* `C1Cyl.isAnisoBV`: a `C¹` pair is in the BV class, with the classical gradient, the time measure
  `v_t dz`, and the values as traces;
* `C1Cyl.time_ibp_general`: integration by parts in time against a test continuous with continuous
  time derivative (the class `C^{1,0}`);
* `relaxedDataOfC1`, `C1Cyl.relaxedAdmissible`: the pair `(v, -v_t + H(x,∇v))` is in `𝒦`
  (`Hypothesis` supplies the growth of `H` that makes `H(x,∇v)` bounded);
* `relaxedK_relaxedDataOfC1`: `𝒦(v,α) = 𝓘(v)` by `rfl`-level unfolding;
* `relaxedValue_le_primalValue`: `inf 𝒦 ≤ inf 𝓘`, the easy half of `FinalDuality` (1337).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

theorem boxClosed_eq_Icc (a b : Point N) : boxClosed a b = Icc a b := by
  unfold boxClosed; exact Set.pi_univ_Icc a b

theorem closedCylinder_eq_Icc_gen (a b : Point N) (T : ℝ) :
    closedCylinder a b T = Icc 0 T ×ˢ Icc a b := by
  unfold closedCylinder; rw [boxClosed_eq_Icc]

theorem C1Cyl.continuousOn_val_Icc (v : C1Cyl a b T) :
    ContinuousOn v.val (Icc 0 T ×ˢ Icc a b) := by
  have := v.continuousOn_val; rwa [closedCylinder_eq_Icc_gen] at this

theorem C1Cyl.continuousOn_der_Icc (v : C1Cyl a b T) (y : SpaceTime N) :
    ContinuousOn (fun z => v.der z y) (Icc 0 T ×ˢ Icc a b) := by
  have := v.continuousOn_der_apply y; rwa [closedCylinder_eq_Icc_gen] at this

theorem C1Cyl.continuousOn_dt_Icc (v : C1Cyl a b T) :
    ContinuousOn v.dt (Icc 0 T ×ˢ Icc a b) := v.continuousOn_der_Icc (1, 0)

theorem C1Cyl.continuousOn_grad_Icc (v : C1Cyl a b T) (i : Fin N) :
    ContinuousOn (fun z => v.grad z i) (Icc 0 T ×ˢ Icc a b) :=
  v.continuousOn_der_Icc (0, Pi.single i 1)

/-! ### Integration by parts in time -/

/-- **Integration by parts in time on the cylinder** for a `C¹` pair `v` and a test `φ` that is
continuous with continuous time derivative `dφ` (the class `C^{1,0}`, no regularity in space):
`∫∫ v dφ = -∫∫ v_t φ + ∫ v(T)φ(T) - ∫ v(0)φ(0)`. -/
theorem C1Cyl.time_ibp_general (hT : 0 < T) (v : C1Cyl a b T) {φ dφ : SpaceTime N → ℝ}
    (hφ : Continuous φ) (hdφ : Continuous dφ)
    (hder : ∀ t x, HasDerivAt (fun s => φ (s, x)) (dφ (t, x)) t) :
    ∫ z, v.val z * dφ z ∂(cylMeasure a b T) =
      -(∫ z, v.dt z * φ z ∂(cylMeasure a b T)) + (∫ x, v.val (T, x) * φ (T, x) ∂(boxMeasure a b))
        - ∫ x, v.val (0, x) * φ (0, x) ∂(boxMeasure a b) := by
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  have hc1 : ContinuousOn (fun z => v.val z * dφ z) (Icc 0 T ×ˢ Icc a b) :=
    v.continuousOn_val_Icc.mul hdφ.continuousOn
  have hc2 : ContinuousOn (fun z => v.dt z * φ z) (Icc 0 T ×ˢ Icc a b) :=
    v.continuousOn_dt_Icc.mul hφ.continuousOn
  have i1 : Integrable (fun z => v.val z * dφ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    AnalysisBase.Domains.integrable_slab_of_continuousOn a b (s := 0) (t := T) hc1
  have i2 : Integrable (fun z => v.dt z * φ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    AnalysisBase.Domains.integrable_slab_of_continuousOn a b (s := 0) (t := T) hc2
  have hsum : ∫ z, (v.dt z * φ z + v.val z * dφ z)
      ∂((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) =
      ∫ x, (v.val (T, x) * φ (T, x) - v.val (0, x) * φ (0, x)) ∂(boxMeasure a b) := by
    have i3 : Integrable (fun z => v.dt z * φ z + v.val z * dφ z)
        ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := i2.add i1
    rw [integral_prod_symm _ i3]
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    have hxc : x ∈ Icc a b := by rw [← boxClosed_eq_Icc]; exact boxOpen_subset a b hx
    have hct : Continuous fun t : ℝ => ((t, x) : SpaceTime N) :=
      continuous_id.prodMk continuous_const
    have hmem : ∀ t ∈ Icc (0 : ℝ) T, ((t, x) : SpaceTime N) ∈ Icc 0 T ×ˢ Icc a b :=
      fun t ht => ⟨ht, hxc⟩
    have hF : ContinuousOn (fun t => v.val (t, x) * φ (t, x)) (Icc 0 T) :=
      (v.continuousOn_val_Icc.comp hct.continuousOn hmem).mul
        (hφ.comp hct).continuousOn
    have hf' : ContinuousOn (fun t => v.dt (t, x) * φ (t, x) + v.val (t, x) * dφ (t, x))
        (Icc 0 T) :=
      ((v.continuousOn_dt_Icc.comp hct.continuousOn hmem).mul (hφ.comp hct).continuousOn).add
        ((v.continuousOn_val_Icc.comp hct.continuousOn hmem).mul (hdφ.comp hct).continuousOn)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF
      (fun t ht => (v.hasDerivAt_time ⟨ht, hx⟩).mul (hder t x))
      (hf'.intervalIntegrable_of_Icc hT.le)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    exact hFTC
  have e : (∫ z, (v.dt z * φ z + v.val z * dφ z)
      ∂((volume.restrict (Ioo 0 T)).prod (boxMeasure a b))) =
      (∫ z, v.dt z * φ z ∂((volume.restrict (Ioo 0 T)).prod (boxMeasure a b))) +
        ∫ z, v.val z * dφ z ∂((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    integral_add i2 i1
  rw [e] at hsum
  have hT0 : Integrable (fun x => v.val (T, x) * φ (T, x)) (boxMeasure a b) :=
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      ((v.continuousOn_val_Icc.comp (Continuous.prodMk_right T).continuousOn
        (fun x hx => ⟨⟨hT.le, le_rfl⟩, hx⟩)).mul (hφ.comp (Continuous.prodMk_right T)).continuousOn)
  have hT1 : Integrable (fun x => v.val (0, x) * φ (0, x)) (boxMeasure a b) :=
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      ((v.continuousOn_val_Icc.comp (Continuous.prodMk_right 0).continuousOn
        (fun x hx => ⟨⟨le_rfl, hT.le⟩, hx⟩)).mul (hφ.comp (Continuous.prodMk_right 0)).continuousOn)
  rw [integral_sub hT0 hT1, ← hcm] at hsum
  linarith

/-- The Green identity in time of `IsAnisoBV` for a `C¹` pair, with `τ = v_t dz`. -/
theorem C1Cyl.green_time (hT : 0 < T) (v : C1Cyl a b T) {φ : SpaceTime N → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∫ z, v.val z * fderiv ℝ φ z (1, 0) ∂(cylMeasure a b T) =
      -(integralSigned ((cylMeasure a b T).withDensityᵥ v.dt) φ) +
        (∫ x, v.val (T, x) * φ (T, x) ∂(boxMeasure a b))
        - ∫ x, v.val (0, x) * φ (0, x) ∂(boxMeasure a b) := by
  have hdt : Continuous fun z : SpaceTime N => fderiv ℝ φ z (1, 0) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := v.time_ibp_general hT hφ.continuous hdt (fun t x => by
    have h := (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h)
  have hτ : ∀ A : Set (SpaceTime N), MeasurableSet A → Disjoint A (cylinder a b T) →
      ((cylMeasure a b T).withDensityᵥ v.dt) A = 0 := by
    intro A hA hAd
    have hint : Integrable v.dt (cylMeasure a b T) :=
      AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
        v.continuousOn_dt_Icc
    rw [withDensityᵥ_apply hint hA, Measure.restrict_restrict hA,
      Set.disjoint_iff_inter_eq_empty.mp hAd]
    simp
  rw [integralSigned_eq_integral _ hτ hφ.continuous, h]
  have hint : Integrable v.dt (cylMeasure a b T) :=
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      v.continuousOn_dt_Icc
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b))
    |>.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have e : ∫ᵛ z, φ z ∂•((cylMeasure a b T).withDensityᵥ v.dt) =
      ∫ z, φ z * v.dt z ∂(cylMeasure a b T) := by
    refine AnalysisBase.BoundedVariation.boxBV_integral_withDensityᵥ_bounded hint
      hφ.continuous.aestronglyMeasurable (C := C) ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact hC z (AnalysisBase.BoundedVariation.boxBV_cylinder_subset_Icc a b T hz)
  have e' : ∫ᵛ z, φ z ∂•((cylMeasure a b T).withDensityᵥ v.dt) =
      ∫ z, v.dt z * φ z ∂(cylMeasure a b T) := by
    rw [e]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm (φ z) (v.dt z))
  rw [e']

/-! ### Integration by parts in space -/

section Space

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ}

theorem hasDerivAt_slice {f : SpaceTime (n + 1) → ℝ} {f' : SpaceTime (n + 1) →L[ℝ] ℝ} {t : ℝ}
    (i : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ) (h : HasFDerivAt f f' (t, i.insertNth s y)) :
    HasDerivAt (fun s' => f (t, i.insertNth s' y)) (f' (0, Pi.single i 1)) s := by
  have hu : HasDerivAt (fun s' : ℝ =>
      ((t, Function.update (i.insertNth s y : Point (n + 1)) i s') : SpaceTime (n + 1)))
      (0, Pi.single i 1) s := by
    have := (hasDerivAt_const s t).prodMk
      (hasDerivAt_update (i.insertNth s y : Point (n + 1)) i s)
    simpa using this
  have hl : HasFDerivAt f f'
      ((fun s' : ℝ => ((t, Function.update (i.insertNth s y : Point (n + 1)) i s')
        : SpaceTime (n + 1))) s) := by
    simp only [Fin.update_insertNth]; exact h
  have := hl.comp_hasDerivAt s hu
  have e : (fun s' => f (t, i.insertNth s' y)) = f ∘ (fun s' : ℝ =>
      ((t, Function.update (i.insertNth s y : Point (n + 1)) i s') : SpaceTime (n + 1))) :=
    funext fun s' => by simp [Fin.update_insertNth]
  rw [e]; exact this

/-- The Green identity in space of `IsAnisoBV` for a `C¹` pair, with `g = ∇v`, `uLat = v`. -/
theorem C1Cyl.green_space (hab : ∀ i, a i < b i) (hT : 0 < T) (v : C1Cyl a b T)
    {φ : SpaceTime (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
    ∫ z, (v.val z * fderiv ℝ φ z (0, Pi.single i 1) + v.grad z i * φ z) ∂(cylMeasure a b T) =
      (∫ z, v.val z * φ z ∂(lateralFaceMeasure a b T i true))
        - ∫ z, v.val z * φ z ∂(lateralFaceMeasure a b T i false) := by
  have hle : a ≤ b := fun k => (hab k).le
  have hcm : cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  have hdφ : Continuous fun z : SpaceTime (n + 1) => fderiv ℝ φ z (0, Pi.single i 1) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcD : ContinuousOn (fun z => v.val z * fderiv ℝ φ z (0, Pi.single i 1) +
      v.grad z i * φ z) (Icc 0 T ×ˢ Icc a b) :=
    (v.continuousOn_val_Icc.mul hdφ.continuousOn).add
      ((v.continuousOn_grad_Icc i).mul hφ.continuous.continuousOn)
  have hcF : ContinuousOn (fun z => v.val z * φ z) (Icc 0 T ×ˢ Icc a b) :=
    v.continuousOn_val_Icc.mul hφ.continuous.continuousOn
  have hint : Integrable (fun z => v.val z * fderiv ℝ φ z (0, Pi.single i 1) + v.grad z i * φ z)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) :=
    AnalysisBase.Domains.integrable_slab_of_continuousOn a b (s := 0) (t := T) hcD
  have eb := AnalysisBase.Domains.integral_boxLateralFaceMeasure a b T hle i true hcF
  have ea := AnalysisBase.Domains.integral_boxLateralFaceMeasure a b T hle i false hcF
  change ∫ z, _ ∂(cylMeasure a b T) = (∫ z, _ ∂(AnalysisBase.Domains.boxLateralFaceMeasure a b T
    i true)) - ∫ z, _ ∂(AnalysisBase.Domains.boxLateralFaceMeasure a b T i false)
  rw [eb, ea, hcm, integral_prod _ hint]
  have hfb := (AnalysisBase.Domains.integrable_lateralFace_of_continuousOn a b T hle i true
    hcF).integral_prod_left
  have hfa := (AnalysisBase.Domains.integrable_lateralFace_of_continuousOn a b T hle i false
    hcF).integral_prod_left
  rw [← integral_sub hfb hfa]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have hct : Continuous fun x : Point (n + 1) => ((t, x) : SpaceTime (n + 1)) :=
    continuous_const.prodMk continuous_id
  have hmem : ∀ x ∈ Icc a b, ((t, x) : SpaceTime (n + 1)) ∈ Icc 0 T ×ˢ Icc a b :=
    fun x hx => ⟨Ioo_subset_Icc_self ht, hx⟩
  refine (AnalysisBase.Domains.integral_boxMeasure_eq_Icc a b _).trans ?_
  rw [AnalysisBase.Domains.integral_faceMeasure, AnalysisBase.Domains.integral_faceMeasure]
  exact AnalysisBase.Domains.integral_Icc_partial hle i (hcF.comp hct.continuousOn hmem)
    (hcD.comp hct.continuousOn hmem) (fun y hy s hs => by
      have hx : (i.insertNth s y : Point (n + 1)) ∈ boxOpen a b := insertNth_mem_boxOpen i hy hs
      have hz : ((t, i.insertNth s y) : SpaceTime (n + 1)) ∈ cylinder a b T := ⟨ht, hx⟩
      have h1 := hasDerivAt_slice (f := v.val) i s y (v.hasFDerivAt_val hz)
      have h2 := hasDerivAt_slice (f := φ) i s y
        (hφ.differentiable one_ne_zero (t, i.insertNth s y)).hasFDerivAt
      have := h1.mul h2
      refine this.congr_deriv ?_
      (try simp only [C1Cyl.grad])
      ring)

end Space

section Smooth

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C : ℝ}

theorem withDensityᵥ_carried {v : SpaceTime (n + 1) → ℝ}
    (hint : Integrable v (cylMeasure a b T)) :
    ∀ A : Set (SpaceTime (n + 1)), MeasurableSet A → Disjoint A (cylinder a b T) →
      ((cylMeasure a b T).withDensityᵥ v) A = 0 := by
  intro A hA hAd
  rw [withDensityᵥ_apply hint hA, Measure.restrict_restrict hA,
    Set.disjoint_iff_inter_eq_empty.mp hAd]
  simp

/-- **A `C¹` pair is in the BV class**, with `g = ∇v`, `τ = v_t dz` on the cylinder, and the values
of `v` as the three traces. -/
theorem C1Cyl.isAnisoBV (hab : ∀ i, a i < b i) (hT : 0 < T) (v : C1Cyl a b T) :
    IsAnisoBV a b T v.val v.grad ((cylMeasure a b T).withDensityᵥ v.dt)
      (fun x => v.val (0, x)) (fun x => v.val (T, x)) v.val := by
  have hcyl : ∀ {f : SpaceTime (n + 1) → ℝ}, ContinuousOn f (Icc 0 T ×ˢ Icc a b) →
      Integrable f (cylMeasure a b T) := fun hf =>
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T hf
  have hdt : Integrable v.dt (cylMeasure a b T) := hcyl v.continuousOn_dt_Icc
  refine ⟨hcyl v.continuousOn_val_Icc, fun i => hcyl (v.continuousOn_grad_Icc i),
    withDensityᵥ_carried hdt, ?_, ?_,
    AnalysisBase.BoundedVariation.boxBV_integrable_lateral_of_continuousOn hab
      v.continuousOn_val_Icc, ?_, ?_⟩
  · exact AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      (v.continuousOn_val_Icc.comp (Continuous.prodMk_right 0).continuousOn
        (fun x hx => ⟨⟨le_rfl, hT.le⟩, hx⟩))
  · exact AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      (v.continuousOn_val_Icc.comp (Continuous.prodMk_right T).continuousOn
        (fun x hx => ⟨⟨hT.le, le_rfl⟩, hx⟩))
  · intro φ
    exact v.green_time hT φ.smooth
  · intro φ i
    exact v.green_space hab hT φ.smooth i

/-- The pair `(v, α)` of `𝒦` attached to a `C¹` function: `α = -v_t + H(x,∇v)`, with the classical
data as witnesses. -/
def relaxedDataOfC1 (H : Point (n + 1) → Point (n + 1) → ℝ) (v : C1Cyl a b T) :
    RelaxedData (n + 1) where
  v := v.val
  α := fun z => -(v.dt z) + H z.2 (v.grad z)
  g := v.grad
  τ := (cylMeasure a b T).withDensityᵥ v.dt
  u0 := fun x => v.val (0, x)
  uEnd := fun x => v.val (T, x)
  uLat := v.val

/-- `|∇v|` is bounded for a `C¹` pair. -/
theorem C1Cyl.vnorm_grad_le (v : C1Cyl a b T) (z : SpaceTime (n + 1)) :
    vnorm (v.grad z) ≤ Real.sqrt ((n + 1 : ℕ) * (‖v‖ * ‖v‖)) := by
  unfold vnorm
  refine Real.sqrt_le_sqrt ?_
  have : ∀ i : Fin (n + 1), v.grad z i * v.grad z i ≤ ‖v‖ * ‖v‖ := fun i => by
    have := v.abs_grad_le z i
    nlinarith [abs_nonneg (v.grad z i), sq_abs (v.grad z i)]
  calc v.grad z ⬝ v.grad z = ∑ i, v.grad z i * v.grad z i := rfl
    _ ≤ ∑ _i : Fin (n + 1), ‖v‖ * ‖v‖ := Finset.sum_le_sum fun i _ => this i
    _ = ((n + 1 : ℕ) : ℝ) * (‖v‖ * ‖v‖) := by simp

/-- `H(x,∇v)` is bounded on the open cylinder (growth `item2`). -/
theorem C1Cyl.H_grad_bound {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)}
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (v : C1Cyl a b T) :
    ∃ B : ℝ, ∀ z ∈ cylinder a b T, |H z.2 (v.grad z)| ≤ B := by
  set R : ℝ := Real.sqrt ((n + 1 : ℕ) * (‖v‖ * ‖v‖)) with hR
  refine ⟨C * (R ^ r + 1) + C, fun z hz => ?_⟩
  obtain ⟨hlo, hup⟩ := hp.H_growth z.2 hz.2 (v.grad z)
  have hC := hp.C_pos
  have h0 : 0 ≤ vnorm (v.grad z) ^ r :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hv : vnorm (v.grad z) ^ r ≤ R ^ r :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (v.vnorm_grad_le z) (by linarith [hp.r_gt])
  have hlo' : -C ≤ H z.2 (v.grad z) := by
    have : 0 ≤ C⁻¹ * vnorm (v.grad z) ^ r := mul_nonneg (inv_nonneg.mpr hC.le) h0
    linarith
  have hup' : H z.2 (v.grad z) ≤ C * (R ^ r + 1) := by
    calc H z.2 (v.grad z) ≤ C * (vnorm (v.grad z) ^ r + 1) := hup
      _ ≤ C * (R ^ r + 1) := by gcongr
  have hR0 : 0 ≤ C * (R ^ r + 1) := by
    have : 0 ≤ R ^ r := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    positivity
  rw [abs_le]
  constructor <;> linarith

theorem C1Cyl.aestronglyMeasurable_H_grad
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (v : C1Cyl a b T) :
    AEStronglyMeasurable (fun z : SpaceTime (n + 1) => H z.2 (v.grad z)) (cylMeasure a b T) := by
  have hg : ContinuousOn (fun z : SpaceTime (n + 1) => v.grad z) (cylinder a b T) := by
    refine continuousOn_pi.mpr fun i => ?_
    exact (v.continuousOn_der_apply (0, Pi.single i 1)).mono (cylinder_subset_closedCylinder a b T)
  have hc : ContinuousOn (fun z : SpaceTime (n + 1) => H z.2 (v.grad z)) (cylinder a b T) :=
    hp.H_continuous.comp (continuous_snd.continuousOn.prodMk hg) (fun z hz => ⟨hz.2, mem_univ _⟩)
  exact hc.aestronglyMeasurable (measurableSet_cylinder a b T)

/-- **A `C¹` function with `v(T) = u_T` is in `𝒦`** with `α = -v_t + H(x,∇v)`. -/
theorem C1Cyl.relaxedAdmissible (hp : Hypothesis a b T H Hp f m0 j uT q r C) (v : C1Cyl a b T)
    (hv : v ∈ termSet a b T uT) :
    (relaxedDataOfC1 H v).IsAdmissible a b T H uT q r := by
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  obtain ⟨B, hB⟩ := v.H_grad_bound hp
  have hHm := v.aestronglyMeasurable_H_grad hp
  have hae : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_cylinder a b T)
  have hHint : Integrable (fun z => H z.2 (v.grad z)) (cylMeasure a b T) :=
    Integrable.of_bound hHm B (hae.mono fun z hz => by simpa [Real.norm_eq_abs] using hB z hz)
  have hdt : Integrable v.dt (cylMeasure a b T) :=
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      v.continuousOn_dt_Icc
  have hdtm : AEStronglyMeasurable v.dt (cylMeasure a b T) := hdt.aestronglyMeasurable
  refine ⟨v.isAnisoBV hab hT, ?_, ?_, ?_, ?_⟩
  · refine MemLp.of_bound (hdtm.neg.add hHm) (‖v‖ + B) ?_
    filter_upwards [hae] with z hz
    simp only [relaxedDataOfC1, Real.norm_eq_abs]
    calc |-(v.dt z) + H z.2 (v.grad z)| ≤ |-(v.dt z)| + |H z.2 (v.grad z)| := abs_add_le _ _
      _ ≤ ‖v‖ + B := by
        rw [abs_neg]; exact add_le_add (v.abs_dt_le z) (hB z hz)
  · intro i
    exact MemLp.of_bound (AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn
      a b T (v.continuousOn_grad_Icc i)).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun z => by
        simpa [relaxedDataOfC1, Real.norm_eq_abs] using v.abs_grad_le z i)
  · intro φ hφ0
    obtain ⟨δ, hδ, hφδ⟩ := φ.vanishes_near_zero
    obtain ⟨Cφ, hCφ⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b))
      |>.exists_bound_of_continuousOn φ.continuous.continuousOn
    have hHφ : Integrable (fun z => H z.2 (v.grad z) * φ.toFun z) (cylMeasure a b T) :=
      hHint.mul_bdd φ.continuous.aestronglyMeasurable (c := Cφ)
        (hae.mono fun z hz => hCφ z (AnalysisBase.BoundedVariation.boxBV_cylinder_subset_Icc a b T
          hz))
    refine ⟨hHφ, ?_⟩
    have hibp := v.time_ibp_general hT φ.continuous φ.continuous_dt φ.hasDerivAt
    have hφ0 : ∀ x, φ.toFun (0, x) = 0 := fun x => hφδ 0 hδ.le x
    simp only [hφ0, mul_zero, integral_zero, sub_zero] at hibp
    have hint1 : Integrable (fun z => v.val z * φ.dt z) (cylMeasure a b T) :=
      AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
        (v.continuousOn_val_Icc.mul φ.continuous_dt.continuousOn)
    have hint2 : Integrable (fun z => v.dt z * φ.toFun z) (cylMeasure a b T) :=
      AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
        (v.continuousOn_dt_Icc.mul φ.continuous.continuousOn)
    have hTT : (∫ x, v.val (T, x) * φ.toFun (T, x) ∂(boxMeasure a b)) =
        ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_boxOpen a b] with x hx
      rw [hv x (boxOpen_subset a b hx)]
    rw [hTT] at hibp
    have e1 : (∫ z, (v.val z * φ.dt z + H z.2 (v.grad z) * φ.toFun z) ∂(cylMeasure a b T)) =
        (∫ z, v.val z * φ.dt z ∂(cylMeasure a b T)) +
          ∫ z, H z.2 (v.grad z) * φ.toFun z ∂(cylMeasure a b T) := integral_add hint1 hHφ
    have e2 : (∫ z, (-(v.dt z) + H z.2 (v.grad z)) * φ.toFun z ∂(cylMeasure a b T)) =
        -(∫ z, v.dt z * φ.toFun z ∂(cylMeasure a b T)) +
          ∫ z, H z.2 (v.grad z) * φ.toFun z ∂(cylMeasure a b T) := by
      have hint2' : Integrable (fun z => -(v.dt z * φ.toFun z)) (cylMeasure a b T) := hint2.neg
      rw [← integral_neg, ← integral_add hint2' hHφ]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    change (∫ z, (v.val z * φ.dt z + H z.2 (v.grad z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
      (∫ z, (-(v.dt z) + H z.2 (v.grad z)) * φ.toFun z ∂(cylMeasure a b T)) +
        ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b)
    rw [e1, e2]
    linarith
  · filter_upwards [ae_boxOpen a b] with x hx
    exact (hv x (boxOpen_subset a b hx)).le

/-- `𝒦(v, -v_t + H(x,∇v)) = 𝓘(v)`: the value of the relaxed functional on a `C¹` function is the
value of the primal functional. -/
theorem relaxedK_relaxedDataOfC1 (v : C1Cyl a b T) :
    relaxedK a b T f m0 j (relaxedDataOfC1 H v) = primalI f H m0 j v := rfl

/-- **The relaxed infimum is at most the smooth one**: `inf_𝒦 𝒦 ≤ inf_𝓘 𝓘` (the easy half of
`FinalDuality`, 1337). -/
theorem relaxedValue_le_primalValue (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    relaxedValue a b T f H m0 j uT q r ≤ primalValue a b T f H m0 j uT := by
  unfold primalValue
  refine le_iInf fun v => ?_
  by_cases hv : v ∈ termSet a b T uT
  · rw [ite_eq_left hv]
    have h := relaxedValue_le (f := f) (m0 := m0) (j := j) (v.relaxedAdmissible hp hv)
    rw [relaxedK_relaxedDataOfC1] at h
    exact h
  · rw [ite_eq_right hv]; exact le_top

end Smooth

end GomesRicciardiChallenge
end
