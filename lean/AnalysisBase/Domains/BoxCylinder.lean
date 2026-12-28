/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxMeasure
import AnalysisBase.Domains.BoxMeasureGreen

/-!
# The time cylinder over a box: measures and Green identities

The space-time cylinder `Q_T = (0, T) × Ω` over the open box `Ω = boxOpen a b`, in
`ℝ × (Fin N → ℝ)` with time first, its Lebesgue measure and the lateral measures `dt ⊗ dσ` on
`(0, T) × ∂Ω`, in total and face by face (the face `{xᵢ = bᵢ}` carries the outward normal `+eᵢ`
and `{xᵢ = aᵢ}` the normal `-eᵢ`).

The Green identities are for functions of class `C¹` on all of `ℝ × (Fin (n + 1) → ℝ)`, which
need not vanish anywhere, the form of the test class `C¹(Q̄_T)`. For a slab `(s, t) × Ω`:

* `boxCylinder_time_green`: `∫∫ ∂ₜφ = ∫_Ω φ(t) - ∫_Ω φ(s)`;
* `boxCylinder_space_green`: `∫∫ ∂ᵢφ = ∫_s^t (∫_{xᵢ = bᵢ} φ(τ) - ∫_{xᵢ = aᵢ} φ(τ)) dτ`;
* `boxCylinder_continuity_identity`: the identity for a density `m`, a flux `w` and a test `ξ`
  from which the weak form of the continuity equation and the mass balance are read off;
* `boxCylinder_mass_balance`: `∫_Ω m(t) - ∫_Ω m(s) = -∫_s^t ∫_{∂Ω} w · ν dσ dτ` when
  `∂ₜm + div w = 0` in `Q`.

For `(s, t) = (0, T)` the lateral terms are integrals for the `boxLateralFaceMeasure`
(`boxCylinder_space_green_lateral`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace AnalysisBase.Domains

noncomputable section

section Measures

variable {N : ℕ} (a b : Fin N → ℝ) (T : ℝ)

/-- The open cylinder `Q_T = (0, T) × Ω`, time first. -/
def boxCylinder : Set (ℝ × (Fin N → ℝ)) := Ioo 0 T ×ˢ boxOpen a b

/-- Lebesgue measure on the open cylinder, the measure of `∫∫ … dx dt`. -/
abbrev boxCylinderMeasure : Measure (ℝ × (Fin N → ℝ)) := volume.restrict (boxCylinder a b T)

/-- The lateral measure `dt ⊗ dσ` on `(0, T) × ∂Ω`. -/
def boxLateralMeasure : Measure (ℝ × (Fin N → ℝ)) :=
  (volume.restrict (Ioo 0 T)).prod (surfaceMeasure a b)

/-- `dt ⊗ dσ` on one lateral face: `{xᵢ = bᵢ}` for `upper = true` (outward normal `+eᵢ`),
`{xᵢ = aᵢ}` for `upper = false` (outward normal `-eᵢ`). -/
def boxLateralFaceMeasure (i : Fin N) (upper : Bool) : Measure (ℝ × (Fin N → ℝ)) :=
  (volume.restrict (Ioo 0 T)).prod (faceMeasure a b i (if upper then b i else a i))

theorem measurableSet_boxCylinder : MeasurableSet (boxCylinder a b T) :=
  measurableSet_Ioo.prod (measurableSet_boxOpen a b)

/-- A slab `(s, t) × Ω` has the product measure `dτ|_{(s,t)} ⊗ dx|_Ω`. -/
theorem volume_restrict_slab_eq_prod (s t : ℝ) :
    volume.restrict (Ioo s t ×ˢ boxOpen a b) =
      (volume.restrict (Ioo s t)).prod (boxMeasure a b) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem boxCylinderMeasure_eq_prod :
    boxCylinderMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
  volume_restrict_slab_eq_prod a b 0 T

instance isFiniteMeasure_boxCylinderMeasure : IsFiniteMeasure (boxCylinderMeasure a b T) := by
  rw [boxCylinderMeasure_eq_prod]
  infer_instance

instance isFiniteMeasure_boxLateralMeasure : IsFiniteMeasure (boxLateralMeasure a b T) := by
  unfold boxLateralMeasure
  infer_instance

instance isFiniteMeasure_boxLateralFaceMeasure (i : Fin N) (upper : Bool) :
    IsFiniteMeasure (boxLateralFaceMeasure a b T i upper) := by
  unfold boxLateralFaceMeasure
  infer_instance

/-- The volume of the cylinder is `T` times the volume of the box. -/
theorem boxCylinderMeasure_univ :
    boxCylinderMeasure a b T univ = ENNReal.ofReal (T - 0) * ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [boxCylinderMeasure_eq_prod]
  have := Measure.prod_prod (μ := volume.restrict (Ioo (0 : ℝ) T)) (ν := boxMeasure a b)
    univ univ
  rw [Set.univ_prod_univ] at this
  rw [this, Measure.restrict_apply_univ, boxMeasure_univ, Real.volume_Ioo]

/-- The lateral measure is the sum of the lateral face measures. -/
theorem boxLateralMeasure_eq_sum :
    boxLateralMeasure a b T =
      ∑ i, (boxLateralFaceMeasure a b T i false + boxLateralFaceMeasure a b T i true) := by
  have key : ∀ s : Finset (Fin N),
      (volume.restrict (Ioo 0 T)).prod (∑ i ∈ s, (faceMeasure a b i (a i) +
        faceMeasure a b i (b i))) =
        ∑ i ∈ s, (boxLateralFaceMeasure a b T i false + boxLateralFaceMeasure a b T i true) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Measure.prod_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Measure.prod_add, ih, Measure.prod_add]
      simp [boxLateralFaceMeasure]
  exact key Finset.univ

/-- The lateral measure is carried by `Icc 0 T ×ˢ Icc a b`. -/
theorem boxLateralFaceMeasure_ae_mem (hab : a ≤ b) (i : Fin N) (upper : Bool) :
    ∀ᵐ z ∂boxLateralFaceMeasure a b T i upper, z ∈ Icc 0 T ×ˢ Icc a b := by
  unfold boxLateralFaceMeasure
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
  have hface : ∀ᵐ x ∂faceMeasure a b i (if upper then b i else a i), x ∈ Icc a b := by
    refine faceMeasure_ae_mem_Icc a b i ?_
    cases upper
    · exact ⟨le_rfl, hab i⟩
    · exact ⟨hab i, le_rfl⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T))] with t ht
  filter_upwards [hface] with x hx
  exact ⟨Ioo_subset_Icc_self ht, hx⟩

end Measures

section Fubini

variable {N : ℕ}

/-- A function continuous on `Icc s t ×ˢ Icc a b` is integrable for the slab measure. -/
theorem integrable_slab_of_continuousOn (a b : Fin N → ℝ) {s t : ℝ}
    {f : ℝ × (Fin N → ℝ) → ℝ} (hf : ContinuousOn f (Icc s t ×ˢ Icc a b)) :
    Integrable f ((volume.restrict (Ioo s t)).prod (boxMeasure a b)) := by
  refine integrable_of_continuousOn_of_ae_mem (isCompact_Icc.prod isCompact_Icc) ?_ hf
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := s) (b := t))] with τ hτ
  filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with x hx
  exact ⟨Ioo_subset_Icc_self hτ, boxOpen_subset_Icc a b hx⟩

/-- A function continuous on the closed cylinder is integrable for the face measures of the
lateral boundary, which are carried by it. -/
theorem integrable_lateralFace_of_continuousOn (a b : Fin N → ℝ) (T : ℝ) (hab : a ≤ b)
    (i : Fin N) (upper : Bool) {f : ℝ × (Fin N → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ Icc a b)) :
    Integrable f (boxLateralFaceMeasure a b T i upper) :=
  integrable_of_continuousOn_of_ae_mem (isCompact_Icc.prod isCompact_Icc)
    (boxLateralFaceMeasure_ae_mem a b T hab i upper) hf

/-- The integral over a lateral face is an iterated integral over time and the face. -/
theorem integral_boxLateralFaceMeasure (a b : Fin N → ℝ) (T : ℝ) (hab : a ≤ b)
    (i : Fin N) (upper : Bool) {f : ℝ × (Fin N → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ Icc a b)) :
    ∫ z, f z ∂boxLateralFaceMeasure a b T i upper =
      ∫ τ in Ioo 0 T, ∫ x, f (τ, x) ∂faceMeasure a b i (if upper then b i else a i) :=
  integral_prod _ (integrable_lateralFace_of_continuousOn a b T hab i upper hf)

end Fubini

section Green

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

private theorem continuous_fderiv_apply {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (v : ℝ × (Fin (n + 1) → ℝ)) :
    Continuous fun z => fderiv ℝ φ z v :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem hasDerivAt_time {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x : Fin (n + 1) → ℝ) (τ : ℝ) :
    HasDerivAt (fun r => φ (r, x)) (fderiv ℝ φ (τ, x) (1, 0)) τ := by
  have h := (hφ.differentiable one_ne_zero (τ, x)).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))
  exact h

private theorem fderiv_space_slice {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (τ : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    fderiv ℝ (fun y => φ (τ, y)) x (Pi.single i 1) = fderiv ℝ φ (τ, x) (0, Pi.single i 1) := by
  have h := (hφ.differentiable one_ne_zero (τ, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right τ x)
  rw [show (fun y => φ (τ, y)) = φ ∘ (fun y => (τ, y)) from rfl, h.fderiv]
  simp

private theorem contDiff_slice {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (τ : ℝ) :
    ContDiff ℝ 1 fun y : Fin (n + 1) → ℝ => φ (τ, y) :=
  hφ.comp (contDiff_const.prodMk contDiff_id)

/-- **Time Green identity on a slab.** For `φ` of class `C¹` on `ℝ × ℝ^N` and `s ≤ t`,
`∫∫_{(s,t)×Ω} ∂ₜφ = ∫_Ω φ(t, ·) - ∫_Ω φ(s, ·)`; `φ` need not vanish at any time or place. -/
theorem boxCylinder_time_green {s t : ℝ} (hst : s ≤ t)
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ z, fderiv ℝ φ z (1, 0) ∂volume.restrict (Ioo s t ×ˢ boxOpen a b) =
      (∫ x, φ (t, x) ∂boxMeasure a b) - ∫ x, φ (s, x) ∂boxMeasure a b := by
  rw [volume_restrict_slab_eq_prod]
  have hint := integrable_slab_of_continuousOn a b (s := s) (t := t)
    (continuous_fderiv_apply hφ (1, 0)).continuousOn
  rw [integral_prod_symm _ hint]
  have hinner : ∀ x : Fin (n + 1) → ℝ,
      ∫ τ, fderiv ℝ φ (τ, x) (1, 0) ∂volume.restrict (Ioo s t) = φ (t, x) - φ (s, x) := by
    intro x
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hasDerivAt_time hφ x τ) ?_
    exact ((continuous_fderiv_apply hφ (1, 0)).comp
      (Continuous.prodMk_left x)).intervalIntegrable s t
  simp_rw [hinner]
  rw [integral_sub]
  · exact integrable_boxMeasure_of_continuousOn a b
      (hφ.continuous.comp (Continuous.prodMk_right t)).continuousOn
  · exact integrable_boxMeasure_of_continuousOn a b
      (hφ.continuous.comp (Continuous.prodMk_right s)).continuousOn

/-- **Space Green identity on a slab.** For `φ` of class `C¹` and `s ≤ t`,
`∫∫_{(s,t)×Ω} ∂ᵢφ = ∫_s^t (∫_{xᵢ = bᵢ} φ(τ, ·) - ∫_{xᵢ = aᵢ} φ(τ, ·)) dτ`. -/
theorem boxCylinder_space_green (hab : ∀ i, a i < b i) {s t : ℝ}
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
    ∫ z, fderiv ℝ φ z (0, Pi.single i 1) ∂volume.restrict (Ioo s t ×ˢ boxOpen a b) =
      ∫ τ in Ioo s t, ((∫ x, φ (τ, x) ∂faceMeasure a b i (b i)) -
        ∫ x, φ (τ, x) ∂faceMeasure a b i (a i)) := by
  rw [volume_restrict_slab_eq_prod]
  have hint := integrable_slab_of_continuousOn a b (s := s) (t := t)
    (continuous_fderiv_apply hφ (0, Pi.single i 1)).continuousOn
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  have hslice : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun y => φ (τ, y)) x :=
    fun x _ => (contDiff_slice hφ τ).contDiffAt
  have h := box_integration_by_parts_faceMeasure (fun j => (hab j).le) hslice
    (v := fun _ => (1 : ℝ)) (fun x _ => contDiffAt_const) i
  have hc2 : ∀ x : Fin (n + 1) → ℝ, fderiv ℝ (fun _ : Fin (n + 1) → ℝ => (1 : ℝ)) x = 0 :=
    fun x => by simp
  simp only [hc2, zero_apply, mul_zero, integral_zero, zero_add, one_mul,
    mul_one] at h
  simp_rw [fderiv_space_slice hφ] at h
  exact h

private theorem fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z v : E) :
    fderiv ℝ (fun y => f y * g y) z v = f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]
  simp

/-- The time Green identity for the cylinder `(0, T) × Ω`, with `boxCylinderMeasure`. -/
theorem boxCylinder_time_green_cylinder {T : ℝ} (hT : 0 ≤ T)
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ z, fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T =
      (∫ x, φ (T, x) ∂boxMeasure a b) - ∫ x, φ (0, x) ∂boxMeasure a b :=
  boxCylinder_time_green hT hφ

/-- **The space Green identity on the cylinder with the lateral face measures.** For `φ` of class
`C¹`, `∫∫_{Q_T} ∂ᵢφ = ∫ φ d(dt ⊗ σ_{xᵢ = bᵢ}) - ∫ φ d(dt ⊗ σ_{xᵢ = aᵢ})`. -/
theorem boxCylinder_space_green_lateral (hab : ∀ i, a i < b i) {T : ℝ}
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
    ∫ z, fderiv ℝ φ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T =
      (∫ z, φ z ∂boxLateralFaceMeasure a b T i true) -
        ∫ z, φ z ∂boxLateralFaceMeasure a b T i false := by
  rw [integral_boxLateralFaceMeasure a b T (fun j => (hab j).le) i true hφ.continuous.continuousOn,
    integral_boxLateralFaceMeasure a b T (fun j => (hab j).le) i false
      hφ.continuous.continuousOn]
  have h := boxCylinder_space_green hab (s := 0) (t := T) hφ i
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [← integral_sub]
  · exact h
  · exact (integrable_lateralFace_of_continuousOn a b T (fun j => (hab j).le) i true
      hφ.continuous.continuousOn).integral_prod_left
  · exact (integrable_lateralFace_of_continuousOn a b T (fun j => (hab j).le) i false
      hφ.continuous.continuousOn).integral_prod_left

/-- **Integration by parts in time on a slab.** For `u`, `v` of class `C¹`,
`∫∫ (u ∂ₜv + v ∂ₜu) = ∫_Ω uv(t) - ∫_Ω uv(s)`. -/
theorem boxCylinder_ibp_time {s t : ℝ} (hst : s ≤ t)
    {u v : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ∫ z, (u z * fderiv ℝ v z (1, 0) + v z * fderiv ℝ u z (1, 0))
        ∂volume.restrict (Ioo s t ×ˢ boxOpen a b) =
      (∫ x, u (t, x) * v (t, x) ∂boxMeasure a b) - ∫ x, u (s, x) * v (s, x) ∂boxMeasure a b := by
  have h := boxCylinder_time_green (a := a) (b := b) hst (hu.mul hv)
  simpa only [fderiv_mul_apply hu hv] using h

/-- **Divergence identity on a slab, with the surface measure.** For a field `B` with `C¹`
components, `∫∫ div_x B = ∫_s^t ∫_{∂Ω} B · ν dσ dτ`. -/
theorem boxCylinder_divergence_green (hab : ∀ i, a i < b i) {s t : ℝ}
    {B : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hB : ∀ k, ContDiff ℝ 1 fun z => B z k) :
    ∫ z, ∑ i, fderiv ℝ (fun y => B y i) z (0, Pi.single i 1)
        ∂volume.restrict (Ioo s t ×ˢ boxOpen a b) =
      ∫ τ in Ioo s t, ∫ x, ∑ k, B (τ, x) k * boxNormal a b x k ∂surfaceMeasure a b := by
  rw [volume_restrict_slab_eq_prod]
  have hint := integrable_slab_of_continuousOn a b (s := s) (t := t)
    (f := fun z => ∑ i, fderiv ℝ (fun y => B y i) z (0, Pi.single i 1))
    (continuous_finsetSum _ fun i _ => continuous_fderiv_apply (hB i) _).continuousOn
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  have hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun y => fun k => B (τ, y) k) x :=
    fun x _ => (contDiffAt_pi.2 fun k => (contDiff_slice (hB k) τ).contDiffAt)
  have h := box_divergence_theorem hab hF
  convert h using 3
  rename_i x
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiff := ((contDiff_slice (hB i) τ).differentiable one_ne_zero x)
  have : fderiv ℝ (fun y => fun k => B (τ, y) k) x (Pi.single i 1) i =
      fderiv ℝ (fun y => B (τ, y) i) x (Pi.single i 1) := by
    rw [fderiv_pi (fun k => ((contDiff_slice (hB k) τ).differentiable one_ne_zero x))]
    simp
  rw [this, fderiv_space_slice (hB i) τ x i]

/-- **The continuity-equation identity on a slab** (the formula behind the weak form of the
continuity equation, `generalformula` of the paper, and the mass balance). For a density `m`, a flux
`w` and a test `ξ` of class `C¹`:
`∫∫ (m ∂ₜξ + w · ∇ξ + (∂ₜm + div w) ξ) = ∫_Ω mξ(t) - ∫_Ω mξ(s) + ∫_s^t ∫_{∂Ω} ξ (w · ν) dσ dτ`. -/
theorem boxCylinder_continuity_identity (hab : ∀ i, a i < b i) {s t : ℝ} (hst : s ≤ t)
    {m ξ : ℝ × (Fin (n + 1) → ℝ) → ℝ} {w : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hm : ContDiff ℝ 1 m) (hξ : ContDiff ℝ 1 ξ) (hw : ∀ k, ContDiff ℝ 1 fun z => w z k) :
    ∫ z, (m z * fderiv ℝ ξ z (1, 0) + ∑ i, w z i * fderiv ℝ ξ z (0, Pi.single i 1) +
        (fderiv ℝ m z (1, 0) + ∑ i, fderiv ℝ (fun y => w y i) z (0, Pi.single i 1)) * ξ z)
        ∂volume.restrict (Ioo s t ×ˢ boxOpen a b) =
      (∫ x, m (t, x) * ξ (t, x) ∂boxMeasure a b) - (∫ x, m (s, x) * ξ (s, x) ∂boxMeasure a b) +
        ∫ τ in Ioo s t, ∫ x, ξ (τ, x) * ∑ k, w (τ, x) k * boxNormal a b x k
          ∂surfaceMeasure a b := by
  have hA : ContDiff ℝ 1 fun z => m z * ξ z := hm.mul hξ
  have hB : ∀ k, ContDiff ℝ 1 fun z => ξ z * w z k := fun k => hξ.mul (hw k)
  have hpt : ∀ z, m z * fderiv ℝ ξ z (1, 0) + ∑ i, w z i * fderiv ℝ ξ z (0, Pi.single i 1) +
        (fderiv ℝ m z (1, 0) + ∑ i, fderiv ℝ (fun y => w y i) z (0, Pi.single i 1)) * ξ z =
      fderiv ℝ (fun y => m y * ξ y) z (1, 0) +
        ∑ i, fderiv ℝ (fun y => ξ y * w y i) z (0, Pi.single i 1) := by
    intro z
    rw [fderiv_mul_apply hm hξ]
    simp_rw [fderiv_mul_apply hξ (hw _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  simp_rw [hpt]
  have hi1 : Integrable (fun z => fderiv ℝ (fun y => m y * ξ y) z (1, 0))
      (volume.restrict (Ioo s t ×ˢ boxOpen a b)) := by
    rw [volume_restrict_slab_eq_prod]
    exact integrable_slab_of_continuousOn a b (s := s) (t := t)
      (continuous_fderiv_apply hA (1, 0)).continuousOn
  have hi2 : Integrable (fun z => ∑ i, fderiv ℝ (fun y => ξ y * w y i) z (0, Pi.single i 1))
      (volume.restrict (Ioo s t ×ˢ boxOpen a b)) := by
    rw [volume_restrict_slab_eq_prod]
    exact integrable_slab_of_continuousOn a b (s := s) (t := t)
      (continuous_finsetSum _ fun i _ => continuous_fderiv_apply (hB i) _).continuousOn
  rw [integral_add hi1 hi2, boxCylinder_time_green hst hA,
    boxCylinder_divergence_green hab hB]
  simp only [Finset.mul_sum, mul_assoc]

/-- **Mass balance on a slab.** If `∂ₜm + div w = 0` in `(s,t) × Ω` for `m`, `w` of class `C¹`,
then `∫_Ω m(t) - ∫_Ω m(s) = -∫_s^t ∫_{∂Ω} w · ν dσ dτ`. -/
theorem boxCylinder_mass_balance (hab : ∀ i, a i < b i) {s t : ℝ} (hst : s ≤ t)
    {m : ℝ × (Fin (n + 1) → ℝ) → ℝ} {w : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hm : ContDiff ℝ 1 m) (hw : ∀ k, ContDiff ℝ 1 fun z => w z k)
    (heq : ∀ τ ∈ Ioo s t, ∀ x ∈ boxOpen a b,
      fderiv ℝ m (τ, x) (1, 0) + ∑ i, fderiv ℝ (fun y => w y i) (τ, x) (0, Pi.single i 1) = 0) :
    (∫ x, m (t, x) ∂boxMeasure a b) - ∫ x, m (s, x) ∂boxMeasure a b =
      -∫ τ in Ioo s t, ∫ x, ∑ k, w (τ, x) k * boxNormal a b x k ∂surfaceMeasure a b := by
  have h := boxCylinder_continuity_identity hab hst hm (contDiff_const (c := (1 : ℝ))) hw
  have hc : ∀ z, fderiv ℝ (fun _ : ℝ × (Fin (n + 1) → ℝ) => (1 : ℝ)) z = 0 := fun z => by simp
  simp only [hc, zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    mul_one, one_mul] at h
  have hz : ∫ z, (fderiv ℝ m z (1, 0) + ∑ i, fderiv ℝ (fun y => w y i) z (0, Pi.single i 1))
      ∂volume.restrict (Ioo s t ×ˢ boxOpen a b) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_boxOpen a b))] with z hz
    exact heq z.1 hz.1 z.2 hz.2
  rw [hz] at h
  linarith

/-- **Mass balance with a prescribed inflow.** If in addition `-w · ν = j` almost everywhere on
`∂Ω` at each time, then `∫_Ω m(t) = ∫_Ω m(s) + ∫_s^t ∫_{∂Ω} j dσ dτ`. -/
theorem boxCylinder_mass_balance_inflow (hab : ∀ i, a i < b i) {s t : ℝ} (hst : s ≤ t)
    {m j : ℝ × (Fin (n + 1) → ℝ) → ℝ} {w : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hm : ContDiff ℝ 1 m) (hw : ∀ k, ContDiff ℝ 1 fun z => w z k)
    (heq : ∀ τ ∈ Ioo s t, ∀ x ∈ boxOpen a b,
      fderiv ℝ m (τ, x) (1, 0) + ∑ i, fderiv ℝ (fun y => w y i) (τ, x) (0, Pi.single i 1) = 0)
    (hflux : ∀ τ ∈ Ioo s t, ∀ᵐ x ∂surfaceMeasure a b,
      -∑ k, w (τ, x) k * boxNormal a b x k = j (τ, x)) :
    (∫ x, m (t, x) ∂boxMeasure a b) =
      (∫ x, m (s, x) ∂boxMeasure a b) + ∫ τ in Ioo s t, ∫ x, j (τ, x) ∂surfaceMeasure a b := by
  have h := boxCylinder_mass_balance hab hst hm hw heq
  have hcongr : ∫ τ in Ioo s t, ∫ x, ∑ k, w (τ, x) k * boxNormal a b x k ∂surfaceMeasure a b =
      -∫ τ in Ioo s t, ∫ x, j (τ, x) ∂surfaceMeasure a b := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    rw [← integral_neg]
    exact integral_congr_ae ((hflux τ hτ).mono fun x hx => by simp [← hx])
  rw [hcongr] at h
  linarith

end Green

end

end AnalysisBase.Domains
