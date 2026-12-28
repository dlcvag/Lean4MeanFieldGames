/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLayerLateral

/-!
# The weak equation for the inflow layer (competitor of `gap:properness`)

Record: `docs/proposals/GR-DUALITY-3.md`, section 2. For a continuous `J`, a bounded
measurable `m₀'` and a `C¹` pair `ξ` vanishing at `T` (box dimension `N = n + 1`):

`∫∫ (m̄ ξ_t + w̄ ⬝ ∇ξ) = -∫ ξ(0,x) m₀'(x) dx - ∫∫_{∂Ω×(0,T)} J ξ`,

with `m̄ = m₀' + massBulk`, `w̄ = fluxComp`. This is `layer_equation`: Fubini with the time
identity `time_ibp` for the density, the normal identity `space_ibp` for each component of the flux,
and the decomposition `integral_lateral_eq` of the lateral integral into face integrals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {J : SpaceTime (n + 1) → ℝ}

theorem cylMeasure_eq_prod (a b : Point (n + 1)) (T : ℝ) :
    cylMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) := by
  unfold cylMeasure cylinder boxMeasure
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem boxMeasure_eq_Icc (a b : Point (n + 1)) : boxMeasure a b = volume.restrict (Icc a b) := by
  unfold boxMeasure boxOpen
  refine Measure.restrict_congr_set ?_
  rw [volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

theorem integrable_cyl_of_continuousOn {f : SpaceTime (n + 1) → ℝ}
    (hf : ContinuousOn f (closedCylinder a b T)) : Integrable f (cylMeasure a b T) :=
  (hf.integrableOn_compact (isCompact_closedCylinder a b T)).mono_set
    (cylinder_subset_closedCylinder a b T)

/-- **The density part**: `∫∫ m̄ ξ_t = -∫ ξ(0,·) m₀' - ∫∫ (Σ_i h_i) ξ`. -/
theorem density_identity (hT : 0 < T) (hJ : Continuous J) {m0' : Point (n + 1) → ℝ}
    (hm0m : Measurable m0') {C0 : ℝ} (hm0b : ∀ x, |m0' x| ≤ C0) (ξ : C1Cyl a b T)
    (hξ : ξ ∈ topVanish a b T) :
    (∫ z, (m0' z.2 + massBulk a b J z) * ξ.dt z ∂(cylMeasure a b T)) =
      -(∫ x, ξ.val (0, x) * m0' x ∂(boxMeasure a b)) -
        ∫ z, (∑ i, inflow a b J i z) * ξ.val z ∂(cylMeasure a b T) := by
  have hC0 : 0 ≤ C0 := (abs_nonneg _).trans (hm0b 0)
  have hQc : ContinuousOn (fun z => (∑ i, inflow a b J i z) * ξ.val z) (closedCylinder a b T) :=
    (continuous_finsetSum _ fun i _ => continuous_inflow hJ i).continuousOn.mul ξ.continuousOn_val
  have hQi := integrable_cyl_of_continuousOn hQc
  have h1 : Integrable (fun z : SpaceTime (n + 1) => m0' z.2 * ξ.dt z) (cylMeasure a b T) := by
    refine Integrable.of_bound ((hm0m.comp measurable_snd).aestronglyMeasurable.mul
      (ξ.aestronglyMeasurable_der_apply (1, 0))) (C0 * ‖ξ‖) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm0b _) (ξ.abs_dt_le z) (abs_nonneg _) hC0
  have h2 : Integrable (fun z => massBulk a b J z * ξ.dt z) (cylMeasure a b T) :=
    integrable_cyl_of_continuousOn
      ((continuous_massBulk hJ).continuousOn.mul (ξ.continuousOn_der_apply (1, 0)))
  have hP1 : Integrable (fun z : SpaceTime (n + 1) => (m0' z.2 + massBulk a b J z) * ξ.dt z)
      (cylMeasure a b T) :=
    (h1.add h2).congr (Eventually.of_forall fun z => by simp [add_mul])
  rw [cylMeasure_eq_prod] at hP1 hQi ⊢
  rw [integral_prod_symm _ hP1, integral_prod_symm _ hQi]
  have hinner : ∀ᵐ x ∂(boxMeasure a b),
      ∫ t, (m0' (t, x).2 + massBulk a b J (t, x)) * ξ.dt (t, x) ∂(volume.restrict (Ioo 0 T)) =
        -(ξ.val (0, x) * m0' x) -
          ∫ t, (∑ i, inflow a b J i (t, x)) * ξ.val (t, x) ∂(volume.restrict (Ioo 0 T)) := by
    filter_upwards [ae_boxOpen a b] with x hx
    have := time_ibp hT hJ ξ hξ hx (m0' x)
    simp only [mul_comm (m0' x)] at this
    exact this
  have hA : Integrable (fun x => ξ.val (0, x) * m0' x) (boxMeasure a b) := by
    have hcont : ContinuousOn (fun x => ξ.val (0, x)) (boxOpen a b) :=
      ξ.continuousOn_val.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩)
    refine Integrable.of_bound ((hcont.aestronglyMeasurable (measurableSet_boxOpen a b)).mul
      hm0m.aestronglyMeasurable) (‖ξ‖ * C0) ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ξ.abs_val_le ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩) (hm0b _)
      (abs_nonneg _) (norm_nonneg _)
  have hB := hQi.integral_prod_right
  have hAn : Integrable (fun x => -(ξ.val (0, x) * m0' x)) (boxMeasure a b) := hA.neg
  rw [integral_congr_ae hinner, integral_sub hAn hB, integral_neg]

/-- **The flux part**: `∫∫ (Σ_i w̄_i ∂_iξ - (Σ_i h_i) ξ) = -∫∫_{∂Ω×(0,T)} J ξ`. -/
theorem flux_identity (hab : ∀ i, a i < b i) (hJ : Continuous J) (ξ : C1Cyl a b T) :
    (∫ z, (∑ i, fluxComp a b J i z * ξ.grad z i - (∑ i, inflow a b J i z) * ξ.val z)
        ∂(cylMeasure a b T)) = -∫ z, J z * ξ.val z ∂(lateralMeasure a b T) := by
  have hgc : ContinuousOn (fun z => J z * ξ.val z) (closedCylinder a b T) :=
    hJ.continuousOn.mul ξ.continuousOn_val
  have hD : ∀ i : Fin (n + 1), ContinuousOn (fun z => fluxComp a b J i z *
      ξ.der z (0, Pi.single i 1) - inflow a b J i z * ξ.val z) (closedCylinder a b T) :=
    fun i => ((continuous_fluxComp hJ i).continuousOn.mul
      (ξ.continuousOn_der_apply (0, Pi.single i 1))).sub
      ((continuous_inflow hJ i).continuousOn.mul ξ.continuousOn_val)
  have hrew : (fun z => ∑ i, fluxComp a b J i z * ξ.grad z i - (∑ i, inflow a b J i z) *
      ξ.val z) = fun z => ∑ i : Fin (n + 1), (fluxComp a b J i z * ξ.der z (0, Pi.single i 1) -
        inflow a b J i z * ξ.val z) := by
    funext z
    rw [Finset.sum_mul, Finset.sum_sub_distrib]
    rfl
  rw [hrew]
  have hint : Integrable (fun z => ∑ i : Fin (n + 1), (fluxComp a b J i z *
      ξ.der z (0, Pi.single i 1) - inflow a b J i z * ξ.val z)) (cylMeasure a b T) :=
    integrable_cyl_of_continuousOn
      (continuousOn_finsetSum _ fun i _ => hD i)
  have hint' := hint
  rw [cylMeasure_eq_prod] at hint' ⊢
  rw [integral_prod _ hint']
  -- the inner integral, for `t ∈ (0,T)`
  have hinner : ∀ t ∈ Ioo 0 T,
      ∫ x, ∑ i : Fin (n + 1), (fluxComp a b J i (t, x) * ξ.der (t, x) (0, Pi.single i 1) -
          inflow a b J i (t, x) * ξ.val (t, x)) ∂(boxMeasure a b) =
        -∑ i : Fin (n + 1), ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (J (t, i.insertNth (a i) y) * ξ.val (t, i.insertNth (a i) y))) +
          ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (J (t, i.insertNth (b i) y) * ξ.val (t, i.insertNth (b i) y))) := by
    intro t ht
    have hmemC : ∀ x ∈ Icc a b, ((t, x) : SpaceTime (n + 1)) ∈ closedCylinder a b T := by
      intro x hx
      refine ⟨Ioo_subset_Icc_self ht, ?_⟩
      rw [boxClosed, Set.pi_univ_Icc]; exact hx
    have hct : Continuous fun x : Point (n + 1) => ((t, x) : SpaceTime (n + 1)) :=
      continuous_const.prodMk continuous_id
    have hI : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        IntegrableOn (fun x : Point (n + 1) => fluxComp a b J i (t, x) *
          ξ.der (t, x) (0, Pi.single i 1) - inflow a b J i (t, x) * ξ.val (t, x))
          (Icc a b) volume := fun i _ =>
      ((hD i).comp hct.continuousOn hmemC).integrableOn_compact isCompact_Icc
    rw [boxMeasure_eq_Icc, integral_finsetSum _ hI]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [space_ibp hab hJ ξ ht i]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  rw [integral_neg, integral_lateral_eq hab hgc, integral_finsetSum _ (fun i _ => ?_)]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add]
    · exact (integrable_face_time hab hgc i false)
    · exact (integrable_face_time hab hgc i true)
  · exact (integrable_face_time hab hgc i false).add (integrable_face_time hab hgc i true)

/-- **The weak equation for the inflow layer**: for a `C¹` pair `ξ` vanishing at `T`,
`∫∫ (m̄ ξ_t + w̄ ⬝ ∇ξ) = -∫ ξ(0,x) m₀'(x) dx - ∫∫_{∂Ω×(0,T)} J ξ`. -/
theorem layer_equation (hT : 0 < T) (hab : ∀ i, a i < b i) (hJ : Continuous J)
    {m0' : Point (n + 1) → ℝ} (hm0m : Measurable m0') {C0 : ℝ} (hm0b : ∀ x, |m0' x| ≤ C0)
    (ξ : C1Cyl a b T) (hξ : ξ ∈ topVanish a b T) :
    (∫ z, ((m0' z.2 + massBulk a b J z) * ξ.dt z + ∑ i, fluxComp a b J i z * ξ.grad z i)
        ∂(cylMeasure a b T)) =
      -(∫ x, ξ.val (0, x) * m0' x ∂(boxMeasure a b)) -
        ∫ z, J z * ξ.val z ∂(lateralMeasure a b T) := by
  have hC0 : 0 ≤ C0 := (abs_nonneg _).trans (hm0b 0)
  have h1 : Integrable (fun z : SpaceTime (n + 1) => m0' z.2 * ξ.dt z) (cylMeasure a b T) := by
    refine Integrable.of_bound ((hm0m.comp measurable_snd).aestronglyMeasurable.mul
      (ξ.aestronglyMeasurable_der_apply (1, 0))) (C0 * ‖ξ‖) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm0b _) (ξ.abs_dt_le z) (abs_nonneg _) hC0
  have h2 : Integrable (fun z => massBulk a b J z * ξ.dt z) (cylMeasure a b T) :=
    integrable_cyl_of_continuousOn
      ((continuous_massBulk hJ).continuousOn.mul (ξ.continuousOn_der_apply (1, 0)))
  have hP1 : Integrable (fun z : SpaceTime (n + 1) => (m0' z.2 + massBulk a b J z) * ξ.dt z)
      (cylMeasure a b T) :=
    (h1.add h2).congr (Eventually.of_forall fun z => by simp [add_mul])
  have hP2 : Integrable (fun z => ∑ i, fluxComp a b J i z * ξ.grad z i) (cylMeasure a b T) :=
    integrable_cyl_of_continuousOn (continuousOn_finsetSum _ fun i _ =>
      (continuous_fluxComp hJ i).continuousOn.mul (ξ.continuousOn_der_apply (0, Pi.single i 1)))
  have hQi : Integrable (fun z => (∑ i, inflow a b J i z) * ξ.val z) (cylMeasure a b T) :=
    integrable_cyl_of_continuousOn
      ((continuous_finsetSum _ fun i _ => continuous_inflow hJ i).continuousOn.mul
        ξ.continuousOn_val)
  have e1 := density_identity hT hJ hm0m hm0b ξ hξ
  have e2 := flux_identity hab hJ ξ
  rw [integral_sub hP2 hQi] at e2
  rw [integral_add hP1 hP2]
  linarith

end GomesRicciardiChallenge
end
