/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.Periodization
import AnalysisBase.BoundedVariation.HalfMollifier

/-!
# Unfolding the lifted pairing onto the periodic cylinder

For `f` on the cylinder `ℝ × 𝕋ᵈ`, a smooth `G` on `ℝ × ℝᵈ` vanishing for `‖y‖ > R`, and a
measurable set `I` of times,
`∫_{I × ℝᵈ} f̃ · G = ∫_{I × 𝕋ᵈ} f · periodizeX G`,
where `f̃ = periodicLift f`. This is how the mollified function `∫ f̃(z + v) k(v) dv` (the half
mollification) is paired, on the cylinder, with the periodic `C¹` test `periodizeX` of a
translate of the kernel (`main.tex` 2325–2371, 2395–2399).

* `periodizedTest`: `periodizeX G` as a `C1PeriodicTest d`;
* `integral_periodicLift_mul_eq`: the unfolding identity.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The periodization of a smooth function that is compactly supported in space is a periodic
`C¹` test on the cylinder. -/
def periodizedTest {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hG : ContDiff ℝ ∞ G)
    (hR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → G p = 0) : C1PeriodicTest d where
  toFun := periodizeX G
  contDiff := (contDiff_periodizeX hG hR).of_le (by exact_mod_cast le_top)
  periodic := periodizeX_periodic

theorem periodizedTest_apply {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hG : ContDiff ℝ ∞ G) (hR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → G p = 0)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : periodizedTest hG hR p = periodizeX G p := rfl

/-- Points of the unit cell have norm at most `d`. -/
theorem norm_le_of_mem_cell {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ cell d) :
    ‖y‖ ≤ (d : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg d, ?_⟩
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hy i
        rw [Real.norm_eq_abs, abs_of_pos h.1]
        exact pow_le_one₀ h.1.le h.2
    _ = d := by simp
    _ ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d

/-- Points of a translate of the cell are a lattice point plus a point of the cell. -/
theorem exists_of_mem_translate {n : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ PeriodicYoung.translate n) : ∃ y' ∈ cell d, y = y' + shift n := by
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨y', hy', rfl⟩

/-- **Unfolding.** For `f` integrable on `I × 𝕋ᵈ`, a smooth `G` bounded and vanishing for
`‖y‖ > R`:
`∫_{I × ℝᵈ} f̃ G = ∫_{I × 𝕋ᵈ} f · (periodizeX G)(t, representative of x)`. -/
theorem integral_periodicLift_mul_eq {f : ℝ × UnitAddTorus (Fin d) → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : Integrable f ((volume.restrict I).prod (torusMeasure d)))
    {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hG : ContDiff ℝ ∞ G) {R C : ℝ}
    (hR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → G p = 0) (hC : ∀ p, ‖G p‖ ≤ C) :
    ∫ p in I ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))), periodicLift f p * G p =
      ∫ z, f z * periodizeX G (cylinderSection d z)
        ∂((volume.restrict I).prod (torusMeasure d)) := by
  have hGc : Continuous G := hG.continuous
  set P : (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ := periodizeX G with hP
  have hPc : Continuous P := (contDiff_periodizeX hG hR).continuous
  set S : Finset (Fin d → ℤ) := latticeBall (R + d) with hS
  set v : (Fin d → ℤ) → ℝ × EuclideanSpace ℝ (Fin d) := fun n => (0, shift n) with hv
  set F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => periodicLift f p * G p with hF
  -- measure preserving pieces
  have hmcell : MeasurePreserving
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, torusQuotient d p.2))
      ((volume.restrict I).prod (volume.restrict (cell d)))
      ((volume.restrict I).prod (torusMeasure d)) :=
    (MeasurePreserving.id (volume.restrict I)).prod (torusQuotient_measurePreserving d)
  have hrestr : (volume.restrict I).prod (volume.restrict (cell d)) =
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (I ×ˢ cell d) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hfc : Integrable (periodicLift f) (volume.restrict (I ×ˢ cell d)) := by
    rw [← hrestr]
    exact hmcell.integrable_comp_of_integrable hf
  have hemb : ∀ n, MeasurableEmbedding (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p + v n) :=
    fun n => (Homeomorph.addRight (v n)).measurableEmbedding
  have himage : ∀ n, (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p + v n) '' (I ×ˢ cell d) =
      I ×ˢ PeriodicYoung.translate n := by
    intro n
    ext ⟨t, y⟩
    constructor
    · rintro ⟨⟨t', y'⟩, ⟨ht, hy⟩, h⟩
      simp only [hv, Prod.mk_add_mk, add_zero, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ht, ⟨y', hy, rfl⟩⟩
    · rintro ⟨ht, y', hy', rfl⟩
      exact ⟨(t, y'), ⟨ht, hy'⟩, by simp [hv]⟩
  have hmp : ∀ n, MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p + v n)
      (volume.restrict (I ×ˢ cell d)) (volume.restrict (I ×ˢ PeriodicYoung.translate n)) := by
    intro n
    have := (measurePreserving_add_right
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (v n)).restrict_image_emb (hemb n)
      (I ×ˢ cell d)
    rwa [himage n] at this
  have hpv : ∀ (p : ℝ × EuclideanSpace ℝ (Fin d)) n, p + v n = (p.1, p.2 + shift n) := by
    intro p n; ext <;> simp [hv]
  have hFshift : ∀ n p, F (p + v n) = periodicLift f p * G (p + v n) := by
    intro n p
    simp only [hF]
    rw [hpv, periodicLift_add_shift f p.1 p.2 n]
  have hint_shift : ∀ n, Integrable (fun p => F (p + v n)) (volume.restrict (I ×ˢ cell d)) := by
    intro n
    simp_rw [hFshift n]
    exact hfc.mul_bdd (hGc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun p => hC _)
  have hint_F : ∀ n, IntegrableOn F (I ×ˢ PeriodicYoung.translate n) := by
    intro n
    exact ((hmp n).integrable_comp_emb (hemb n)).1 (hint_shift n)
  -- vanishing of `G` off the finite set of cells
  have hvan : ∀ (t : ℝ) (m : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)), m ∉ S →
      y ∈ PeriodicYoung.translate m → G (t, y) = 0 := by
    intro t m y hm hy
    obtain ⟨y', hy', rfl⟩ := exists_of_mem_translate hy
    apply hR
    rw [hS, mem_latticeBall, not_le] at hm
    have h1 := norm_le_of_mem_cell hy'
    have : ‖shift m‖ ≤ ‖y' + shift m‖ + ‖y'‖ := by
      calc ‖shift m‖ = ‖(y' + shift m) - y'‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    simp only
    linarith
  -- Step 1: restrict to the finite union
  have hdisj : Set.Pairwise (↑S : Set (Fin d → ℤ)) 
      (fun n m => Disjoint (I ×ˢ PeriodicYoung.translate n) (I ×ˢ PeriodicYoung.translate m)) :=
    fun n _ m _ hnm => Set.disjoint_left.2 fun p hp hq =>
      Set.disjoint_left.1 (translate_pairwise_disjoint d hnm) hp.2 hq.2
  have hbi := integral_biUnion_finset S (fun n _ => hI.prod (translate_measurable n)) hdisj
    (fun n _ => hint_F n) (μ := (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))))
  have hstep1 : ∫ p in I ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))), F p =
      ∑ n ∈ S, ∫ p in I ×ˢ PeriodicYoung.translate n, F p := by
    rw [← hbi]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hI.prod MeasurableSet.univ) ?_ ?_)
    · intro p hp
      simp only [mem_iUnion] at hp
      obtain ⟨n, -, hn⟩ := hp
      exact ⟨hn.1, mem_univ _⟩
    · rintro ⟨t, y⟩ ⟨⟨ht, -⟩, hp⟩
      have hy : y ∈ ⋃ m, PeriodicYoung.translate m := by rw [iUnion_translate]; trivial
      obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      have hmS : m ∉ S := by
        intro hmS
        apply hp
        simp only [mem_iUnion]
        exact ⟨m, hmS, ht, hm⟩
      simp [hF, hvan t m y hmS hm]
  have hstep2 : ∀ n, ∫ p in I ×ˢ PeriodicYoung.translate n, F p =
      ∫ p in I ×ˢ cell d, periodicLift f p * G (p + v n) := by
    intro n
    rw [← (hmp n).integral_comp (hemb n) F]
    exact integral_congr_ae (Eventually.of_forall fun p => hFshift n p)
  have hstep3 : ∑ n ∈ S, ∫ p in I ×ˢ cell d, periodicLift f p * G (p + v n) =
      ∫ p in I ×ˢ cell d, periodicLift f p * P p := by
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun (hI.prod (cell_measurable d)) fun p hp => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [hP, periodizeX_eq_sum hR (r := d) (norm_le_of_mem_cell hp.2)]
      exact Finset.sum_congr rfl fun n _ => by rw [hpv]
    · intro n _
      simpa [hFshift n] using hint_shift n
  have hg_meas : AEStronglyMeasurable (fun z => f z * P (cylinderSection d z))
      ((volume.restrict I).prod (torusMeasure d)) :=
    hf.aestronglyMeasurable.mul
      (hPc.measurable.comp (cylinderSection_measurable d)).aestronglyMeasurable
  have hstep4 : ∫ z, f z * P (cylinderSection d z) ∂((volume.restrict I).prod (torusMeasure d)) =
      ∫ p in I ×ˢ cell d, periodicLift f p * P p := by
    have := integral_map (μ := (volume.restrict I).prod (volume.restrict (cell d)))
      (φ := fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, torusQuotient d p.2))
      hmcell.measurable.aemeasurable (f := fun z => f z * P (cylinderSection d z))
      (by rw [hmcell.map_eq]; exact hg_meas)
    rw [hmcell.map_eq] at this
    rw [this, hrestr]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [periodicLift, cylinderSection]
    congr 1
    exact periodic_eq_of_quotient_eq (f := fun y => P (p.1, y))
      (fun n x => periodizeX_periodic p.1 n x)
      (quotient_section d (torusQuotient d p.2))
  rw [hstep4, ← hstep3]
  simp only [hF] at hstep1 ⊢
  rw [hstep1]
  exact Finset.sum_congr rfl fun n _ => hstep2 n

end

end AnalysisBase.BoundedVariation
