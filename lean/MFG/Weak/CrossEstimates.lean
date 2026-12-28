/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel

/-!
# Cross estimates of Porretta type for viscous mean-field game systems

This module proves the Porretta-type auxiliary cross identities and polynomial cross estimates for
classical periodic solutions of the quadratic viscous mean-field game system on the torus
($\epsilon = 1$, $V = 0$), following D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity
Theory for Mean-Field Game Systems*, SpringerBriefs in Mathematics (2016), Chapter 6, §§6.7–6.8:

* `MFG.Weak.porretta_cross_identity`: Lemma 6.15 (printed p. 68).
* `MFG.Weak.porretta_polynomial_cross_estimate`: Corollary 6.16 (printed p. 68).
* `MFG.Weak.porretta_reorganized_cross_identity`: Lemma 6.20 (printed p. 70).

All results are stated in the library's hybrid torus model (`IsPeriodic`, `partialDeriv`,
`euclideanCell`) with explicit smoothness, periodicity, and pointwise PDE hypotheses rather than a
bundle structure for classical solutions.
-/

open MeasureTheory Set Filter Topology AnalysisBase.Domains
open scoped ContDiff BigOperators

namespace MFG.Weak

noncomputable section

/-! ### Private spatial and space-time integration helpers -/

private theorem integral_pi_partialDeriv_eq_zero_c1 {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ 1 F)
    (hF_per : ∀ (k : Fin d → ℤ) x, F (x + fun j => (k j : ℝ)) = F x) (i : Fin d) :
    (∫ x in piCell d, fderiv ℝ F x (Pi.single i 1)) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.size_positive i).ne' with ⟨n, rfl⟩
  set e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hem : MeasurePreserving e volume (volume.prod volume) := by
    convert volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i using 1
  have hpre :
      e.symm ⁻¹' piCell (n + 1) =
        Ioc (0 : ℝ) 1 ×ˢ Set.pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1) := by
    ext ⟨t, y⟩
    simp only [mem_preimage, piCell, Set.mem_ofPred_eq, mem_prod, mem_Ioc, Set.mem_pi,
      mem_univ, true_imp_iff]
    change (∀ j, 0 < i.insertNth (α := fun _ => ℝ) t y j ∧
      i.insertNth (α := fun _ => ℝ) t y j ≤ 1) ↔ _
    refine ⟨fun h => ⟨by simpa using h i, fun j => by simpa using h (i.succAbove j)⟩, ?_⟩
    rintro ⟨ht, hy⟩ j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simpa using ht
    · simpa using hy k
  have hCont_full : Continuous fun x : Fin (n + 1) → ℝ => fderiv ℝ F x (Pi.single i 1) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hCont : Continuous fun p : ℝ × (Fin n → ℝ) => fderiv ℝ F (e.symm p) (Pi.single i 1) :=
    hCont_full.comp (Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst continuous_snd)
  have hcube_image : (piCell (n + 1) : Set (Fin (n + 1) → ℝ)) =
      e.symm '' (e.symm ⁻¹' piCell (n + 1)) :=
    (Set.image_preimage_eq _ e.symm.surjective).symm
  rw [hcube_image, hem.symm.setIntegral_image_emb e.symm.measurableEmbedding
    (fun x => fderiv ℝ F x (Pi.single i 1)) _, hpre]
  have hcompact :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Set.pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub :
      Ioc (0 : ℝ) 1 ×ˢ Set.pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1) ⊆
        Icc (0 : ℝ) 1 ×ˢ Set.pi (univ : Set (Fin n)) fun _ => Icc (0 : ℝ) 1 :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp.1, fun j _ => Ioc_subset_Icc_self (hp.2 j (mem_univ _))⟩
  have hIntOnRestrict :
      Integrable (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ F (e.symm p) (Pi.single i 1))
        (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
          ((volume : Measure (Fin n → ℝ)).restrict
            (Set.pi (univ : Set (Fin n)) fun _ => Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hCont.locallyIntegrable.integrableOn_isCompact hcompact).mono_set hsub
  have hFubini :
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ Set.pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1),
          fderiv ℝ F (e.symm p) (Pi.single i 1)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) =
        ∫ y in Set.pi (univ : Set (Fin n)) (fun _ => Ioc (0 : ℝ) 1),
          ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ F (i.insertNth t y) (Pi.single i 1) := by
    rw [← Measure.prod_restrict, integral_prod_symm _ hIntOnRestrict]; rfl
  rw [hFubini]
  have hzero : ∀ y : Fin n → ℝ,
      ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ F (i.insertNth t y) (Pi.single i 1) = 0 := by
    intro y
    set Fy : ℝ → ℝ := fun t => F (i.insertNth t y)
    have hFy_deriv : ∀ t : ℝ,
        HasDerivAt Fy (fderiv ℝ F (i.insertNth t y) (Pi.single i 1)) t := by
      intro t
      refine ((hF.differentiable one_ne_zero) (i.insertNth t y)).hasFDerivAt.comp_hasDerivAt t ?_
      rw [hasDerivAt_pi]
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · simp_rw [Fin.insertNth_apply_same, Pi.single_eq_same]; exact hasDerivAt_id _
      · simp_rw [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne i k)]
        exact hasDerivAt_const _ _
    have hFy'_cont : Continuous fun t => fderiv ℝ F (i.insertNth t y) (Pi.single i 1) :=
      hCont_full.comp (Continuous.finInsertNth (A := fun _ => ℝ) i continuous_id continuous_const)
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFy_deriv t)
        (hFy'_cont.intervalIntegrable 0 1)]
    have hperFy : Fy 1 = Fy 0 := by
      have hper_apply := hF_per (Pi.single i 1) (i.insertNth (0 : ℝ) y)
      change F (i.insertNth (1 : ℝ) y) = F (i.insertNth (0 : ℝ) y)
      convert hper_apply using 2
      ext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · simp
      · simp [Fin.succAbove_ne]
    linarith
  simp_rw [hzero]; simp

private theorem integral_partialDeriv_eq_zero_c1 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfp : IsPeriodic f) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x) = 0 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have hdiff (x : Fin d → ℝ) :
      fderiv ℝ (f ∘ e) x (Pi.single i 1) = partialDeriv i f (e x) :=
    congrArg (fun A : (Fin d → ℝ) →L[ℝ] ℝ => A (Pi.single i 1))
      (((hf.differentiable one_ne_zero (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv)
  rw [← (toLp_cell_measurePreserving d).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (partialDeriv i f)]
  change (∫ x in piCell d, partialDeriv i f (e x)) = 0
  simp_rw [← hdiff]
  exact integral_pi_partialDeriv_eq_zero_c1 _ (hf.comp e.contDiff) (fun k x => hfp k (e x)) i

private theorem euclideanCell_measurableSet (d : ℕ) : MeasurableSet (euclideanCell d) :=
  (MeasurableSet.univ_pi' (fun _ : Fin d => (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))))
    |>.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

private theorem volume_euclideanCell_eq_one (d : ℕ) : volume (euclideanCell d) = 1 := by
  have hmp := torusQuotient_measurePreserving d
  have h := hmp.measure_preimage
    (MeasurableSet.univ : MeasurableSet (univ : Set _)).nullMeasurableSet
  rw [preimage_univ, Measure.restrict_apply_univ] at h
  simpa [torusMeasure] using h

private theorem integral_const_euclideanCell (d : ℕ) (c : ℝ) :
    (∫ _ in euclideanCell d, c) = c := by
  rw [setIntegral_const, Measure.real, volume_euclideanCell_eq_one, ENNReal.toReal_one, one_smul]

private theorem cell_integral_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x + g x)) =
      (∫ x in euclideanCell d, f x) + ∫ x in euclideanCell d, g x :=
  integral_add (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private theorem cell_integral_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in euclideanCell d, (f x - g x)) =
      (∫ x in euclideanCell d, f x) - ∫ x in euclideanCell d, g x :=
  integral_sub (integrableOn_euclideanCell hf) (integrableOn_euclideanCell hg)

private theorem cell_integral_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in euclideanCell d, ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in euclideanCell d, f i x := by
  simpa only [Finset.sum_apply] using
    MeasureTheory.integral_finsetSum s (fun i hi => integrableOn_euclideanCell (hf i hi))

private theorem partialDeriv_mul_at {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin d) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem periodic_ibp_c1 {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hfp : IsPeriodic f) (hgp : IsPeriodic g) (i : Fin d) :
    (∫ x in euclideanCell d, partialDeriv i f x * g x) =
      -(∫ x in euclideanCell d, f x * partialDeriv i g x) := by
  have hprod : IsPeriodic (fun x => f x * g x) := fun k x => by
    dsimp only; rw [hfp k x, hgp k x]
  have hz := integral_partialDeriv_eq_zero_c1 (hf.mul hg) hprod i
  have hmul (x : EuclideanSpace ℝ (Fin d)) :
      partialDeriv i (fun y => f y * g y) x =
        partialDeriv i f x * g x + f x * partialDeriv i g x :=
    partialDeriv_mul_at (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x) i
  simp_rw [hmul] at hz
  have hdf : Continuous (partialDeriv i f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdg : Continuous (partialDeriv i g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  rw [cell_integral_add (by fun_prop) (by fun_prop)] at hz
  linarith

private theorem integrable_uncurry_time_cell {d : ℕ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.1 p.2) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (euclideanCell d))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (euclideanCell d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_euclideanCell_eq_one]; exact ENNReal.one_lt_top⟩
  let Kx : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hKx : IsCompact Kx :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  have hK : IsCompact (Icc (0 : ℝ) (max 0 T) ×ˢ Kx) := isCompact_Icc.prod hKx
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.norm.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (euclideanCell_measurableSet d))]
    with p hp
  refine hM ⟨p, ⟨⟨hp.1.1.le, hp.1.2.trans (le_max_right 0 T)⟩, ?_⟩, rfl⟩
  exact ⟨WithLp.ofLp p.2, fun i _ => ⟨(hp.2 i).1.le, (hp.2 i).2⟩, rfl⟩

private theorem integrableOn_time_cell {d : ℕ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.1 p.2) :
    IntegrableOn (fun t => ∫ x in euclideanCell d, f t x) (Ioc 0 T) :=
  (integrable_uncurry_time_cell hf).integral_prod_left

private theorem fubini_time_cell {d : ℕ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.1 p.2) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d, f t x) =
      ∫ x in euclideanCell d, ∫ t in Ioc 0 T, f t x := by
  have hint := integrable_uncurry_time_cell (T := T) hf
  exact (integral_prod _ hint).symm.trans (integral_prod_symm _ hint)

private theorem time_cell_integral_add {d : ℕ} {T : ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.1 p.2)
    (hg : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => g p.1 p.2) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (f t x + g t x)) =
      (∫ t in Ioc 0 T, ∫ x in euclideanCell d, f t x) +
        ∫ t in Ioc 0 T, ∫ x in euclideanCell d, g t x := by
  have hfg : ∀ t, (∫ x in euclideanCell d, (f t x + g t x)) =
      (∫ x in euclideanCell d, f t x) + ∫ x in euclideanCell d, g t x := fun t =>
    cell_integral_add (hf.comp (continuous_const.prodMk continuous_id))
      (hg.comp (continuous_const.prodMk continuous_id))
  simp_rw [hfg]
  exact integral_add (integrableOn_time_cell hf) (integrableOn_time_cell hg)

private theorem time_cell_integral_sub {d : ℕ} {T : ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.1 p.2)
    (hg : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => g p.1 p.2) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (f t x - g t x)) =
      (∫ t in Ioc 0 T, ∫ x in euclideanCell d, f t x) -
        ∫ t in Ioc 0 T, ∫ x in euclideanCell d, g t x := by
  have hfg : ∀ t, (∫ x in euclideanCell d, (f t x - g t x)) =
      (∫ x in euclideanCell d, f t x) - ∫ x in euclideanCell d, g t x := fun t =>
    cell_integral_sub (hf.comp (continuous_const.prodMk continuous_id))
      (hg.comp (continuous_const.prodMk continuous_id))
  simp_rw [hfg]
  exact integral_sub (integrableOn_time_cell hf) (integrableOn_time_cell hg)

private theorem time_cell_integral_mono {d : ℕ} {T : ℝ}
    {f g f' g' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf' : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => f' p.1 p.2)
    (hg' : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => g' p.1 p.2)
    (heqf : ∀ t ∈ Ioc 0 T, ∀ x, f t x = f' t x)
    (heqg : ∀ t ∈ Ioc 0 T, ∀ x, g t x = g' t x)
    (hle : ∀ t ∈ Ioc 0 T, ∀ x, f t x ≤ g t x) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d, f t x) ≤
      ∫ t in Ioc 0 T, ∫ x in euclideanCell d, g t x := by
  have hcf : (∫ t in Ioc 0 T, ∫ x in euclideanCell d, f t x) =
      ∫ t in Ioc 0 T, ∫ x in euclideanCell d, f' t x :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      integral_congr_ae (Eventually.of_forall fun x => heqf t ht x)
  have hcg : (∫ t in Ioc 0 T, ∫ x in euclideanCell d, g t x) =
      ∫ t in Ioc 0 T, ∫ x in euclideanCell d, g' t x :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      integral_congr_ae (Eventually.of_forall fun x => heqg t ht x)
  rw [hcf, hcg]
  refine integral_mono_ae (integrableOn_time_cell hf') (integrableOn_time_cell hg') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine integral_mono_ae
    (integrableOn_euclideanCell (hf'.comp (continuous_const.prodMk continuous_id)))
    (integrableOn_euclideanCell (hg'.comp (continuous_const.prodMk continuous_id))) ?_
  filter_upwards with x
  rw [← heqf t ht x, ← heqg t ht x]
  exact hle t ht x

/-! ### Private space-time calculus and chain-rule lemmas -/

private theorem hasDerivAt_time_slice {d : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => A s x) (fderiv ℝ (Function.uncurry A) (t, x) (1, 0)) t := by
  have h := (hA.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h

private theorem continuous_time_deriv {d : ℕ} {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => deriv (fun s => A s p.2) p.1) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => deriv (fun s => A s p.2) p.1) =
      fun p => fderiv ℝ (Function.uncurry A) p (1, 0) :=
    funext fun ⟨t, x⟩ => (hasDerivAt_time_slice hA t x).deriv
  rw [heq]
  exact (hA.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem contDiff_space_partialDeriv {d : ℕ} {n : ℕ∞ω}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ContDiff ℝ (n + 1) (Function.uncurry A)) (i : Fin d) :
    ContDiff ℝ n (Function.uncurry fun t x => partialDeriv i (A t) x) := by
  have heq : (Function.uncurry fun t x => partialDeriv i (A t) x) =
      fun p => fderiv ℝ (Function.uncurry A) p (0, EuclideanSpace.single i 1) := by
    ext ⟨t, x⟩
    have hcomp : HasFDerivAt (A t)
        ((fderiv ℝ (Function.uncurry A) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      ((hA.of_le (by simp)).differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    dsimp only [Function.uncurry, partialDeriv]
    rw [hcomp.fderiv]; rfl
  rw [heq]
  exact (hA.fderiv_right (le_refl _)).clm_apply contDiff_const

private theorem continuous_space_partialDeriv {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ContDiff ℝ 2 (Function.uncurry A)) (i : Fin d) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => partialDeriv i (A p.1) p.2) :=
  (contDiff_space_partialDeriv (n := 1) hA i).continuous

private theorem continuous_space_partialDeriv2 {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ContDiff ℝ 2 (Function.uncurry A)) (i j : Fin d) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      partialDeriv i (partialDeriv j (A p.1)) p.2) := by
  have hd1 := contDiff_space_partialDeriv (n := 1) hA j
  exact (contDiff_space_partialDeriv (n := 0) (by simpa using hd1) i).continuous

private theorem partialDeriv_sub_at {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin d) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg, sub_apply]

private theorem partialDeriv_comp_scalar {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y => φ (f y)) x = deriv φ (f x) * partialDeriv i f x := by
  have hcomp := ((hφ.differentiable one_ne_zero (f x)).hasDerivAt.comp_hasFDerivAt x
    (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ f) x (EuclideanSpace.single i 1) = _
  rw [hcomp]
  simp [partialDeriv]

private theorem partialDeriv2_comp_scalar {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv i (fun y => φ (f y))) x =
      deriv (deriv φ) (f x) * (partialDeriv i f x) ^ 2 +
        deriv φ (f x) * partialDeriv i (partialDeriv i f) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ : ContDiff ℝ 1 (deriv φ) := (hφ : ContDiff ℝ (1 + 1) φ).deriv'
  have hdf : ContDiff ℝ 1 (partialDeriv i f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have heq : partialDeriv i (fun y => φ (f y)) = fun y => deriv φ (f y) * partialDeriv i f y :=
    funext (partialDeriv_comp_scalar hf1 hφ1 i)
  have hdφf : DifferentiableAt ℝ (fun y => deriv φ (f y)) x :=
    (hdφ.comp hf1).differentiable one_ne_zero x
  rw [heq, partialDeriv_mul_at hdφf (hdf.differentiable one_ne_zero x) i,
    partialDeriv_comp_scalar hf1 hdφ i x]
  ring

private theorem hj_comp_identity {d : ℕ} {T : ℝ}
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {F φ : ℝ → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x))
    (hφ : ContDiff ℝ 2 φ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    -deriv (fun s => φ (u s x)) t -
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => φ (u t y))) x) +
      (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (fun y => φ (u t y)) x) =
      F (m t x) * deriv φ (u t x) +
        (-deriv (deriv φ) (u t x) + deriv φ (u t x) / 2) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) := by
  have hut : ContDiff ℝ 2 (u t) :=
    (hu_reg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hut_t : DifferentiableAt ℝ (fun s => u s x) t :=
    (hasDerivAt_time_slice (hu_reg.of_le (by simp)) t x).differentiableAt
  have hdt : deriv (fun s => φ (u s x)) t = deriv φ (u t x) * deriv (fun s => u s x) t :=
    (((hφ.of_le (by norm_num)).differentiable one_ne_zero (u t x)).hasDerivAt.comp t
      hut_t.hasDerivAt).deriv
  have hd1 (i : Fin d) :=
    partialDeriv_comp_scalar (hut.of_le (by norm_num)) (hφ.of_le (by norm_num)) i x
  have hd2 (i : Fin d) := partialDeriv2_comp_scalar hut hφ i x
  rw [hdt, ← hhj t ht x]
  simp_rw [hd1, hd2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum2 : (∑ i : Fin d, partialDeriv i (u t) x * (deriv φ (u t x) * partialDeriv i (u t) x)) =
      deriv φ (u t x) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum2]; ring

private theorem fp_comp_identity {d : ℕ} {T : ℝ}
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ψ : ℝ → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_reg : ContDiff ℝ ∞ (Function.uncurry m))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    (hψ : ContDiff ℝ 2 ψ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => ψ (m s x)) t -
      (∑ i : Fin d, partialDeriv i (fun y => ψ (m t y) * partialDeriv i (u t) y) x) -
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m t y))) x) =
      -deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) -
        (ψ (m t x) - deriv ψ (m t x) * m t x) *
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) := by
  have hut : ContDiff ℝ 2 (u t) :=
    (hu_reg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hmt : ContDiff ℝ 2 (m t) :=
    (hm_reg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hmt_t : DifferentiableAt ℝ (fun s => m s x) t :=
    (hasDerivAt_time_slice (hm_reg.of_le (by simp)) t x).differentiableAt
  have hdt : deriv (fun s => ψ (m s x)) t = deriv ψ (m t x) * deriv (fun s => m s x) t :=
    (((hψ.of_le (by norm_num)).differentiable one_ne_zero (m t x)).hasDerivAt.comp t
      hmt_t.hasDerivAt).deriv
  have hdu_c1 (i : Fin d) : ContDiff ℝ 1 (partialDeriv i (u t)) :=
    (hut.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hψm_diff : DifferentiableAt ℝ (fun y => ψ (m t y)) x :=
    ((hψ.of_le (by norm_num)).comp (hmt.of_le (by norm_num))).differentiable one_ne_zero x
  have hdiv_ψ (i : Fin d) :
      partialDeriv i (fun y => ψ (m t y) * partialDeriv i (u t) y) x =
        deriv ψ (m t x) * partialDeriv i (m t) x * partialDeriv i (u t) x +
          ψ (m t x) * partialDeriv i (partialDeriv i (u t)) x := by
    rw [partialDeriv_mul_at hψm_diff ((hdu_c1 i).differentiable one_ne_zero x) i,
      partialDeriv_comp_scalar (hmt.of_le (by norm_num)) (hψ.of_le (by norm_num)) i x]
  have hdiv_m (i : Fin d) :
      partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x =
        partialDeriv i (m t) x * partialDeriv i (u t) x +
          m t x * partialDeriv i (partialDeriv i (u t)) x :=
    partialDeriv_mul_at ((hmt.of_le (by norm_num)).differentiable one_ne_zero x)
      ((hdu_c1 i).differentiable one_ne_zero x) i
  have hd2 (i : Fin d) := partialDeriv2_comp_scalar hmt hψ i x
  have hfp_eq : deriv (fun s => m s x) t =
      (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) +
        (∑ i : Fin d, (partialDeriv i (m t) x * partialDeriv i (u t) x +
          m t x * partialDeriv i (partialDeriv i (u t)) x)) := by
    have h := hfp t ht x; simp_rw [hdiv_m] at h; linarith
  rw [hdt, hfp_eq]
  simp_rw [hdiv_ψ, hd2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : (∑ i : Fin d, deriv ψ (m t x) * partialDeriv i (m t) x * partialDeriv i (u t) x) =
      deriv ψ (m t x) * (∑ i : Fin d, partialDeriv i (m t) x * partialDeriv i (u t) x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

private theorem fp_diff_comp_identity {d : ℕ} {T : ℝ}
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ψ : ℝ → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_reg : ContDiff ℝ ∞ (Function.uncurry m))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    (hψ : ContDiff ℝ 2 ψ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => ψ (m s x) - ψ (m 0 x)) t -
      (∑ i : Fin d,
        partialDeriv i (fun y => (ψ (m t y) - ψ (m 0 y)) * partialDeriv i (u t) y) x) -
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m t y) - ψ (m 0 y))) x) =
    (∑ i : Fin d, partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u t) y) x) +
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m 0 y))) x) -
      deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) -
      (ψ (m t x) - deriv ψ (m t x) * m t x) *
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) := by
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu_reg.of_le (by simp)
  have hm2 : ContDiff ℝ 2 (Function.uncurry m) := hm_reg.of_le (by simp)
  have hdt : deriv (fun s => ψ (m s x) - ψ (m 0 x)) t = deriv (fun s => ψ (m s x)) t := by
    have hd1 := ((hψ.of_le (by norm_num)).differentiable one_ne_zero (m t x)).hasDerivAt.comp t
      (hasDerivAt_time_slice (hm2.of_le (by norm_num)) t x)
    exact (hd1.sub_const (ψ (m 0 x))).deriv.trans hd1.deriv.symm
  have hψm : ContDiff ℝ 2 (fun y => ψ (m t y)) :=
    hψ.comp (hm2.comp (contDiff_const.prodMk contDiff_id))
  have hψm0 : ContDiff ℝ 2 (fun y => ψ (m 0 y)) :=
    hψ.comp (hm2.comp (contDiff_const.prodMk contDiff_id))
  have hdu (i : Fin d) : ContDiff ℝ 1 (partialDeriv i (u t)) :=
    ((hu2.comp (contDiff_const.prodMk contDiff_id)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiff_const
  have hdiv (i : Fin d) :
      partialDeriv i (fun y => (ψ (m t y) - ψ (m 0 y)) * partialDeriv i (u t) y) x =
        partialDeriv i (fun y => ψ (m t y) * partialDeriv i (u t) y) x -
          partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u t) y) x := by
    have heq : (fun y => (ψ (m t y) - ψ (m 0 y)) * partialDeriv i (u t) y) =
        fun y => ψ (m t y) * partialDeriv i (u t) y - ψ (m 0 y) * partialDeriv i (u t) y :=
      funext fun y => sub_mul _ _ _
    rw [heq]
    exact partialDeriv_sub_at
      (((hψm.of_le (by norm_num)).mul (hdu i)).differentiable one_ne_zero x)
      (((hψm0.of_le (by norm_num)).mul (hdu i)).differentiable one_ne_zero x) i
  have hd1 (i : Fin d) : partialDeriv i (fun y => ψ (m t y) - ψ (m 0 y)) =
      fun y => partialDeriv i (fun z => ψ (m t z)) y - partialDeriv i (fun z => ψ (m 0 z)) y :=
    funext fun y => partialDeriv_sub_at ((hψm.of_le (by norm_num)).differentiable one_ne_zero y)
      ((hψm0.of_le (by norm_num)).differentiable one_ne_zero y) i
  have hd2 (i : Fin d) :
      partialDeriv i (partialDeriv i (fun y => ψ (m t y) - ψ (m 0 y))) x =
        partialDeriv i (partialDeriv i (fun z => ψ (m t z))) x -
          partialDeriv i (partialDeriv i (fun z => ψ (m 0 z))) x := by
    rw [hd1 i]
    exact partialDeriv_sub_at
      (((hψm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero x)
      (((hψm0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero x) i
  have hfp_ψ := fp_comp_identity hu_reg hm_reg hfp hψ ht x
  rw [hdt]; simp_rw [hdiv, hd2, Finset.sum_sub_distrib]; linarith

/-! ### Master space-time adjoint pairing lemma -/

private theorem space_time_adjoint_pairing {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u A B : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hA : ContDiff ℝ 2 (Function.uncurry A))
    (hB : ContDiff ℝ 2 (Function.uncurry B))
    (hA_per : ∀ t ∈ Icc 0 T, IsPeriodic (A t))
    (hB_per : ∀ t ∈ Icc 0 T, IsPeriodic (B t)) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      ((-deriv (fun s => A s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (A t)) x) +
        (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (A t) x)) * B t x -
       (deriv (fun s => B s x) t -
        (∑ i : Fin d, partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x) -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (B t)) x)) * A t x)) =
      ∫ x in euclideanCell d, (A 0 x * B 0 x - A T x * B T x) := by
  have h_inner : ∀ t ∈ Ioc 0 T,
      (∫ x in euclideanCell d,
        ((-deriv (fun s => A s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (A t)) x) +
          (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (A t) x)) * B t x -
         (deriv (fun s => B s x) t -
          (∑ i : Fin d, partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (B t)) x)) * A t x)) =
      ∫ x in euclideanCell d,
        (-deriv (fun s => A s x) t * B t x - deriv (fun s => B s x) t * A t x) := by
    intro t ht
    have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hAt : ContDiff ℝ 2 (A t) := hA.comp (contDiff_const.prodMk contDiff_id)
    have hBt : ContDiff ℝ 2 (B t) := hB.comp (contDiff_const.prodMk contDiff_id)
    have hut : ContDiff ℝ 2 (u t) :=
      (hu_reg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hAtc : Continuous (A t) := hAt.continuous
    have hBtc : Continuous (B t) := hBt.continuous
    have hdtA : Continuous (fun x => deriv (fun s => A s x) t) :=
      (continuous_time_deriv (hA.of_le (by norm_num))).comp (continuous_const.prodMk continuous_id)
    have hdtB : Continuous (fun x => deriv (fun s => B s x) t) :=
      (continuous_time_deriv (hB.of_le (by norm_num))).comp (continuous_const.prodMk continuous_id)
    have hd1A (i : Fin d) : ContDiff ℝ 1 (partialDeriv i (A t)) :=
      (hAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hd1B (i : Fin d) : ContDiff ℝ 1 (partialDeriv i (B t)) :=
      (hBt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hd1u (i : Fin d) : ContDiff ℝ 1 (partialDeriv i (u t)) :=
      (hut.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hd1Ac (i : Fin d) : Continuous (partialDeriv i (A t)) := (hd1A i).continuous
    have hd1uc (i : Fin d) : Continuous (partialDeriv i (u t)) := (hd1u i).continuous
    have hd2A (i : Fin d) : Continuous (partialDeriv i (partialDeriv i (A t))) :=
      ((hd1A i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hd2B (i : Fin d) : Continuous (partialDeriv i (partialDeriv i (B t))) :=
      ((hd1B i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdivB (i : Fin d) :
        Continuous (partialDeriv i (fun y => B t y * partialDeriv i (u t) y)) :=
      ((((hBt.of_le (by norm_num)).mul (hd1u i)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)
    have hsplit : ∀ x,
        ((-deriv (fun s => A s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (A t)) x) +
          (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (A t) x)) * B t x -
         (deriv (fun s => B s x) t -
          (∑ i : Fin d, partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (B t)) x)) * A t x) =
        (-deriv (fun s => A s x) t * B t x - deriv (fun s => B s x) t * A t x) +
          ∑ i : Fin d,
            (-partialDeriv i (partialDeriv i (A t)) x * B t x +
              partialDeriv i (partialDeriv i (B t)) x * A t x +
              partialDeriv i (u t) x * partialDeriv i (A t) x * B t x +
              partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x * A t x) := by
      intro x
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      ring
    simp_rw [hsplit]
    rw [cell_integral_add (by fun_prop) (by fun_prop),
      cell_integral_sum _ (fun i _ => by fun_prop)]
    suffices hsum0 : (∑ i : Fin d, ∫ x in euclideanCell d,
        (-partialDeriv i (partialDeriv i (A t)) x * B t x +
          partialDeriv i (partialDeriv i (B t)) x * A t x +
          partialDeriv i (u t) x * partialDeriv i (A t) x * B t x +
          partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x * A t x)) = 0 by
      linarith
    refine Finset.sum_eq_zero fun i _ => ?_
    have hibp1 := periodic_ibp_c1 (hd1A i) (hBt.of_le (by norm_num))
      ((hA_per t ht').partialDeriv i) (hB_per t ht') i
    have hibp2 := periodic_ibp_c1 (hd1B i) (hAt.of_le (by norm_num))
      ((hB_per t ht').partialDeriv i) (hA_per t ht') i
    have hper_Bu : IsPeriodic (fun y => B t y * partialDeriv i (u t) y) := fun k x => by
      dsimp only; rw [hB_per t ht' k x, (hu_per t ht').partialDeriv i k x]
    have hibp3 := periodic_ibp_c1 ((hBt.of_le (by norm_num)).mul (hd1u i))
      (hAt.of_le (by norm_num)) hper_Bu (hA_per t ht') i
    rw [cell_integral_add (by fun_prop) (by fun_prop),
      cell_integral_add (by fun_prop) (by fun_prop), cell_integral_add (by fun_prop) (by fun_prop)]
    have hneg1 : (∫ x in euclideanCell d, -partialDeriv i (partialDeriv i (A t)) x * B t x) =
        -(∫ x in euclideanCell d, partialDeriv i (partialDeriv i (A t)) x * B t x) := by
      simp_rw [neg_mul]; exact integral_neg _
    have hcomm1 : (∫ x in euclideanCell d, partialDeriv i (B t) x * partialDeriv i (A t) x) =
        ∫ x in euclideanCell d, partialDeriv i (A t) x * partialDeriv i (B t) x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have hcomm2 : (∫ x in euclideanCell d,
        partialDeriv i (u t) x * partialDeriv i (A t) x * B t x) =
        ∫ x in euclideanCell d, (B t x * partialDeriv i (u t) x) * partialDeriv i (A t) x :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioc h_inner]
  have hcA := continuous_time_deriv (hA.of_le (by norm_num))
  have hcB := continuous_time_deriv (hB.of_le (by norm_num))
  have hAc : Continuous (fun p : ℝ × _ => A p.1 p.2) := hA.continuous
  have hBc : Continuous (fun p : ℝ × _ => B p.1 p.2) := hB.continuous
  have hcont_time : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      -deriv (fun s => A s p.2) p.1 * B p.1 p.2 -
        deriv (fun s => B s p.2) p.1 * A p.1 p.2) := by fun_prop
  rw [fubini_time_cell hcont_time]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hderiv_prod : ∀ t : ℝ, HasDerivAt (fun s => -(A s x * B s x))
      (-deriv (fun s => A s x) t * B t x - deriv (fun s => B s x) t * A t x) t := by
    intro t
    have hdA := hasDerivAt_time_slice (hA.of_le (by norm_num)) t x
    have hdB := hasDerivAt_time_slice (hB.of_le (by norm_num)) t x
    convert (hdA.mul hdB).neg using 1
    rw [hdA.deriv, hdB.deriv]; ring
  have hcont_slice : Continuous (fun t =>
      -deriv (fun s => A s x) t * B t x - deriv (fun s => B s x) t * A t x) :=
    hcont_time.comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_prod t)
      (hcont_slice.intervalIntegrable 0 T)]
  ring

/-! ### Lemma 6.15: Porretta auxiliary cross-identity -/

/-- **Porretta's auxiliary cross-identity** (Gomes–Pimentel–Voskanyan 2016, Lemma 6.15, p. 68).

For any smooth, spatially $\mathbb{Z}^d$-periodic solution $(u, m)$ of the viscous quadratic
mean-field game system ($\epsilon = 1$, $V = 0$) on $[0, T] \times \mathbb{R}^d$ with initial
density $m_0$ and terminal value $u_T$, and any $C^2$ scalar functions $\phi, \psi$, testing the
equation for $\phi(u) - \phi(u_T)$ against $\psi(m) - \psi(m_0)$ and integrating by parts in space
and time yields the symmetric cross identity. Compared with the prose in the proof on p. 68, only
$C^2$ regularity of $\phi$ and $\psi$ is required (neither convexity nor monotonicity enters the
identity). -/
theorem porretta_cross_identity
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m₀ u_T : EuclideanSpace ℝ (Fin d) → ℝ}
    {F φ ψ : ℝ → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_reg : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hm₀ : ∀ x, m 0 x = m₀ x)
    (hu_T : ∀ x, u T x = u_T x)
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      ((∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => φ (u_T y))) x) -
        (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (fun y => φ (u_T y)) x) +
        F (m t x) * deriv φ (u t x) +
        (-deriv (deriv φ) (u t x) + deriv φ (u t x) / 2) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) *
        (ψ (m t x) - ψ (m₀ x))) =
    ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      ((∑ i : Fin d, partialDeriv i (fun y => ψ (m₀ y) * partialDeriv i (u t) y) x) +
        (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m₀ y))) x) -
        deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) -
        (ψ (m t x) - deriv ψ (m t x) * m t x) *
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x)) *
        (φ (u t x) - φ (u_T x)) := by
  have hm₀_eq : m₀ = m 0 := (funext hm₀).symm
  have huT_eq : u_T = u T := (funext hu_T).symm
  subst hm₀_eq huT_eq
  let A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => φ (u t x) - φ (u T x)
  let B : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => ψ (m t x) - ψ (m 0 x)
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu_reg.of_le (by simp)
  have hm2 : ContDiff ℝ 2 (Function.uncurry m) := hm_reg.of_le (by simp)
  have hA : ContDiff ℝ 2 (Function.uncurry A) :=
    (hφ.comp hu2).sub (hφ.comp (hu2.comp (contDiff_const.prodMk contDiff_snd)))
  have hB : ContDiff ℝ 2 (Function.uncurry B) :=
    (hψ.comp hm2).sub (hψ.comp (hm2.comp (contDiff_const.prodMk contDiff_snd)))
  have hA_per : ∀ t ∈ Icc 0 T, IsPeriodic (A t) := fun t ht k x => by
    dsimp only [A]; rw [hu_per t ht k x, hu_per T (right_mem_Icc.mpr hT.le) k x]
  have hB_per : ∀ t ∈ Icc 0 T, IsPeriodic (B t) := fun t ht k x => by
    dsimp only [B]; rw [hm_per t ht k x, hm_per 0 (left_mem_Icc.mpr hT.le) k x]
  have hpair := space_time_adjoint_pairing hT hu_reg hu_per hA hB hA_per hB_per
  have h_bnd : (∫ x in euclideanCell d, (A 0 x * B 0 x - A T x * B T x)) = 0 := by simp [A, B]
  rw [h_bnd] at hpair
  have h_opA : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => A s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (A t)) x) +
        (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (A t) x) =
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => φ (u T y))) x) -
        (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (fun y => φ (u T y)) x) +
        F (m t x) * deriv φ (u t x) +
        (-deriv (deriv φ) (u t x) + deriv φ (u t x) / 2) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) := by
    intro t ht x
    have hdt : deriv (fun s => A s x) t = deriv (fun s => φ (u s x)) t := by
      have hd1 := ((hφ.of_le (by norm_num)).differentiable one_ne_zero (u t x)).hasDerivAt.comp t
        (hasDerivAt_time_slice (hu2.of_le (by norm_num)) t x)
      exact (hd1.sub_const (φ (u T x))).deriv.trans hd1.deriv.symm
    have hφu : ContDiff ℝ 2 (fun y => φ (u t y)) :=
      hφ.comp (hu2.comp (contDiff_const.prodMk contDiff_id))
    have hφuT : ContDiff ℝ 2 (fun y => φ (u T y)) :=
      hφ.comp (hu2.comp (contDiff_const.prodMk contDiff_id))
    have hd1 (i : Fin d) : partialDeriv i (A t) =
        fun y => partialDeriv i (fun z => φ (u t z)) y - partialDeriv i (fun z => φ (u T z)) y :=
      funext fun y => partialDeriv_sub_at ((hφu.of_le (by norm_num)).differentiable one_ne_zero y)
        ((hφuT.of_le (by norm_num)).differentiable one_ne_zero y) i
    have hd2 (i : Fin d) : partialDeriv i (partialDeriv i (A t)) x =
        partialDeriv i (partialDeriv i (fun z => φ (u t z))) x -
          partialDeriv i (partialDeriv i (fun z => φ (u T z))) x := by
      rw [hd1 i]
      exact partialDeriv_sub_at
        (((hφu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero x)
        (((hφuT.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero x) i
    have hhj_φ := hj_comp_identity hu_reg hhj hφ ht x
    rw [hdt]; simp_rw [hd2, hd1, mul_sub, Finset.sum_sub_distrib]; linarith
  let hjLhs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x =>
    -deriv (fun s => u s x) t - (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
      (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)
  let Lf : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x =>
    ((∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => φ (u T y))) x) -
      (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (fun y => φ (u T y)) x) +
      hjLhs t x * deriv φ (u t x) +
      (-deriv (deriv φ) (u t x) + deriv φ (u t x) / 2) *
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) * B t x
  let Rf : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x =>
    ((∑ i : Fin d, partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u t) y) x) +
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m 0 y))) x) -
      deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) -
      (ψ (m t x) - deriv ψ (m t x) * m t x) *
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x)) * A t x
  have h_congr_diff :
      (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        ((-deriv (fun s => A s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (A t)) x) +
          (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (A t) x)) * B t x -
         (deriv (fun s => B s x) t -
          (∑ i : Fin d, partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (B t)) x)) * A t x)) =
      ∫ t in Ioc 0 T, ∫ x in euclideanCell d, (Lf t x - Rf t x) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      integral_congr_ae (Eventually.of_forall fun x => by
        have ht' := Ioc_subset_Icc_self ht
        dsimp only [Lf, Rf, hjLhs]
        rw [h_opA t ht' x, fp_diff_comp_identity hu_reg hm_reg hfp hψ ht' x, hhj t ht' x])
  rw [h_congr_diff] at hpair
  have hhd1 : Continuous (deriv φ) := hφ.continuous_deriv one_le_two
  have hhd2 : Continuous (deriv (deriv φ)) :=
    (hφ : ContDiff ℝ (1 + 1) φ).deriv'.continuous_deriv_one
  have hψc : Continuous ψ := hψ.continuous
  have hψd1 : Continuous (deriv ψ) := hψ.continuous_deriv one_le_two
  have hψd2 : Continuous (deriv (deriv ψ)) :=
    (hψ : ContDiff ℝ (1 + 1) ψ).deriv'.continuous_deriv_one
  have huc : Continuous (fun p : ℝ × _ => u p.1 p.2) := hu2.continuous
  have hmc : Continuous (fun p : ℝ × _ => m p.1 p.2) := hm2.continuous
  have hAc : Continuous (fun p : ℝ × _ => A p.1 p.2) := hA.continuous
  have hBc : Continuous (fun p : ℝ × _ => B p.1 p.2) := hB.continuous
  have hdtu := continuous_time_deriv (hu2.of_le (by norm_num))
  have hd1u (i : Fin d) := continuous_space_partialDeriv hu2 i
  have hd2u (i : Fin d) := continuous_space_partialDeriv2 hu2 i i
  have hd1m (i : Fin d) := continuous_space_partialDeriv hm2 i
  have hφuT_c2 : ContDiff ℝ 2 (Function.uncurry fun (_ : ℝ) y => φ (u T y)) :=
    hφ.comp (hu2.comp (contDiff_const.prodMk contDiff_snd))
  have hψm0_c2 : ContDiff ℝ 2 (Function.uncurry fun (_ : ℝ) y => ψ (m 0 y)) :=
    hψ.comp (hm2.comp (contDiff_const.prodMk contDiff_snd))
  have hd1φuT (i : Fin d) := continuous_space_partialDeriv hφuT_c2 i
  have hd2φuT (i : Fin d) := continuous_space_partialDeriv2 hφuT_c2 i i
  have hd2ψm0 (i : Fin d) := continuous_space_partialDeriv2 hψm0_c2 i i
  have hdiv_cont (i : Fin d) :
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u p.1) y) p.2) := by
    have hprod_c1 : ContDiff ℝ (0 + 1)
        (Function.uncurry fun t y => ψ (m 0 y) * partialDeriv i (u t) y) :=
      (hψm0_c2.of_le (by norm_num)).mul (contDiff_space_partialDeriv (n := 1) hu2 i)
    exact (contDiff_space_partialDeriv (n := 0) hprod_c1 i).continuous
  rw [time_cell_integral_sub (by dsimp only [Lf, hjLhs]; fun_prop)
    (by dsimp only [Rf]; fun_prop)] at hpair
  have hL_eq : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      ((∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => φ (u T y))) x) -
        (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (fun y => φ (u T y)) x) +
        F (m t x) * deriv φ (u t x) +
        (-deriv (deriv φ) (u t x) + deriv φ (u t x) / 2) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) *
        (ψ (m t x) - ψ (m 0 x))) =
      ∫ t in Ioc 0 T, ∫ x in euclideanCell d, Lf t x :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only [Lf, B, hjLhs]; rw [hhj t (Ioc_subset_Icc_self ht) x])
  rw [hL_eq]
  exact sub_eq_zero.mp hpair

/-! ### Lemma 6.20: Reorganized Porretta cross-identity -/

/-- **Reorganized Porretta cross-identity** (Gomes–Pimentel–Voskanyan 2016, Lemma 6.20, p. 70).

Testing the equation for $\phi(u)$ against $\psi(m) - \psi(m_0)$ and the equation for
$\psi(m) - \psi(m_0)$ against $\phi(u)$, and integrating by parts in space and time, reorganizes the
Porretta cross identity so that spatial derivatives of $u_T$ disappear into the terminal-initial
boundary integral $\int_{(0, 1]^d} (\psi(m_0) - \psi(m_T))\phi(u_T)\,dx$. On printed p. 70 a line
break omitted the `+` sign before $\int_{\mathbb{T}^d} (\psi(m_0) - \psi(m_T))\phi(u_T)\,dx$; only
$C^2$ regularity of $\phi$ and $\psi$ is required. -/
theorem porretta_reorganized_cross_identity
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m₀ m_T u_T : EuclideanSpace ℝ (Fin d) → ℝ}
    {F φ ψ : ℝ → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_reg : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hm₀ : ∀ x, m 0 x = m₀ x)
    (hm_T : ∀ x, m T x = m_T x)
    (hu_T : ∀ x, u T x = u_T x)
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0)
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      F (m t x) * deriv φ (u t x) * ψ (m t x)) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (deriv φ (u t x) / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) *
        (ψ (m t x) + ψ (m₀ x))) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) *
        φ (u t x)) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      m t x * deriv (deriv ψ) (m t x) *
        (∑ i : Fin d, partialDeriv i (m t) x * partialDeriv i (u t) x) * φ (u t x)) =
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      F (m t x) * deriv φ (u t x) * ψ (m₀ x)) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (deriv (deriv φ) (u t x) * (ψ (m t x) - ψ (m₀ x)) +
        (ψ (m t x) - deriv ψ (m t x) * m t x) * deriv φ (u t x)) *
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) +
    (∫ x in euclideanCell d, (ψ (m₀ x) - ψ (m_T x)) * φ (u_T x)) +
    ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m₀ y))) x) * φ (u t x) := by
  have hm₀_eq : m₀ = m 0 := (funext hm₀).symm
  have hmT_eq : m_T = m T := (funext hm_T).symm
  have huT_eq : u_T = u T := (funext hu_T).symm
  subst hm₀_eq hmT_eq huT_eq
  let A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => φ (u t x)
  let B : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => ψ (m t x) - ψ (m 0 x)
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu_reg.of_le (by simp)
  have hm2 : ContDiff ℝ 2 (Function.uncurry m) := hm_reg.of_le (by simp)
  have hA : ContDiff ℝ 2 (Function.uncurry A) := hφ.comp hu2
  have hB : ContDiff ℝ 2 (Function.uncurry B) :=
    (hψ.comp hm2).sub (hψ.comp (hm2.comp (contDiff_const.prodMk contDiff_snd)))
  have hA_per : ∀ t ∈ Icc 0 T, IsPeriodic (A t) := fun t ht k x => by
    dsimp only [A]; rw [hu_per t ht k x]
  have hB_per : ∀ t ∈ Icc 0 T, IsPeriodic (B t) := fun t ht k x => by
    dsimp only [B]; rw [hm_per t ht k x, hm_per 0 (left_mem_Icc.mpr hT.le) k x]
  have hpair := space_time_adjoint_pairing hT hu_reg hu_per hA hB hA_per hB_per
  have h_bnd : (∫ x in euclideanCell d, (A 0 x * B 0 x - A T x * B T x)) =
      ∫ x in euclideanCell d, (ψ (m 0 x) - ψ (m T x)) * φ (u T x) :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only [A, B]; ring)
  rw [h_bnd] at hpair
  have hφc : Continuous φ := hφ.continuous
  have hhd1_c1 : ContDiff ℝ 1 (deriv φ) := (hφ : ContDiff ℝ (1 + 1) φ).deriv'
  have hhd1 : Continuous (deriv φ) := hhd1_c1.continuous
  have hhd2 : Continuous (deriv (deriv φ)) := hhd1_c1.continuous_deriv_one
  have hψc : Continuous ψ := hψ.continuous
  have hψd1_c1 : ContDiff ℝ 1 (deriv ψ) := (hψ : ContDiff ℝ (1 + 1) ψ).deriv'
  have hψd1 : Continuous (deriv ψ) := hψd1_c1.continuous
  have hψd2 : Continuous (deriv (deriv ψ)) := hψd1_c1.continuous_deriv_one
  let hjLhs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x =>
    -deriv (fun s => u s x) t - (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
      (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)
  have h_inner : ∀ t ∈ Ioc 0 T,
      (∫ x in euclideanCell d,
        ((-deriv (fun s => A s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (A t)) x) +
          (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (A t) x)) * B t x -
         (deriv (fun s => B s x) t -
          (∑ i : Fin d, partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (B t)) x)) * A t x)) =
      ∫ x in euclideanCell d,
        (((hjLhs t x * deriv φ (u t x) * ψ (m t x) +
            (deriv φ (u t x) / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) *
              (ψ (m t x) + ψ (m 0 x))) +
            deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) * φ (u t x) +
            m t x * deriv (deriv ψ) (m t x) *
              (∑ i : Fin d, partialDeriv i (m t) x * partialDeriv i (u t) x) * φ (u t x)) -
          ((hjLhs t x * deriv φ (u t x) * ψ (m 0 x) +
            (deriv (deriv φ) (u t x) * (ψ (m t x) - ψ (m 0 x)) +
              (ψ (m t x) - deriv ψ (m t x) * m t x) * deriv φ (u t x)) *
              (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) +
            (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m 0 y))) x) *
              φ (u t x))) := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    have hut : ContDiff ℝ 2 (u t) := hu2.comp (contDiff_const.prodMk contDiff_id)
    have hmt : ContDiff ℝ 2 (m t) := hm2.comp (contDiff_const.prodMk contDiff_id)
    have hm0_c2 : ContDiff ℝ 2 (m 0) := hm2.comp (contDiff_const.prodMk contDiff_id)
    have hAt : ContDiff ℝ 2 (A t) := hA.comp (contDiff_const.prodMk contDiff_id)
    have hutc : Continuous (u t) := hut.continuous
    have hmtc : Continuous (m t) := hmt.continuous
    have hm0c : Continuous (m 0) := hm0_c2.continuous
    have hdu (i : Fin d) : ContDiff ℝ 1 (partialDeriv i (u t)) :=
      (hut.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hduc (i : Fin d) : Continuous (partialDeriv i (u t)) := (hdu i).continuous
    have hd2uc (i : Fin d) : Continuous (partialDeriv i (partialDeriv i (u t))) :=
      ((hdu i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdmc (i : Fin d) : Continuous (partialDeriv i (m t)) :=
      ((hmt.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hψm0 : ContDiff ℝ 2 (fun y => ψ (m 0 y)) := hψ.comp hm0_c2
    have hdivm0c (i : Fin d) :
        Continuous (partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u t) y)) :=
      ((((hψm0.of_le (by norm_num)).mul (hdu i)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)
    have hd2ψm0c (i : Fin d) :
        Continuous (partialDeriv i (partialDeriv i (fun y => ψ (m 0 y)))) :=
      ((((hψm0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const)
    have hdtuc : Continuous (fun x => deriv (fun s => u s x) t) :=
      (continuous_time_deriv (hu2.of_le (by norm_num))).comp (continuous_const.prodMk continuous_id)
    have hibp_div : (∫ x in euclideanCell d,
        (∑ i : Fin d, partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u t) y) x) *
          φ (u t x)) =
        -(∫ x in euclideanCell d,
          deriv φ (u t x) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * ψ (m 0 x)) := by
      simp_rw [Finset.sum_mul]
      rw [cell_integral_sum _ (fun i _ => by fun_prop)]
      have h_each (i : Fin d) :
          (∫ x in euclideanCell d,
            partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u t) y) x * φ (u t x)) =
          -(∫ x in euclideanCell d,
            deriv φ (u t x) * (partialDeriv i (u t) x) ^ 2 * ψ (m 0 x)) := by
        have hper : IsPeriodic (fun y => ψ (m 0 y) * partialDeriv i (u t) y) := fun k x => by
          dsimp only; rw [hm_per 0 (left_mem_Icc.mpr hT.le) k x, (hu_per t ht').partialDeriv i k x]
        rw [periodic_ibp_c1 ((hψm0.of_le (by norm_num)).mul (hdu i))
          (hAt.of_le (by norm_num)) hper (hA_per t ht') i]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [A]
        rw [partialDeriv_comp_scalar (hut.of_le (by norm_num)) (hφ.of_le (by norm_num)) i x]
        ring
      simp_rw [h_each, Finset.sum_neg_distrib]
      congr 1
      rw [← cell_integral_sum _ (fun i _ => by fun_prop)]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [Finset.mul_sum, Finset.sum_mul])
    have hibp_lap : (∫ x in euclideanCell d,
        (ψ (m t x) - deriv ψ (m t x) * m t x) *
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * φ (u t x)) =
        ∫ x in euclideanCell d,
          (m t x * deriv (deriv ψ) (m t x) *
            (∑ i : Fin d, partialDeriv i (m t) x * partialDeriv i (u t) x) * φ (u t x) -
           (ψ (m t x) - deriv ψ (m t x) * m t x) * deriv φ (u t x) *
            (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) := by
      let W : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun y => (ψ (m t y) - deriv ψ (m t y) * m t y) * φ (u t y)
      have hW_c1 : ContDiff ℝ 1 W :=
        (((hψ.of_le (by norm_num)).comp (hmt.of_le (by norm_num))).sub
          ((hψd1_c1.comp (hmt.of_le (by norm_num))).mul (hmt.of_le (by norm_num)))).mul
          (hAt.of_le (by norm_num))
      have hWc : Continuous W := hW_c1.continuous
      have hW_per : IsPeriodic W := fun k x => by
        dsimp only [W]; rw [hm_per t ht' k x, hu_per t ht' k x]
      have hW_deriv (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
          partialDeriv i W x =
            -(m t x * deriv (deriv ψ) (m t x) * partialDeriv i (m t) x * φ (u t x)) +
              (ψ (m t x) - deriv ψ (m t x) * m t x) * deriv φ (u t x) *
                partialDeriv i (u t) x := by
        have hg_c1 : ContDiff ℝ 1 (fun y => ψ (m t y) - deriv ψ (m t y) * m t y) :=
          ((hψ.of_le (by norm_num)).comp (hmt.of_le (by norm_num))).sub
            ((hψd1_c1.comp (hmt.of_le (by norm_num))).mul (hmt.of_le (by norm_num)))
        have hψm_d : DifferentiableAt ℝ (fun y => ψ (m t y)) x :=
          ((hψ.of_le (by norm_num)).comp (hmt.of_le (by norm_num))).differentiable one_ne_zero x
        have hdψm_d : DifferentiableAt ℝ (fun y => deriv ψ (m t y)) x :=
          (hψd1_c1.comp (hmt.of_le (by norm_num))).differentiable one_ne_zero x
        have hm_d : DifferentiableAt ℝ (m t) x :=
          (hmt.of_le (by norm_num)).differentiable one_ne_zero x
        dsimp only [W]
        rw [partialDeriv_mul_at (hg_c1.differentiable one_ne_zero x)
          ((hAt.of_le (by norm_num)).differentiable one_ne_zero x) i,
          partialDeriv_sub_at hψm_d (hdψm_d.fun_mul hm_d) i,
          partialDeriv_mul_at hdψm_d hm_d i,
          partialDeriv_comp_scalar (hmt.of_le (by norm_num)) (hψ.of_le (by norm_num)) i x,
          partialDeriv_comp_scalar (hmt.of_le (by norm_num)) hψd1_c1 i x]
        dsimp only [A]
        rw [partialDeriv_comp_scalar (hut.of_le (by norm_num)) (hφ.of_le (by norm_num)) i x]
        ring
      have hsum_eq : ∀ x,
          (ψ (m t x) - deriv ψ (m t x) * m t x) *
            (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * φ (u t x) =
          ∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x * W x := fun x => by
        dsimp only [W]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hsum_eq]
      rw [cell_integral_sum _ (fun i _ => by fun_prop)]
      have h_each (i : Fin d) :
          (∫ x in euclideanCell d, partialDeriv i (partialDeriv i (u t)) x * W x) =
          ∫ x in euclideanCell d,
            (m t x * deriv (deriv ψ) (m t x) * partialDeriv i (m t) x *
              partialDeriv i (u t) x * φ (u t x) -
             (ψ (m t x) - deriv ψ (m t x) * m t x) * deriv φ (u t x) *
              (partialDeriv i (u t) x) ^ 2) := by
        rw [periodic_ibp_c1 (hdu i) hW_c1 ((hu_per t ht').partialDeriv i) hW_per i, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [hW_deriv i x]; ring
      simp_rw [h_each]
      rw [← cell_integral_sum _ (fun i _ => by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have hpt : ∀ x,
        ((-deriv (fun s => A s x) t -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (A t)) x) +
          (∑ i : Fin d, partialDeriv i (u t) x * partialDeriv i (A t) x)) * B t x -
         (deriv (fun s => B s x) t -
          (∑ i : Fin d, partialDeriv i (fun y => B t y * partialDeriv i (u t) y) x) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (B t)) x)) * A t x) =
        ((hjLhs t x * deriv φ (u t x) * ψ (m t x) +
          (deriv φ (u t x) / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) *
            (ψ (m t x) - ψ (m 0 x)) +
          deriv (deriv ψ) (m t x) * (∑ i : Fin d, (partialDeriv i (m t) x) ^ 2) * φ (u t x) -
          hjLhs t x * deriv φ (u t x) * ψ (m 0 x) -
          deriv (deriv φ) (u t x) * (ψ (m t x) - ψ (m 0 x)) *
            (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) -
          (∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => ψ (m 0 y))) x) * φ (u t x)) -
         (∑ i : Fin d, partialDeriv i (fun y => ψ (m 0 y) * partialDeriv i (u t) y) x) *
          φ (u t x)) +
         (ψ (m t x) - deriv ψ (m t x) * m t x) *
          (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) * φ (u t x) := by
      intro x
      have h1 := hj_comp_identity hu_reg hhj hφ ht' x
      have h2 := fp_diff_comp_identity hu_reg hm_reg hfp hψ ht' x
      dsimp only [A, B, hjLhs] at h1 h2 ⊢
      rw [h1, h2, ← hhj t ht' x]; ring
    simp_rw [hpt]
    rw [cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop),
      cell_integral_sub (by dsimp only [hjLhs]; fun_prop) (by fun_prop),
      hibp_div, hibp_lap, sub_neg_eq_add,
      ← cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop),
      ← cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  rw [setIntegral_congr_fun measurableSet_Ioc h_inner] at hpair
  have huc : Continuous (fun p : ℝ × _ => u p.1 p.2) := hu2.continuous
  have hmc : Continuous (fun p : ℝ × _ => m p.1 p.2) := hm2.continuous
  have hm0c : Continuous (fun p : ℝ × _ => m 0 p.2) :=
    hm2.continuous.comp (continuous_const.prodMk continuous_snd)
  have hdtu := continuous_time_deriv (hu2.of_le (by norm_num))
  have hd1u (i : Fin d) := continuous_space_partialDeriv hu2 i
  have hd2u (i : Fin d) := continuous_space_partialDeriv2 hu2 i i
  have hd1m (i : Fin d) := continuous_space_partialDeriv hm2 i
  have hψm0_c2 : ContDiff ℝ 2 (Function.uncurry fun (_ : ℝ) y => ψ (m 0 y)) :=
    hψ.comp (hm2.comp (contDiff_const.prodMk contDiff_snd))
  have hd2ψm0 (i : Fin d) := continuous_space_partialDeriv2 hψm0_c2 i i
  rw [time_cell_integral_sub (by dsimp only [hjLhs]; fun_prop) (by dsimp only [hjLhs]; fun_prop),
    time_cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop),
    time_cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop),
    time_cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop),
    time_cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop),
    time_cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop)] at hpair
  have h1_eq : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      F (m t x) * deriv φ (u t x) * ψ (m t x)) =
      ∫ t in Ioc 0 T, ∫ x in euclideanCell d, hjLhs t x * deriv φ (u t x) * ψ (m t x) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only [hjLhs]; rw [hhj t (Ioc_subset_Icc_self ht) x])
  have h5_eq : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      F (m t x) * deriv φ (u t x) * ψ (m 0 x)) =
      ∫ t in Ioc 0 T, ∫ x in euclideanCell d, hjLhs t x * deriv φ (u t x) * ψ (m 0 x) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only [hjLhs]; rw [hhj t (Ioc_subset_Icc_self ht) x])
  rw [h1_eq, h5_eq]; linarith

/-! ### Corollary 6.16: Polynomial Porretta cross-estimate -/

private theorem isLocalMin_deriv2_nonneg {φ φ' φ'' : ℝ → ℝ} (hmin : IsLocalMin φ 0)
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hc : Continuous φ'') : 0 ≤ φ'' 0 := by
  by_contra hneg
  have h0 : φ' 0 = 0 := hmin.hasDerivAt_eq_zero (h1 0)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge hneg)))
  have hmem : ∀ t ∈ Ioo (-ε) ε, dist t 0 < ε := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ht
  have hanti : StrictAntiOn φ' (Ioo (-ε) ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t _ => (h2 t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht; rw [(h2 t).deriv]; exact hall (hmem t ht)
  have hneg' : ∀ t ∈ Ioo 0 ε, φ' t < 0 := fun t ht => by
    simpa [h0] using hanti ⟨by linarith, hε⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
  have hφanti : StrictAntiOn φ (Ico 0 ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ico] at ht; rw [(h1 t).deriv]; exact hneg' t ht
  obtain ⟨η, hη, hmin'⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨t, ht0, htε, htη⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t < η :=
    ⟨(ε ⊓ η) / 2, by positivity, by linarith [inf_le_left (a := ε) (b := η)],
      by linarith [inf_le_right (a := ε) (b := η)]⟩
  have hgt := hφanti ⟨le_rfl, hε⟩ ⟨ht0.le, htε⟩ ht0
  have hge := hmin' (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htη)
  linarith

private theorem periodic_hj_ge_one {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {u_T : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : ℝ → ℝ} (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x)
    (hF_nonneg : ∀ z, 0 ≤ z → 0 ≤ F z)
    (hu_T : ∀ x, u T x = u_T x)
    (huT_ge_one : ∀ x, 1 ≤ u_T x)
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x)) :
    ∀ t ∈ Icc 0 T, ∀ x, 1 ≤ u t x := by
  suffices hε_bound : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc 0 T, ∀ x, 1 ≤ u t x + ε * (T - t) by
    intro t ht x
    by_contra hlt; replace hlt := not_le.mp hlt
    have hε : 0 < (1 - u t x) / (2 * T) := div_pos (by linarith) (by positivity)
    have h1 := hε_bound _ hε t ht x
    have h2 : (1 - u t x) / (2 * T) * (T - t) ≤ (1 - u t x) / 2 := by
      calc (1 - u t x) / (2 * T) * (T - t)
          ≤ (1 - u t x) / (2 * T) * T := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hε.le
        _ = (1 - u t x) / 2 := by field_simp [hT.ne']
    linarith
  intro ε hε
  let w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => u p.1 p.2 + ε * (T - p.1)
  have hw_cont : Continuous w :=
    hu_reg.continuous.add (continuous_const.mul (continuous_const.sub continuous_fst))
  let Kx : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Kx) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous)
  have hKne : (Icc (0 : ℝ) T ×ˢ Kx).Nonempty :=
    ⟨(T, 0), right_mem_Icc.mpr hT.le, ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, _⟩, hminK⟩ := hK.exists_isMinOn hKne hw_cont.continuousOn
  have hmin_all : ∀ t ∈ Icc 0 T, ∀ x, w (t₀, x₀) ≤ w (t, x) := by
    intro t ht x
    let k : Fin d → ℤ := fun i => -⌊x i⌋
    let x' : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i => (k i : ℝ))
    have hx' : x' ∈ Kx := by
      refine ⟨WithLp.ofLp x', fun i _ => ?_, rfl⟩
      change 0 ≤ x i + ((-⌊x i⌋ : ℤ) : ℝ) ∧ x i + ((-⌊x i⌋ : ℤ) : ℝ) ≤ 1
      push_cast
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    have hper : w (t, x') = w (t, x) := by dsimp only [w, x']; rw [hu_per t ht k x]
    exact hper ▸ hminK ⟨ht, hx'⟩
  rcases eq_or_lt_of_le ht₀.2 with ht₀_eq | ht₀_lt
  · intro t ht x
    have hT1 : 1 ≤ w (t₀, x₀) := by
      dsimp only at ht₀_eq
      dsimp only [w]; rw [ht₀_eq, sub_self, mul_zero, add_zero, hu_T x₀]; exact huT_ge_one x₀
    exact hT1.trans (hmin_all t ht x)
  · exfalso
    have hut₀ : ContDiff ℝ ∞ (u t₀) := hu_reg.comp (contDiff_const.prodMk contDiff_id)
    have hgrad0 : ∀ i : Fin d, partialDeriv i (u t₀) x₀ = 0 := by
      intro i
      let v := EuclideanSpace.single i (1 : ℝ)
      have hmin1d : IsLocalMin (fun s : ℝ => u t₀ (x₀ + s • v)) 0 :=
        Filter.Eventually.of_forall fun s => by
          have h := hmin_all t₀ ht₀ (x₀ + s • v); dsimp only [w] at h; simpa using by linarith
      have hd0 : HasDerivAt (fun s : ℝ => u t₀ (x₀ + s • v)) (partialDeriv i (u t₀) x₀) 0 := by
        simpa [partialDeriv] using hasDerivAt_line (hut₀.of_le (by simp)) x₀ v 0
      exact hmin1d.hasDerivAt_eq_zero hd0
    have hlap_nonneg : ∀ i : Fin d, 0 ≤ partialDeriv i (partialDeriv i (u t₀)) x₀ := by
      intro i
      let v := EuclideanSpace.single i (1 : ℝ)
      have hmin1d : IsLocalMin (fun s : ℝ => u t₀ (x₀ + s • v)) 0 :=
        Filter.Eventually.of_forall fun s => by
          have h := hmin_all t₀ ht₀ (x₀ + s • v); dsimp only [w] at h; simpa using by linarith
      have hd1 : ∀ s, HasDerivAt (fun τ => u t₀ (x₀ + τ • v))
          (partialDeriv i (u t₀) (x₀ + s • v)) s :=
        fun s => hasDerivAt_line (hut₀.of_le (by simp)) x₀ v s
      have hd1_smooth : ContDiff ℝ 1 (partialDeriv i (u t₀)) :=
        ((hut₀.of_le (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiff_const
      have hd2 : ∀ s, HasDerivAt (fun τ => partialDeriv i (u t₀) (x₀ + τ • v))
          (partialDeriv i (partialDeriv i (u t₀)) (x₀ + s • v)) s :=
        fun s => hasDerivAt_line hd1_smooth x₀ v s
      have hc2 : Continuous (fun s : ℝ => partialDeriv i (partialDeriv i (u t₀)) (x₀ + s • v)) :=
        ((hd1_smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      simpa using isLocalMin_deriv2_nonneg hmin1d hd1 hd2 hc2
    have htime_ge : ε ≤ deriv (fun s => u s x₀) t₀ := by
      by_contra hlt; replace hlt := not_le.mp hlt
      have hd_w : HasDerivAt (fun s => w (s, x₀)) (deriv (fun s => u s x₀) t₀ - ε) t₀ := by
        have hdu := hasDerivAt_time_slice (hu_reg.of_le (by simp)) t₀ x₀
        have hdu' : HasDerivAt (fun s => u s x₀) (deriv (fun s => u s x₀) t₀) t₀ :=
          hdu.deriv ▸ hdu
        have hlin : HasDerivAt (fun s => ε * (T - s)) (-ε) t₀ := by
          simpa using ((hasDerivAt_const t₀ T).sub (hasDerivAt_id t₀)).const_mul ε
        convert hdu'.add hlin using 1
      have hev := hd_w.tendsto_slope_zero_right.eventually (gt_mem_nhds (sub_neg.mpr hlt))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hslope⟩ := Metric.eventually_nhds_iff.mp hev
      let h := min (δ / 2) ((T - t₀) / 2)
      have hh_pos : 0 < h := lt_min (by positivity) (by linarith)
      have hh_δ : dist h 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
      have hsl := hslope hh_δ (mem_Ioi.mpr hh_pos)
      dsimp only [smul_eq_mul] at hsl
      have ht_mem : t₀ + h ∈ Icc 0 T :=
        ⟨by linarith [ht₀.1], by linarith [min_le_right (δ / 2) ((T - t₀) / 2)]⟩
      have hge := hmin_all (t₀ + h) ht_mem x₀
      have hnn : 0 ≤ h⁻¹ * (w (t₀ + h, x₀) - w (t₀, x₀)) :=
        mul_nonneg (inv_nonneg.mpr hh_pos.le) (sub_nonneg.mpr hge)
      linarith
    have hhj0 := hhj t₀ ht₀ x₀
    simp_rw [hgrad0] at hhj0
    have hsq0 : (∑ i : Fin d, (0 : ℝ) ^ 2) = 0 := by simp
    rw [hsq0, mul_zero, add_zero] at hhj0
    have hsum_lap : 0 ≤ ∑ i : Fin d, partialDeriv i (partialDeriv i (u t₀)) x₀ :=
      Finset.sum_nonneg fun i _ => hlap_nonneg i
    have hF0 : 0 ≤ F (m t₀ x₀) := hF_nonneg _ (hm_nonneg t₀ ht₀ x₀)
    linarith

private theorem exists_smooth_rpow_on_Icc (r M_u : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧
      ∀ z ∈ Icc (1 : ℝ) M_u,
        φ z = z ^ r ∧ deriv φ z = r * z ^ (r - 1) ∧
          deriv (deriv φ) z = r * (r - 1) * z ^ (r - 2) := by
  let R : ℝ := max 2 (M_u + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRM : M_u + 1 ≤ R := le_max_right _ _
  let b : ContDiffBump R := ⟨R - 3 / 4, R - 1 / 2, by linarith, by linarith⟩
  let g : ℝ → ℝ := fun z => b z * z + (1 - b z)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (b.contDiff.mul contDiff_id).add (contDiff_const.sub b.contDiff)
  have hg_pos : ∀ z : ℝ, 0 < g z := by
    intro z
    rcases le_or_gt z (1 / 2) with hz | hz
    · have hdist : b.rOut ≤ dist z R := by
        change R - 1 / 2 ≤ |z - R|; rw [abs_of_neg (by linarith)]; linarith
      dsimp only [g]; rw [b.zero_of_le_dist hdist]; norm_num
    · have hb0 : 0 ≤ b z := b.nonneg
      have hb1 : b z ≤ 1 := b.le_one
      have h1 : b z * (1 / 2) ≤ b z * z := mul_le_mul_of_nonneg_left hz.le hb0
      have h2 : (1 - b z) * (1 / 2) ≤ 1 - b z := by nlinarith
      dsimp only [g]; linarith
  let φ : ℝ → ℝ := fun z => (g z) ^ r
  refine ⟨φ, (hg_smooth.rpow_const_of_ne fun z => (hg_pos z).ne').of_le (by simp), ?_⟩
  intro z hz
  have h_nhds : Ioo (3 / 4 : ℝ) (2 * R - 3 / 4) ∈ 𝓝 z :=
    Ioo_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
  have hev : φ =ᶠ[𝓝 z] fun w : ℝ => w ^ r := by
    filter_upwards [h_nhds] with w hw
    have hw_ball : w ∈ Metric.closedBall R b.rIn := by
      change w ∈ Metric.closedBall R (R - 3 / 4)
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
    dsimp only [φ, g]; rw [b.one_of_mem_closedBall hw_ball]; ring_nf
  refine ⟨hev.eq_of_nhds, ?_, ?_⟩
  · rw [hev.deriv.eq_of_nhds, Real.deriv_rpow_const]
  · rw [hev.deriv.deriv.eq_of_nhds, Real.deriv_rpow_const', deriv_const_mul_field,
      Real.deriv_rpow_const]
    have hexp : r - 1 - 1 = r - 2 := by ring
    rw [hexp]; ring

private theorem rpow_sub_two_bound {r u : ℝ} (hr : 1 ≤ r) (hu : 1 ≤ u) :
    (r - 1) * u ^ (r - 2) ≤
      (1 / 8) * u ^ (r - 1) + (r - 1) * (max 1 (8 * (r - 1))) ^ |r - 2| := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hK_nonneg : 0 ≤ (r - 1) * (max 1 (8 * (r - 1))) ^ |r - 2| :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hU_nonneg : 0 ≤ (1 / 8) * u ^ (r - 1) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hu_pos.le _)
  rcases le_or_gt (8 * (r - 1)) u with hbig | hsmall
  · have hmul : (r - 1) * u ^ (r - 2) ≤ (1 / 8) * u * u ^ (r - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu_pos.le _)
    have hrpow : u * u ^ (r - 2) = u ^ (r - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hu_pos.ne']; congr 1; ring
    linarith [show (1 / 8) * u * u ^ (r - 2) = (1 / 8) * u ^ (r - 1) by rw [mul_assoc, hrpow]]
  · have hu_le : u ≤ max 1 (8 * (r - 1)) := le_max_of_le_right hsmall.le
    have hpow_le : u ^ (r - 2) ≤ (max 1 (8 * (r - 1))) ^ |r - 2| := by
      rcases le_or_gt (r - 2) 0 with hle | hgt
      · calc u ^ (r - 2) ≤ (1 : ℝ) ^ (r - 2) := Real.rpow_le_rpow_of_nonpos zero_lt_one hu hle
          _ = 1 := Real.one_rpow _
          _ ≤ (max 1 (8 * (r - 1))) ^ |r - 2| := Real.one_le_rpow (le_max_left _ _) (abs_nonneg _)
      · rw [abs_of_pos hgt]; exact Real.rpow_le_rpow hu_pos.le hu_le hgt.le
    have h2 := mul_le_mul_of_nonneg_left hpow_le (by linarith : 0 ≤ r - 1)
    linarith

private theorem polynomial_cross_step
    {d : ℕ} {T κ₀ M₁ M₂ r : ℝ} (hT : 0 < T) (hκ₀ : 0 < κ₀) (hr : 1 ≤ r)
    {F : ℝ → ℝ} (hF_mono : Monotone F) (hF_nonneg : ∀ z, 0 ≤ z → 0 ≤ F z)
    {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m₀ u_T : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ ∞ (Function.uncurry u))
    (hm_reg : ContDiff ℝ ∞ (Function.uncurry m))
    (hu_per : ∀ t ∈ Icc 0 T, IsPeriodic (u t))
    (hm_per : ∀ t ∈ Icc 0 T, IsPeriodic (m t))
    (hm_nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x)
    (hm₀ : ∀ x, m 0 x = m₀ x)
    (hu_T : ∀ x, u T x = u_T x)
    (hm₀_mass : (∫ x in euclideanCell d, m₀ x) = 1)
    (hm₀_ge : ∀ x, κ₀ ≤ m₀ x)
    (hm₀_c1 : (∀ x, ‖m₀ x‖ ≤ M₁) ∧ (∀ i : Fin d, ∀ x, ‖partialDeriv i m₀ x‖ ≤ M₁))
    (huT_ge_one : ∀ x, 1 ≤ u_T x)
    (huT_bound : ∀ x, ‖u_T x‖ ≤ M₂)
    (hhj : ∀ t ∈ Icc 0 T, ∀ x,
      -deriv (fun s => u s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
        (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x))
    (hfp : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => m s x) t -
        (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
        (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) :
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      m t x * F (m t x) * (u t x) ^ (r - 1)) +
    (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (u t x) ^ (r - 1) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) *
        (m t x + m₀ x)) ≤
    4 * (max 0 M₁ * F (2 * max 0 M₁) + 2 * (d : ℝ) * (max 0 M₁) ^ 2 / κ₀) *
      (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (u t x) ^ (r - 1)) +
    4 * ((r - 1) * (max 1 (8 * (r - 1))) ^ |r - 2|) *
      (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
    4 * (max 1 M₂) ^ r := by
  have hu_ge_one : ∀ t ∈ Icc 0 T, ∀ x, 1 ≤ u t x :=
    periodic_hj_ge_one hT hu_reg hu_per hm_nonneg hF_nonneg hu_T huT_ge_one hhj
  let Kx : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Kx) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous)
  obtain ⟨M_u, hM_u_K⟩ := hK.bddAbove_image hu_reg.continuous.continuousOn
  have hu_le_Mu : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ M_u := by
    intro t ht x
    let k : Fin d → ℤ := fun i => -⌊x i⌋
    let x' : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i => (k i : ℝ))
    have hx' : x' ∈ Kx := by
      refine ⟨WithLp.ofLp x', fun i _ => ?_, rfl⟩
      change 0 ≤ x i + ((-⌊x i⌋ : ℤ) : ℝ) ∧ x i + ((-⌊x i⌋ : ℤ) : ℝ) ≤ 1; push_cast
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    rw [← hu_per t ht k x]; exact hM_u_K ⟨(t, x'), ⟨ht, hx'⟩, rfl⟩
  obtain ⟨φ, hφ, hφ_eq⟩ := exists_smooth_rpow_on_Icc r M_u
  have hid := porretta_reorganized_cross_identity hT hu_reg hm_reg hu_per hm_per hm₀
    (fun _ => rfl) hu_T hhj hfp hφ (contDiff_id (𝕜 := ℝ))
  have hderiv_id : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun _ => deriv_id _
  have hderiv2_id : deriv (deriv (id : ℝ → ℝ)) = fun _ => 0 := by
    rw [hderiv_id]; exact funext fun _ => deriv_const _ 1
  rw [hderiv2_id, hderiv_id] at hid
  simp only [id_eq, zero_mul, mul_zero, one_mul, sub_self, add_zero, integral_zero] at hid
  have hφ_u : ∀ t ∈ Icc 0 T, ∀ x,
      φ (u t x) = (u t x) ^ r ∧ deriv φ (u t x) = r * (u t x) ^ (r - 1) ∧
        deriv (deriv φ) (u t x) = r * (r - 1) * (u t x) ^ (r - 2) :=
    fun t ht x => hφ_eq (u t x) ⟨hu_ge_one t ht x, hu_le_Mu t ht x⟩
  have hφ_uT : ∀ x, φ (u_T x) = (u_T x) ^ r := fun x => by
    rw [← hu_T x]; exact (hφ_u T (right_mem_Icc.mpr hT.le) x).1
  have hm0_smooth : ContDiff ℝ ∞ m₀ := by
    have hm0_eq : m₀ = m 0 := (funext hm₀).symm
    rw [hm0_eq]; exact hm_reg.comp (contDiff_const.prodMk contDiff_id)
  have hm0_per : IsPeriodic m₀ := by
    have hm0_eq : m₀ = m 0 := (funext hm₀).symm
    rw [hm0_eq]; exact hm_per 0 (left_mem_Icc.mpr hT.le)
  have hibp_m0 : ∀ t ∈ Ioc 0 T,
      (∫ x in euclideanCell d,
        (∑ i : Fin d, partialDeriv i (partialDeriv i m₀) x) * φ (u t x)) =
      r * ∫ x in euclideanCell d,
        -(∑ i : Fin d, (u t x) ^ (r - 1) * partialDeriv i m₀ x * partialDeriv i (u t) x) := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    have hut : ContDiff ℝ 2 (u t) :=
      (hu_reg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hφu : ContDiff ℝ 2 (fun y => φ (u t y)) := hφ.comp hut
    have hφuc : Continuous (fun y => φ (u t y)) := hφu.continuous
    have hd2m0c (i : Fin d) : Continuous (partialDeriv i (partialDeriv i m₀)) :=
      ((((hm0_smooth.of_le (m := 2) (by simp)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    simp_rw [Finset.sum_mul]
    rw [cell_integral_sum _ (fun i _ => by fun_prop)]
    have h_each (i : Fin d) :
        (∫ x in euclideanCell d, partialDeriv i (partialDeriv i m₀) x * φ (u t x)) =
        r * ∫ x in euclideanCell d,
          -((u t x) ^ (r - 1) * partialDeriv i m₀ x * partialDeriv i (u t) x) := by
      have hdm0 : ContDiff ℝ 1 (partialDeriv i m₀) :=
        ((hm0_smooth.of_le (m := 2) (by simp)).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiff_const
      rw [periodic_ibp_c1 hdm0 (hφu.of_le (by norm_num)) (hm0_per.partialDeriv i)
        (fun k x => congrArg φ (hu_per t ht' k x)) i, ← integral_neg, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [partialDeriv_comp_scalar (hut.of_le (by norm_num)) (hφ.of_le (by norm_num)) i x,
        (hφ_u t ht' x).2.1]; ring
    simp_rw [h_each, ← Finset.mul_sum]; congr 1
    have hc_ur : Continuous (fun x => (u t x) ^ (r - 1)) := by
      have heq : (fun x => (u t x) ^ (r - 1)) = fun x => (max 1 (u t x)) ^ (r - 1) :=
        funext fun x => by rw [max_eq_right (hu_ge_one t ht' x)]
      rw [heq]; exact (continuous_const.max hut.continuous).rpow_const fun _ =>
        Or.inl (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have hdm0c (i : Fin d) : Continuous (partialDeriv i m₀) :=
      ((hm0_smooth.of_le (m := 1) (by simp)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const
    have hduc (i : Fin d) : Continuous (partialDeriv i (u t)) :=
      ((hut.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [← cell_integral_sum _ (fun i _ => by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only; rw [Finset.sum_neg_distrib])
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hL1 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d, F (m t x) * deriv φ (u t x) * m t x) =
      r * ∫ t in Ioc 0 T, ∫ x in euclideanCell d, m t x * F (m t x) * (u t x) ^ (r - 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [(hφ_u t (Ioc_subset_Icc_self ht) x).2.1]; ring
  have hL2 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (deriv φ (u t x) / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) =
      (r / 2) * ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        (u t x) ^ (r - 1) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [(hφ_u t (Ioc_subset_Icc_self ht) x).2.1]; ring
  have hR1 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d, F (m t x) * deriv φ (u t x) * m₀ x) =
      r * ∫ t in Ioc 0 T, ∫ x in euclideanCell d, F (m t x) * m₀ x * (u t x) ^ (r - 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [(hφ_u t (Ioc_subset_Icc_self ht) x).2.1]; ring
  have hR2 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      deriv (deriv φ) (u t x) * (m t x - m₀ x) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) =
      r * ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        (r - 1) * (u t x) ^ (r - 2) * (m t x - m₀ x) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [(hφ_u t (Ioc_subset_Icc_self ht) x).2.2]; ring
  have hR4 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (∑ i : Fin d, partialDeriv i (partialDeriv i m₀) x) * φ (u t x)) =
      r * ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        -(∑ i : Fin d, (u t x) ^ (r - 1) * partialDeriv i m₀ x * partialDeriv i (u t) x) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hibp_m0, integral_const_mul]
  rw [hL1, hL2, hR1, hR2, hR4] at hid
  -- Continuous global surrogates for time_cell_integral_mono
  let uPos : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => max 1 (u t x)
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu_reg.of_le (by simp)
  have hmc : Continuous (fun p : ℝ × _ => m p.1 p.2) := hm_reg.continuous
  have hm0c : Continuous (fun p : ℝ × _ => m₀ p.2) := hm0_smooth.continuous.comp continuous_snd
  have hdm0c (i : Fin d) : Continuous (fun p : ℝ × _ => partialDeriv i m₀ p.2) :=
    (((hm0_smooth.of_le (m := 1) (by simp)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).comp continuous_snd
  have hdtu := continuous_time_deriv (hu2.of_le (by norm_num))
  have hd1u (i : Fin d) := continuous_space_partialDeriv hu2 i
  have hd2u (i : Fin d) := continuous_space_partialDeriv2 hu2 i i
  have huPos_rpow (p : ℝ) : Continuous (fun q : ℝ × _ => (uPos q.1 q.2) ^ p) :=
    (continuous_const.max hu2.continuous).rpow_const fun _ =>
      Or.inl (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  let hjLhs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x =>
    -deriv (fun s => u s x) t - (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
      (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)
  -- Bound 1
  have hB1 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d, F (m t x) * m₀ x * (u t x) ^ (r - 1)) ≤
      (1 / 2) * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        m t x * F (m t x) * (u t x) ^ (r - 1)) +
      (max 0 M₁ * F (2 * max 0 M₁)) *
        (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (u t x) ^ (r - 1)) := by
    have hmono := time_cell_integral_mono
      (f := fun t x => F (m t x) * m₀ x * (u t x) ^ (r - 1))
      (g := fun t x => (1 / 2) * (m t x * F (m t x) * (u t x) ^ (r - 1)) +
        (max 0 M₁ * F (2 * max 0 M₁)) * (u t x) ^ (r - 1))
      (f' := fun t x => hjLhs t x * m₀ x * (uPos t x) ^ (r - 1))
      (g' := fun t x => (1 / 2) * (m t x * hjLhs t x * (uPos t x) ^ (r - 1)) +
        (max 0 M₁ * F (2 * max 0 M₁)) * (uPos t x) ^ (r - 1))
      (by dsimp only [hjLhs]; fun_prop) (by dsimp only [hjLhs]; fun_prop)
      (fun t ht x => by
        have ht' := Ioc_subset_Icc_self ht
        dsimp only [hjLhs, uPos]; rw [hhj t ht' x, max_eq_right (hu_ge_one t ht' x)])
      (fun t ht x => by
        have ht' := Ioc_subset_Icc_self ht
        dsimp only [hjLhs, uPos]; rw [hhj t ht' x, max_eq_right (hu_ge_one t ht' x)])
      (fun t ht x => by
        have ht' := Ioc_subset_Icc_self ht
        have hm_nn := hm_nonneg t ht' x
        have hm0_nn : 0 ≤ m₀ x := hκ₀.le.trans (hm₀_ge x)
        have hm0_le : m₀ x ≤ max 0 M₁ :=
          (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hm₀_c1.1 x).trans (le_max_right 0 M₁))
        have hFm_nn : 0 ≤ F (m t x) := hF_nonneg _ hm_nn
        have hFM_nn : 0 ≤ F (2 * max 0 M₁) := hF_nonneg _ (by positivity)
        have hur_nn : 0 ≤ (u t x) ^ (r - 1) :=
          Real.rpow_nonneg (zero_le_one.trans (hu_ge_one t ht' x)) _
        have hcore : F (m t x) * m₀ x ≤
            (1 / 2) * (m t x * F (m t x)) + max 0 M₁ * F (2 * max 0 M₁) := by
          rcases le_or_gt (2 * m₀ x) (m t x) with hge | hlt
          · have h1 := mul_le_mul_of_nonneg_left hge hFm_nn
            have h2 : 0 ≤ max 0 M₁ * F (2 * max 0 M₁) := mul_nonneg (le_max_left 0 M₁) hFM_nn
            linarith
          · have h1 : F (m t x) * m₀ x ≤ max 0 M₁ * F (2 * max 0 M₁) := by
              calc F (m t x) * m₀ x ≤ F (2 * max 0 M₁) * m₀ x :=
                    mul_le_mul_of_nonneg_right (hF_mono (by linarith)) hm0_nn
                _ ≤ F (2 * max 0 M₁) * max 0 M₁ :=
                    mul_le_mul_of_nonneg_left hm0_le hFM_nn
                _ = max 0 M₁ * F (2 * max 0 M₁) := mul_comm _ _
            have h2 : 0 ≤ (1 / 2) * (m t x * F (m t x)) := by positivity
            linarith
        have := mul_le_mul_of_nonneg_right hcore hur_nn; linarith)
    refine hmono.trans_eq ?_
    have heq_rhs : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        ((1 / 2) * (m t x * F (m t x) * (u t x) ^ (r - 1)) +
          (max 0 M₁ * F (2 * max 0 M₁)) * (u t x) ^ (r - 1))) =
        ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
          ((1 / 2) * (m t x * hjLhs t x * (uPos t x) ^ (r - 1)) +
            (max 0 M₁ * F (2 * max 0 M₁)) * (uPos t x) ^ (r - 1)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        integral_congr_ae (Eventually.of_forall fun x => by
          have ht' := Ioc_subset_Icc_self ht
          dsimp only [hjLhs, uPos]; rw [hhj t ht' x, max_eq_right (hu_ge_one t ht' x)])
    rw [heq_rhs, time_cell_integral_add (by dsimp only [hjLhs]; fun_prop) (by fun_prop)]
    congr 1
    · simp_rw [integral_const_mul]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        integral_congr_ae (Eventually.of_forall fun x => ?_)
      have ht' := Ioc_subset_Icc_self ht
      dsimp only [hjLhs, uPos]; rw [hhj t ht' x, max_eq_right (hu_ge_one t ht' x)]
    · simp_rw [integral_const_mul]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        integral_congr_ae (Eventually.of_forall fun x => ?_)
      have ht' := Ioc_subset_Icc_self ht
      dsimp only [uPos]; rw [max_eq_right (hu_ge_one t ht' x)]
  -- Bound 2
  let K_r : ℝ := (r - 1) * (max 1 (8 * (r - 1))) ^ |r - 2|
  have hB2 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (r - 1) * (u t x) ^ (r - 2) * (m t x - m₀ x) *
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2)) ≤
      (1 / 8) * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        (u t x) ^ (r - 1) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
      K_r * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) := by
    have hmono := time_cell_integral_mono
      (f := fun t x => (r - 1) * (u t x) ^ (r - 2) * (m t x - m₀ x) *
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2))
      (g := fun t x => (1 / 8) * ((uPos t x) ^ (r - 1) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
        K_r * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)))
      (f' := fun t x => (r - 1) * (uPos t x) ^ (r - 2) * (m t x - m₀ x) *
        (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2))
      (g' := fun t x => (1 / 8) * ((uPos t x) ^ (r - 1) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
        K_r * ((∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)))
      (by fun_prop) (by fun_prop)
      (fun t ht x => by
        dsimp only [uPos]; rw [max_eq_right (hu_ge_one t (Ioc_subset_Icc_self ht) x)])
      (fun _ _ _ => rfl)
      (fun t ht x => by
        have ht' := Ioc_subset_Icc_self ht
        have hu1 := hu_ge_one t ht' x
        dsimp only [uPos]; rw [max_eq_right hu1]
        have hm0_nn : 0 ≤ m₀ x := hκ₀.le.trans (hm₀_ge x)
        have hdu_nn : 0 ≤ ∑ i : Fin d, (partialDeriv i (u t) x) ^ 2 :=
          Finset.sum_nonneg fun i _ => sq_nonneg _
        have hur2_nn : 0 ≤ (r - 1) * (u t x) ^ (r - 2) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (zero_le_one.trans hu1) _)
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : m t x - m₀ x ≤ m t x + m₀ x) hur2_nn) hdu_nn
        have h2 := mul_le_mul_of_nonneg_right (rpow_sub_two_bound hr hu1)
          (mul_nonneg (add_nonneg (hm_nonneg t ht' x) hm0_nn) hdu_nn)
        dsimp only [K_r]; linarith)
    refine hmono.trans_eq ?_
    rw [time_cell_integral_add (by fun_prop) (by fun_prop)]
    congr 1
    · simp_rw [integral_const_mul]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only [uPos]; rw [max_eq_right (hu_ge_one t (Ioc_subset_Icc_self ht) x)])
    · simp_rw [integral_const_mul]
  -- Bound 3
  have hB3 : (∫ x in euclideanCell d, (m₀ x - m T x) * φ (u_T x)) ≤ r * (max 1 M₂) ^ r := by
    have huT_smooth : ContDiff ℝ ∞ u_T := by
      have huT_eq : u_T = u T := (funext hu_T).symm
      rw [huT_eq]; exact hu_reg.comp (contDiff_const.prodMk contDiff_id)
    have hmt_cont : Continuous (m T) :=
      hm_reg.continuous.comp (continuous_const.prodMk continuous_id)
    calc (∫ x in euclideanCell d, (m₀ x - m T x) * φ (u_T x))
        ≤ ∫ x in euclideanCell d, m₀ x * (max 1 M₂) ^ r := by
          refine integral_mono_ae
            (integrableOn_euclideanCell
              ((hm0_smooth.continuous.sub hmt_cont).mul (hφ.continuous.comp huT_smooth.continuous)))
            (integrableOn_euclideanCell (hm0_smooth.continuous.mul continuous_const)) ?_
          filter_upwards with x
          rw [hφ_uT x]
          have hmT_nn : 0 ≤ m T x := hm_nonneg T (right_mem_Icc.mpr hT.le) x
          have hm0_nn : 0 ≤ m₀ x := hκ₀.le.trans (hm₀_ge x)
          have huT_le : u_T x ≤ max 1 M₂ :=
            (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ huT_bound x).trans (le_max_right 1 M₂))
          have hrpow_le : (u_T x) ^ r ≤ (max 1 M₂) ^ r :=
            Real.rpow_le_rpow (zero_le_one.trans (huT_ge_one x)) huT_le (zero_le_one.trans hr)
          calc (m₀ x - m T x) * (u_T x) ^ r ≤ m₀ x * (u_T x) ^ r :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (Real.rpow_nonneg (zero_le_one.trans (huT_ge_one x)) _)
            _ ≤ m₀ x * (max 1 M₂) ^ r := mul_le_mul_of_nonneg_left hrpow_le hm0_nn
      _ = (max 1 M₂) ^ r := by rw [integral_mul_const, hm₀_mass, one_mul]
      _ ≤ r * (max 1 M₂) ^ r := by
          have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ max 1 M₂) r; nlinarith
  -- Bound 4
  have hB4 : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      -(∑ i : Fin d, (u t x) ^ (r - 1) * partialDeriv i m₀ x * partialDeriv i (u t) x)) ≤
      (1 / 8) * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        (u t x) ^ (r - 1) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
      (2 * (d : ℝ) * (max 0 M₁) ^ 2 / κ₀) *
        (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (u t x) ^ (r - 1)) := by
    have hmono := time_cell_integral_mono
      (f := fun t x => -(∑ i : Fin d,
        (u t x) ^ (r - 1) * partialDeriv i m₀ x * partialDeriv i (u t) x))
      (g := fun t x => (1 / 8) * ((uPos t x) ^ (r - 1) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
        (2 * (d : ℝ) * (max 0 M₁) ^ 2 / κ₀) * (uPos t x) ^ (r - 1))
      (f' := fun t x => -(∑ i : Fin d,
        (uPos t x) ^ (r - 1) * partialDeriv i m₀ x * partialDeriv i (u t) x))
      (g' := fun t x => (1 / 8) * ((uPos t x) ^ (r - 1) *
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
        (2 * (d : ℝ) * (max 0 M₁) ^ 2 / κ₀) * (uPos t x) ^ (r - 1))
      (by fun_prop) (by fun_prop)
      (fun t ht x => by
        dsimp only [uPos]; rw [max_eq_right (hu_ge_one t (Ioc_subset_Icc_self ht) x)])
      (fun _ _ _ => rfl)
      (fun t ht x => by
        have ht' := Ioc_subset_Icc_self ht
        have hu1 := hu_ge_one t ht' x
        dsimp only [uPos]; rw [max_eq_right hu1]
        have hm0_pos : 0 < m₀ x := lt_of_lt_of_le hκ₀ (hm₀_ge x)
        have hur_nn : 0 ≤ (u t x) ^ (r - 1) := Real.rpow_nonneg (zero_le_one.trans hu1) _
        have hcoord : ∀ i : Fin d,
            -(partialDeriv i m₀ x * partialDeriv i (u t) x) ≤
              (1 / 8) * (m t x + m₀ x) * (partialDeriv i (u t) x) ^ 2 +
                2 * (max 0 M₁) ^ 2 / κ₀ := by
          intro i
          have hsq : 0 ≤ (m₀ x * partialDeriv i (u t) x + 4 * partialDeriv i m₀ x) ^ 2 /
              (8 * m₀ x) := div_nonneg (sq_nonneg _) (by positivity)
          have hyoung : -(partialDeriv i m₀ x * partialDeriv i (u t) x) ≤
              (1 / 8) * m₀ x * (partialDeriv i (u t) x) ^ 2 +
                2 * (partialDeriv i m₀ x) ^ 2 / m₀ x := by
            have hdiff : (1 / 8) * m₀ x * (partialDeriv i (u t) x) ^ 2 +
                2 * (partialDeriv i m₀ x) ^ 2 / m₀ x -
                (-(partialDeriv i m₀ x * partialDeriv i (u t) x)) =
                (m₀ x * partialDeriv i (u t) x + 4 * partialDeriv i m₀ x) ^ 2 / (8 * m₀ x) := by
              field_simp [hm0_pos.ne']; ring
            linarith
          have hdm_sq : (partialDeriv i m₀ x) ^ 2 ≤ (max 0 M₁) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((Real.norm_eq_abs _ ▸ hm₀_c1.2 i x).trans (le_max_right 0 M₁)) 2
          have hquot : 2 * (partialDeriv i m₀ x) ^ 2 / m₀ x ≤ 2 * (max 0 M₁) ^ 2 / κ₀ :=
            (div_le_div_of_nonneg_right (by linarith) hm0_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hκ₀ (hm₀_ge x))
          have hm_add := mul_le_mul_of_nonneg_right
            (by linarith [hm_nonneg t ht' x] : (1 / 8) * m₀ x ≤ (1 / 8) * (m t x + m₀ x))
            (sq_nonneg (partialDeriv i (u t) x))
          linarith
        have hsum_coord :
            -(∑ i : Fin d, partialDeriv i m₀ x * partialDeriv i (u t) x) ≤
              (1 / 8) * (m t x + m₀ x) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) +
                2 * (d : ℝ) * (max 0 M₁) ^ 2 / κ₀ := by
          rw [← Finset.sum_neg_distrib]
          refine (Finset.sum_le_sum fun i _ => hcoord i).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]; ring
        have hfactor : -(∑ i : Fin d,
            (u t x) ^ (r - 1) * partialDeriv i m₀ x * partialDeriv i (u t) x) =
            (u t x) ^ (r - 1) *
              (-(∑ i : Fin d, partialDeriv i m₀ x * partialDeriv i (u t) x)) := by
          rw [mul_neg, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hfactor]
        have := mul_le_mul_of_nonneg_left hsum_coord hur_nn; linarith)
    refine hmono.trans_eq ?_
    rw [time_cell_integral_add (by fun_prop) (by fun_prop)]
    congr 1
    · simp_rw [integral_const_mul]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only [uPos]; rw [max_eq_right (hu_ge_one t (Ioc_subset_Icc_self ht) x)])
    · simp_rw [integral_const_mul]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only [uPos]; rw [max_eq_right (hu_ge_one t (Ioc_subset_Icc_self ht) x)])
  have hIF_nn : 0 ≤ ∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      m t x * F (m t x) * (u t x) ^ (r - 1) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      setIntegral_nonneg (euclideanCell_measurableSet d) fun x _ => by
        have ht' := Ioc_subset_Icc_self ht
        exact mul_nonneg (mul_nonneg (hm_nonneg t ht' x) (hF_nonneg _ (hm_nonneg t ht' x)))
          (Real.rpow_nonneg (zero_le_one.trans (hu_ge_one t ht' x)) _)
  have h_mul_r : r * ((1 / 2) * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        m t x * F (m t x) * (u t x) ^ (r - 1)) +
      (1 / 4) * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
        (u t x) ^ (r - 1) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x))) ≤
      r * ((max 0 M₁ * F (2 * max 0 M₁) + 2 * (d : ℝ) * (max 0 M₁) ^ 2 / κ₀) *
        (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (u t x) ^ (r - 1)) +
        K_r * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
          (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) +
        (max 1 M₂) ^ r) := by
    linarith [hid, mul_le_mul_of_nonneg_left hB1 hr_pos.le,
      mul_le_mul_of_nonneg_left hB2 hr_pos.le, hB3, mul_le_mul_of_nonneg_left hB4 hr_pos.le]
  have h_div_r := le_of_mul_le_mul_left h_mul_r hr_pos
  dsimp only [K_r] at h_div_r
  linarith [h_div_r, hIF_nn]

/-- **Polynomial Porretta cross-estimate** (Gomes–Pimentel–Voskanyan 2016, Corollary 6.16, p. 68).

For non-decreasing, non-negative couplings $F$ on $[0, \infty)$ and smooth periodic solutions
$(u, m)$ of the viscous quadratic mean-field game system ($\epsilon = 1$, $V = 0$) with $m \ge 0$,
normalized initial density $m_0 \ge \kappa_0 > 0$ bounded in $C^1$ by $M_1$, and terminal value
$u_T \ge 1$ bounded in $C^2$ by $M_2$, the polynomial cross integrals of $m F(m) u^{r-1}$ and
$u^{r-1} |Du|^2 (m + m_0)$ are controlled for every $r \ge 1$ by $C \iint u^{r-1} + c_r$, where
$C > 0$ is independent of $r$ and $(u, m)$ and $c_r > 0$ depends only on $r$ and the ambient data
bounds. -/
theorem porretta_polynomial_cross_estimate
    {d : ℕ} {T κ₀ M₁ M₂ : ℝ} (hT : 0 < T) (hκ₀ : 0 < κ₀)
    {F : ℝ → ℝ} (hF_mono : Monotone F) (hF_nonneg : ∀ z, 0 ≤ z → 0 ≤ F z) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → ∃ c_r > 0,
      ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
        (m₀ u_T : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ ∞ (Function.uncurry u) →
        ContDiff ℝ ∞ (Function.uncurry m) →
        (∀ t ∈ Icc 0 T, IsPeriodic (u t)) →
        (∀ t ∈ Icc 0 T, IsPeriodic (m t)) →
        (∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x) →
        (∀ x, m 0 x = m₀ x) →
        (∀ x, u T x = u_T x) →
        (∫ x in euclideanCell d, m₀ x) = 1 →
        (∀ x, κ₀ ≤ m₀ x) →
        ((∀ x, ‖m₀ x‖ ≤ M₁) ∧ (∀ i : Fin d, ∀ x, ‖partialDeriv i m₀ x‖ ≤ M₁)) →
        (∀ x, 1 ≤ u_T x) →
        ((∀ x, ‖u_T x‖ ≤ M₂) ∧ (∀ i : Fin d, ∀ x, ‖partialDeriv i u_T x‖ ≤ M₂) ∧
          (∀ i j : Fin d, ∀ x, ‖partialDeriv i (partialDeriv j u_T) x‖ ≤ M₂)) →
        (∀ t ∈ Icc 0 T, ∀ x,
          -deriv (fun s => u s x) t -
            (∑ i : Fin d, partialDeriv i (partialDeriv i (u t)) x) +
            (1 / 2) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) = F (m t x)) →
        (∀ t ∈ Icc 0 T, ∀ x,
          deriv (fun s => m s x) t -
            (∑ i : Fin d, partialDeriv i (partialDeriv i (m t)) x) -
            (∑ i : Fin d, partialDeriv i (fun y => m t y * partialDeriv i (u t) y) x) = 0) →
        (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
          m t x * F (m t x) * (u t x) ^ (r - 1)) +
        (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
          (u t x) ^ (r - 1) * (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) *
            (m t x + m₀ x)) ≤
        C * (∫ t in Ioc 0 T, ∫ x in euclideanCell d, (u t x) ^ (r - 1)) + c_r := by
  let A₀ : ℝ := 4 * (max 0 M₁ * F (2 * max 0 M₁) + 2 * (d : ℝ) * (max 0 M₁) ^ 2 / κ₀)
  have hA₀_nn : 0 ≤ A₀ := by
    have hFM_nn : 0 ≤ F (2 * max 0 M₁) := hF_nonneg _ (by positivity)
    dsimp only [A₀]; positivity
  let B₁ : ℝ := A₀ * T + 4 * max 1 M₂
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  refine ⟨A₀ + 1, by linarith, fun r hr => ?_⟩
  let K_r : ℝ := (r - 1) * (max 1 (8 * (r - 1))) ^ |r - 2|
  have hKr_nn : 0 ≤ K_r := mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hrpow_pos : 0 < (max 1 M₂) ^ r := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨4 * K_r * B₁ + 4 * (max 1 M₂) ^ r, by positivity, ?_⟩
  intro u m m₀ u_T hu_reg hm_reg hu_per hm_per hm_nonneg hm₀ hu_T hm₀_mass hm₀_ge hm₀_c1
    huT_ge_one huT_c2 hhj hfp
  have hstep1 := polynomial_cross_step hT hκ₀ le_rfl hF_mono hF_nonneg hu_reg hm_reg hu_per
    hm_per hm_nonneg hm₀ hu_T hm₀_mass hm₀_ge hm₀_c1 huT_ge_one huT_c2.1 hhj hfp
  simp only [sub_self, Real.rpow_zero, one_mul, zero_mul, Real.rpow_one] at hstep1
  have hIF1_nn : 0 ≤ ∫ t in Ioc 0 T, ∫ x in euclideanCell d, m t x * F (m t x) * 1 :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      setIntegral_nonneg (euclideanCell_measurableSet d) fun x _ =>
        mul_nonneg (mul_nonneg (hm_nonneg t (Ioc_subset_Icc_self ht) x)
          (hF_nonneg _ (hm_nonneg t (Ioc_subset_Icc_self ht) x))) zero_le_one
  have hIU1_eq : (∫ _ in Ioc 0 T, ∫ _ in euclideanCell d, (1 : ℝ)) = T := by
    simp_rw [integral_const_euclideanCell]
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_one]
  rw [hIU1_eq] at hstep1
  have hID1_le : (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) ≤ B₁ := by
    dsimp only [B₁, A₀] at hstep1 ⊢; linarith [hstep1, hIF1_nn]
  have hstepr := polynomial_cross_step hT hκ₀ hr hF_mono hF_nonneg hu_reg hm_reg hu_per
    hm_per hm_nonneg hm₀ hu_T hm₀_mass hm₀_ge hm₀_c1 huT_ge_one huT_c2.1 hhj hfp
  have hu_ge_one : ∀ t ∈ Icc 0 T, ∀ x, 1 ≤ u t x :=
    periodic_hj_ge_one hT hu_reg hu_per hm_nonneg hF_nonneg hu_T huT_ge_one hhj
  have hIUr_nn : 0 ≤ ∫ t in Ioc 0 T, ∫ x in euclideanCell d, (u t x) ^ (r - 1) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      setIntegral_nonneg (euclideanCell_measurableSet d) fun x _ =>
        Real.rpow_nonneg (zero_le_one.trans (hu_ge_one t (Ioc_subset_Icc_self ht) x)) _
  have hKr_mul : 4 * K_r * (∫ t in Ioc 0 T, ∫ x in euclideanCell d,
      (∑ i : Fin d, (partialDeriv i (u t) x) ^ 2) * (m t x + m₀ x)) ≤ 4 * K_r * B₁ :=
    mul_le_mul_of_nonneg_left hID1_le (by positivity)
  dsimp only [A₀, K_r] at hstepr hKr_mul ⊢
  linarith [hstepr, hKr_mul, hIUr_nn]

end

end MFG.Weak
