/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxEndpointBounds

/-!
# Trace inequalities and slice continuity for C¹ functions on a box

This file proves smooth-function trace and slice-increment inequalities on intervals and closed
coordinate boxes `Set.Icc a b` in `Fin (n + 1) → ℝ`:

1. `interval_c1_endpoint_bound`: Brezis, Theorem 8.8, estimate (5) (printed p. 212), bounding
   `|u a| ^ p` on `[a, b]` by `2 ^ (p - 1)` times the scaled `L^p` integrals of `u` and `deriv u`.
2. `box_c1_slice_holder`: Hölder continuity in `L^p` of coordinate slices `y ↦ u (i.insertNth s y)`
   controlled by `|s - t| ^ (1 - 1 / p)` times the box `L^p` norm of the `i`-th partial derivative,
   for every `1 ≤ p ≤ ∞` (finite `p` is `box_c1_slice_holder_of_ne_top`, `p = ∞` is
   `box_c1_slice_holder_top`).
3. `box_c1_face_trace_le`: Evans, §5.5, Theorem 1, step 1 of the proof (printed p. 272), bounding
   the face (or slice) `L^p` norm of `u` at `x_i = c ∈ [a_i, b_i]` by explicit dimensionally sharp
   constants times the box `L^p` norms of `u` and its `i`-th partial derivative, for every
   `1 ≤ p ≤ ∞` (finite `p` is `box_c1_face_trace_le_of_ne_top`).
4. `box_c1_slice_holder_top` and `box_c1_face_trace_le_top`: the `p = ∞` endpoints of 2 and 3,
   where the slice estimate is Lipschitz and the face constants specialize to `1` and `b_i - a_i`.
   They are the `p = ⊤` cases of the statements in 2 and 3, which split on `p = ⊤`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev

noncomputable section

private lemma rpow_add_le_two_rpow_mul_add_rpow {x y p : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x + y) ^ p ≤ 2 ^ (p - 1) * (x ^ p + y ^ p) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨x, hx⟩ ⟨y, hy⟩ hp

private lemma rpow_setIntegral_le {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Icc a b) volume)
    (hfp_int : IntegrableOn (fun t => f t ^ p) (Set.Icc a b) volume) :
    (∫ t in Set.Icc a b, f t) ^ p ≤
      (b - a) ^ (p - 1) * ∫ t in Set.Icc a b, f t ^ p := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hvol_ne_zero : volume (Set.Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr hba_pos).ne'
  have hvol_ne_top : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hvol_real : volume.real (Set.Icc a b) = b - a := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hba_pos.le]
  have h_ae_mem : ∀ᵐ t ∂volume.restrict (Set.Icc a b), f t ∈ Set.Ici (0 : ℝ) :=
    (ae_restrict_mem measurableSet_Icc).mono hf_nn
  have h_jensen := (convexOn_rpow hp).map_set_average_le
    (continuousOn_id.rpow_const fun _ _ => Or.inr hp_pos.le)
    isClosed_Ici hvol_ne_zero hvol_ne_top h_ae_mem hf_int hfp_int
  rw [setAverage_eq, setAverage_eq, hvol_real, smul_eq_mul, smul_eq_mul] at h_jensen
  have h_int_nn : 0 ≤ ∫ t in Set.Icc a b, f t :=
    setIntegral_nonneg measurableSet_Icc hf_nn
  rw [Real.mul_rpow (inv_nonneg.mpr hba_pos.le) h_int_nn,
    Real.inv_rpow hba_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hba_pos p)] at h_jensen
  calc
    (∫ t in Set.Icc a b, f t) ^ p ≤
        (b - a) ^ p * ((b - a)⁻¹ * ∫ t in Set.Icc a b, f t ^ p) := h_jensen
    _ = ((b - a) ^ p * (b - a)⁻¹) * ∫ t in Set.Icc a b, f t ^ p := by ring
    _ = (b - a) ^ (p - 1) * ∫ t in Set.Icc a b, f t ^ p := by
      rw [Real.rpow_sub hba_pos, Real.rpow_one, div_eq_mul_inv]

/-- **Brezis, Theorem 8.8, estimate (5) (printed p. 212), for `C¹` functions**: for `a < b`,
`1 ≤ p < ∞` and `u : ℝ → ℝ` of class `C¹` on `[a, b]`, `|u a| ^ p` is bounded by `2 ^ (p - 1)`
times `(b - a)⁻¹ * ∫ |u| ^ p + (b - a) ^ (p - 1) * ∫ |deriv u| ^ p` over `[a, b]`. -/
theorem interval_c1_endpoint_bound {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc a b)) :
    |u a| ^ p ≤
      2 ^ (p - 1) *
        ((b - a)⁻¹ * (∫ t in Set.Icc a b, |u t| ^ p) +
          (b - a) ^ (p - 1) * ∫ t in Set.Icc a b, |deriv u t| ^ p) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hvol_ne_top : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hu_cont : ContinuousOn u (Set.Icc a b) := hu.continuousOn
  have hduw_cont : ContinuousOn (derivWithin u (Set.Icc a b)) (Set.Icc a b) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hdu_eq_Ioo : ∀ t ∈ Set.Ioo a b, deriv u t = derivWithin u (Set.Icc a b) t := by
    intro t ht
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  have hdu_hasDeriv_Ioo : ∀ t ∈ Set.Ioo a b, HasDerivAt u (deriv u t) t := by
    intro t ht
    exact ((hu.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
  have hdu_ae : (deriv u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc a b)]
      derivWithin u (Set.Icc a b) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ioo).mono hdu_eq_Ioo
  have hdu_int : IntegrableOn (deriv u) (Set.Icc a b) volume :=
    hduw_cont.integrableOn_Icc.congr_fun_ae hdu_ae.symm
  have hdu_abs_int : IntegrableOn (fun t => |deriv u t|) (Set.Icc a b) volume :=
    hdu_int.norm
  have hdu_p_int : IntegrableOn (fun t => |deriv u t| ^ p) (Set.Icc a b) volume := by
    have hw : IntegrableOn (fun t => |derivWithin u (Set.Icc a b) t| ^ p) (Set.Icc a b) volume :=
      (hduw_cont.abs.rpow_const fun _ _ => Or.inr hp_pos.le).integrableOn_Icc
    exact hw.congr_fun_ae (hdu_ae.symm.mono fun t ht => by simp [ht])
  have hu_p_int : IntegrableOn (fun t => |u t| ^ p) (Set.Icc a b) volume :=
    (hu_cont.abs.rpow_const fun _ _ => Or.inr hp_pos.le).integrableOn_Icc
  have h_pt : ∀ t ∈ Set.Icc a b,
      |u a| ^ p ≤
        2 ^ (p - 1) *
          (|u t| ^ p + (b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p) := by
    intro t ht
    have h_sub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have h_ftc : ∫ s in a..t, deriv u s = u t - u a := by
      refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le u (deriv u) ht.1
        (s := ∅) countable_empty (hu_cont.mono h_sub)
        (fun s hs => hdu_hasDeriv_Ioo s ⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩) ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact hdu_int.mono_set h_sub
    have h_ua_eq : u a = u t - ∫ s in a..t, deriv u s := by linarith
    have h_int_le : |∫ s in a..t, deriv u s| ≤ ∫ s in Set.Icc a b, |deriv u s| := by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      calc
        |∫ s in Set.Icc a t, deriv u s| ≤ ∫ s in Set.Icc a t, |deriv u s| :=
          abs_integral_le_integral_abs
        _ ≤ ∫ s in Set.Icc a b, |deriv u s| :=
          setIntegral_mono_set hdu_abs_int
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall fun _ hs => h_sub hs)
    have h_ua_le : |u a| ≤ |u t| + ∫ s in Set.Icc a b, |deriv u s| := by
      calc
        |u a| = |u t - ∫ s in a..t, deriv u s| := by rw [h_ua_eq]
        _ ≤ |u t| + |∫ s in a..t, deriv u s| := abs_sub _ _
        _ ≤ |u t| + ∫ s in Set.Icc a b, |deriv u s| := add_le_add_right h_int_le _
    have h_int_nn : 0 ≤ ∫ s in Set.Icc a b, |deriv u s| :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    calc
      |u a| ^ p ≤ (|u t| + ∫ s in Set.Icc a b, |deriv u s|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h_ua_le hp_pos.le
      _ ≤ 2 ^ (p - 1) * (|u t| ^ p + (∫ s in Set.Icc a b, |deriv u s|) ^ p) :=
        rpow_add_le_two_rpow_mul_add_rpow (abs_nonneg _) h_int_nn hp
      _ ≤ 2 ^ (p - 1) *
            (|u t| ^ p + (b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p) := by
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
        exact rpow_setIntegral_le hab hp (fun _ _ => abs_nonneg _) hdu_abs_int hdu_p_int
  have h_const_int : IntegrableOn
      (fun _ : ℝ => (b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p)
      (Set.Icc a b) volume :=
    integrableOn_const hvol_ne_top
  have h_rhs_int : IntegrableOn
      (fun t => 2 ^ (p - 1) *
        (|u t| ^ p + (b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p))
      (Set.Icc a b) volume :=
    (Integrable.add hu_p_int h_const_int).const_mul _
  have h_int_mono := setIntegral_mono_on (integrableOn_const hvol_ne_top) h_rhs_int
    measurableSet_Icc h_pt
  have hvol_real : volume.real (Set.Icc a b) = b - a := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hba_pos.le]
  have h_rhs_eq :
      (∫ t in Set.Icc a b, 2 ^ (p - 1) *
        (|u t| ^ p + (b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p)) =
      2 ^ (p - 1) *
        ((∫ t in Set.Icc a b, |u t| ^ p) +
          (b - a) * ((b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p)) := by
    rw [integral_const_mul, integral_add hu_p_int h_const_int, setIntegral_const,
      hvol_real, smul_eq_mul]
  rw [setIntegral_const, hvol_real, smul_eq_mul, h_rhs_eq] at h_int_mono
  rw [← le_div_iff₀' hba_pos, div_eq_inv_mul] at h_int_mono
  calc
    |u a| ^ p ≤ (b - a)⁻¹ *
        (2 ^ (p - 1) *
          ((∫ t in Set.Icc a b, |u t| ^ p) +
            (b - a) * ((b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p))) := h_int_mono
    _ = 2 ^ (p - 1) *
        ((b - a)⁻¹ * (∫ t in Set.Icc a b, |u t| ^ p) +
          ((b - a)⁻¹ * (b - a)) * ((b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p)) := by
      ring
    _ = 2 ^ (p - 1) *
        ((b - a)⁻¹ * (∫ t in Set.Icc a b, |u t| ^ p) +
          (b - a) ^ (p - 1) * ∫ s in Set.Icc a b, |deriv u s| ^ p) := by
      rw [inv_mul_cancel₀ hba_pos.ne', one_mul]

private lemma continuousAt_fderiv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} {x : E} (h : ContDiffAt ℝ 1 u x) :
    ContinuousAt (fderiv ℝ u) x := by
  obtain ⟨f', v, hv, hfc, hfd⟩ := contDiffAt_one_iff.mp h
  exact (hfc.continuousAt hv).congr (eventually_of_mem hv fun y hy => ((hfd y hy).fderiv).symm)

private lemma continuousOn_partial_of_contDiffAt {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) :
    ContinuousOn (fun x => fderiv ℝ u x (Pi.single i 1)) (Set.Icc a b) := by
  have hf : ContinuousOn (fderiv ℝ u) (Set.Icc a b) :=
    fun x hx => (continuousAt_fderiv_of_contDiffAt (hu x hx)).continuousWithinAt
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp_continuousOn hf

private lemma insertNth_mem_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Set.Icc (a i) (b i))
    {y : Fin n → ℝ} (hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth (α := fun _ => ℝ) t y ∈ Set.Icc a b := by
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def, i.forall_iff_succAbove, i.forall_iff_succAbove]
  exact ⟨⟨by simpa using ht.1, fun j => by simpa using hy.1 j⟩,
    ⟨by simpa using ht.2, fun j => by simpa using hy.2 j⟩⟩

private lemma continuous_insertNth_left {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) :
    Continuous (fun r : ℝ => i.insertNth (α := fun _ => ℝ) r y) := by
  rw [continuous_pi_iff, i.forall_iff_succAbove]
  exact ⟨by simpa using continuous_id', fun j => by simpa using continuous_const⟩

private lemma continuous_insertNth_right {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    Continuous (fun y : Fin n → ℝ => i.insertNth (α := fun _ => ℝ) c y) := by
  rw [continuous_pi_iff, i.forall_iff_succAbove]
  exact ⟨by simpa using continuous_const, fun j => by simpa using continuous_apply j⟩

private lemma continuous_insertNth_prod {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun z : ℝ × (Fin n → ℝ) => i.insertNth (α := fun _ => ℝ) z.1 z.2) := by
  rw [continuous_pi_iff, i.forall_iff_succAbove]
  refine ⟨by simpa using continuous_fst, fun j => ?_⟩
  simp only [Fin.insertNth_apply_succAbove]
  exact (continuous_apply j).comp continuous_snd

private lemma hasDerivAt_insertNth {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => i.insertNth (α := fun _ => ℝ) r y) (Pi.single i 1) t := by
  rw [hasDerivAt_pi, i.forall_iff_succAbove]
  refine ⟨?_, fun j => ?_⟩
  · simpa using hasDerivAt_id' t
  · simpa [Pi.single_eq_of_ne (i.succAbove_ne j)] using hasDerivAt_const t (y j)

private lemma hasDerivAt_slice {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {y : Fin n → ℝ} (hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))
    {t : ℝ} (ht : t ∈ Set.Icc (a i) (b i)) :
    HasDerivAt (fun r : ℝ => u (i.insertNth r y))
      (fderiv ℝ u (i.insertNth t y) (Pi.single i 1)) t := by
  have h_mem : i.insertNth (α := fun _ => ℝ) t y ∈ Set.Icc a b := insertNth_mem_Icc i ht hy
  have h_fderiv : HasFDerivAt u (fderiv ℝ u (i.insertNth t y)) (i.insertNth t y) :=
    ((hu _ h_mem).differentiableAt one_ne_zero).hasFDerivAt
  exact h_fderiv.comp_hasDerivAt t (hasDerivAt_insertNth i y t)

private lemma lintegral_box_eq_lintegral_face_Icc {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict (Set.Icc a b))) :
    ∫⁻ x in Set.Icc a b, f x =
      ∫⁻ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ∫⁻ r in Set.Icc (a i) (b i), f (i.insertNth r y) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have hpre : e ⁻¹' Set.Icc a b =
      Set.Icc (a i) (b i) ×ˢ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
    ((Fin.insertNthOrderIso (fun _ : Fin (n + 1) => ℝ) i).preimage_Icc a b).trans (Icc_prod_eq _ _)
  have hem_res : MeasurePreserving e
      ((volume.restrict (Set.Icc (a i) (b i))).prod
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))))
      (volume.restrict (Set.Icc a b)) := by
    have h1 := hem.restrict_preimage_emb e.measurableEmbedding (Set.Icc a b)
    rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  rw [← hem_res.lintegral_comp_emb e.measurableEmbedding f]
  exact lintegral_prod_symm (fun z => f (e z))
    (hf.comp_quasiMeasurePreserving hem_res.quasiMeasurePreserving)

private lemma aestronglyMeasurable_box_intervalSlice {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {g : (Fin (n + 1) → ℝ) → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i)) (ht : t ∈ Set.Icc (a i) (b i)) :
    AEStronglyMeasurable (fun y => ∫ r in Set.uIcc s t, |g (i.insertNth r y)|)
      (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) := by
  let face : Set (Fin n → ℝ) := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have h_sub_Icc : Set.uIcc s t ⊆ Set.Icc (a i) (b i) := uIcc_subset_Icc hs ht
  have h_cont_prod : ContinuousOn
      (fun z : ℝ × (Fin n → ℝ) => |g (i.insertNth z.1 z.2)|)
      (Set.uIcc s t ×ˢ face) := by
    refine (hg.comp (continuous_insertNth_prod i).continuousOn ?_).abs
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    exact insertNth_mem_Icc i (h_sub_Icc hr) hy
  have h_meas_prod : AEStronglyMeasurable
      (fun z : ℝ × (Fin n → ℝ) => |g (i.insertNth z.1 z.2)|)
      ((volume.restrict (Set.uIcc s t)).prod (volume.restrict face)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact h_cont_prod.aestronglyMeasurable (measurableSet_uIcc.prod measurableSet_Icc)
  exact h_meas_prod.prod_swap.integral_prod_right'

private lemma eLpNorm_box_intervalSlice_le {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i)) (ht : t ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => ∫ r in Set.uIcc s t, |g (i.insertNth r y)|) p
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹) *
        eLpNorm g p (volume.restrict (Set.Icc a b)) := by
  let face : Set (Fin n → ℝ) := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let μ_st : Measure ℝ := volume.restrict (Set.uIcc s t)
  have hμ_st_univ : μ_st Set.univ = ENNReal.ofReal |s - t| := by
    simp [μ_st, Set.uIcc, Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h_sub_Icc : Set.uIcc s t ⊆ Set.Icc (a i) (b i) := uIcc_subset_Icc hs ht
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) :=
    hg.aestronglyMeasurable measurableSet_Icc
  have hslice_meas : AEStronglyMeasurable
      (fun y => ∫ r in Set.uIcc s t, |g (i.insertNth r y)|) (volume.restrict face) :=
    aestronglyMeasurable_box_intervalSlice i hg hs ht
  have h_fibre : ∀ y ∈ face,
      ‖∫ r in Set.uIcc s t, |g (i.insertNth r y)|‖ₑ ^ p.toReal ≤
        (ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
          ∫⁻ r in Set.Icc (a i) (b i), ‖g (i.insertNth r y)‖ₑ ^ p.toReal := by
    intro y hy
    have hgy_cont : ContinuousOn (fun r => g (i.insertNth r y)) (Set.Icc (a i) (b i)) :=
      hg.comp (continuous_insertNth_left i y).continuousOn fun r hr => insertNth_mem_Icc i hr hy
    have hgy_st : AEStronglyMeasurable (fun r => g (i.insertNth r y)) μ_st :=
      (hgy_cont.mono h_sub_Icc).aestronglyMeasurable measurableSet_uIcc
    have h1 : ‖∫ r in Set.uIcc s t, |g (i.insertNth r y)|‖ₑ ≤
        eLpNorm (fun r => g (i.insertNth r y)) 1 μ_st := by
      rw [eLpNorm_one_eq_lintegral_enorm hgy_st]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      exact lintegral_congr fun r => by simp
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hgy_st
    simp only [ENNReal.toReal_one, div_one, one_div, hμ_st_univ] at h2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hgy_st, one_div] at h2
    have h3 : ‖∫ r in Set.uIcc s t, |g (i.insertNth r y)|‖ₑ ≤
        ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹) *
          (∫⁻ r, ‖g (i.insertNth r y)‖ₑ ^ p.toReal ∂μ_st) ^ p.toReal⁻¹ := by
      rw [mul_comm]
      exact h1.trans h2
    have h4 : (∫⁻ r, ‖g (i.insertNth r y)‖ₑ ^ p.toReal ∂μ_st) ≤
        ∫⁻ r in Set.Icc (a i) (b i), ‖g (i.insertNth r y)‖ₑ ^ p.toReal :=
      lintegral_mono_set h_sub_Icc
    calc
      ‖∫ r in Set.uIcc s t, |g (i.insertNth r y)|‖ₑ ^ p.toReal ≤
          (ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹) *
            (∫⁻ r, ‖g (i.insertNth r y)‖ₑ ^ p.toReal ∂μ_st) ^ p.toReal⁻¹) ^ p.toReal :=
        ENNReal.rpow_le_rpow h3 hp_pos.le
      _ = (ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            ∫⁻ r, ‖g (i.insertNth r y)‖ₑ ^ p.toReal ∂μ_st := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.rpow_inv_rpow hp_pos.ne']
      _ ≤ (ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            ∫⁻ r in Set.Icc (a i) (b i), ‖g (i.insertNth r y)‖ₑ ^ p.toReal :=
        mul_le_mul_right h4 _
  have h_int_le :
      (∫⁻ y in face, ‖∫ r in Set.uIcc s t, |g (i.insertNth r y)|‖ₑ ^ p.toReal) ≤
        (ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
          ∫⁻ x in Set.Icc a b, ‖g x‖ₑ ^ p.toReal := by
    have h_ae : ∀ᵐ y ∂volume.restrict face,
        ‖∫ r in Set.uIcc s t, |g (i.insertNth r y)|‖ₑ ^ p.toReal ≤
          (ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
            ∫⁻ r in Set.Icc (a i) (b i), ‖g (i.insertNth r y)‖ₑ ^ p.toReal :=
      (ae_restrict_mem measurableSet_Icc).mono h_fibre
    refine (lintegral_mono_ae h_ae).trans (le_of_eq ?_)
    rw [lintegral_const_mul'']
    · rw [lintegral_box_eq_lintegral_face_Icc a b i (fun x => ‖g x‖ₑ ^ p.toReal)
        (hg_meas.enorm.pow_const p.toReal)]
    · let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      have hem : MeasurePreserving e volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
      have hpre : e ⁻¹' Set.Icc a b = Set.Icc (a i) (b i) ×ˢ face :=
        ((Fin.insertNthOrderIso (fun _ : Fin (n + 1) => ℝ) i).preimage_Icc a b).trans
          (Icc_prod_eq _ _)
      have hem_res : MeasurePreserving e
          ((volume.restrict (Set.Icc (a i) (b i))).prod (volume.restrict face))
          (volume.restrict (Set.Icc a b)) := by
        have h1 := hem.restrict_preimage_emb e.measurableEmbedding (Set.Icc a b)
        rwa [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
      exact AEMeasurable.lintegral_prod_left (f := fun r y => ‖g (e (r, y))‖ₑ ^ p.toReal)
        ((hg_meas.enorm.pow_const p.toReal).comp_quasiMeasurePreserving
          hem_res.quasiMeasurePreserving)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hslice_meas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hg_meas]
  simp only [one_div]
  calc
    (∫⁻ y in face, ‖∫ r in Set.uIcc s t, |g (i.insertNth r y)|‖ₑ ^ p.toReal) ^ p.toReal⁻¹ ≤
        ((ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹)) ^ p.toReal *
          ∫⁻ x in Set.Icc a b, ‖g x‖ₑ ^ p.toReal) ^ p.toReal⁻¹ :=
      ENNReal.rpow_le_rpow h_int_le (inv_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹) *
          (∫⁻ x in Set.Icc a b, ‖g x‖ₑ ^ p.toReal) ^ p.toReal⁻¹ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le),
        ENNReal.rpow_rpow_inv hp_pos.ne']

/-- **Slice continuity on a box**: for `1 ≤ p < ∞`, `u` of class `C¹` near the closed box
`Set.Icc a b` (`a ≤ b`), and slice coordinates `s, t ∈ [a_i, b_i]`, the `L^p` norm of the slice
difference `y ↦ u (i.insertNth s y) - u (i.insertNth t y)` over the remaining coordinates is at
most `|s - t| ^ (1 - 1 / p)` times the box `L^p` norm of the `i`-th partial derivative. -/
theorem box_c1_slice_holder_of_ne_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i)) (ht : t ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) p
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
          (volume.restrict (Set.Icc a b)) := by
  let _ := hab
  let face : Set (Fin n → ℝ) := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let du : (Fin (n + 1) → ℝ) → ℝ := fun x => fderiv ℝ u x (Pi.single i 1)
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hdu_cont : ContinuousOn du (Set.Icc a b) := continuousOn_partial_of_contDiffAt i hu
  have h_sub_Icc : Set.uIcc s t ⊆ Set.Icc (a i) (b i) := uIcc_subset_Icc hs ht
  have h_pt : ∀ y ∈ face,
      ‖u (i.insertNth s y) - u (i.insertNth t y)‖ ≤
        ‖∫ r in Set.uIcc s t, |du (i.insertNth r y)|‖ := by
    intro y hy
    have h_deriv : ∀ r ∈ Set.uIcc t s,
        HasDerivAt (fun r => u (i.insertNth r y)) (du (i.insertNth r y)) r :=
      fun r hr => hasDerivAt_slice i hu hy (h_sub_Icc (uIcc_comm t s ▸ hr))
    have h_cont : ContinuousOn (fun r => du (i.insertNth r y)) (Set.uIcc t s) :=
      hdu_cont.comp (continuous_insertNth_left i y).continuousOn fun r hr =>
        insertNth_mem_Icc i (h_sub_Icc (uIcc_comm t s ▸ hr)) hy
    have h_ftc : ∫ r in t..s, du (i.insertNth r y) =
        u (i.insertNth s y) - u (i.insertNth t y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable
    have h_abs_nn : 0 ≤ ∫ r in Set.uIcc s t, |du (i.insertNth r y)| :=
      setIntegral_nonneg measurableSet_uIcc fun _ _ => abs_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg h_abs_nn, ← h_ftc]
    rcases le_total t s with hts | hst
    · rw [intervalIntegral.integral_of_le hts, ← integral_Icc_eq_integral_Ioc,
        uIcc_of_ge hts]
      exact abs_integral_le_integral_abs
    · rw [intervalIntegral.integral_of_ge hst, abs_neg, ← integral_Icc_eq_integral_Ioc,
        uIcc_of_le hst]
      exact abs_integral_le_integral_abs
  have h_diff_cont : ContinuousOn
      (fun y => u (i.insertNth s y) - u (i.insertNth t y)) face :=
    (hu_cont.comp (continuous_insertNth_right i s).continuousOn
      fun _ hy => insertNth_mem_Icc i hs hy).sub
      (hu_cont.comp (continuous_insertNth_right i t).continuousOn
        fun _ hy => insertNth_mem_Icc i ht hy)
  have h_mono :
      eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) p (volume.restrict face) ≤
        eLpNorm (fun y => ∫ r in Set.uIcc s t, |du (i.insertNth r y)|) p
          (volume.restrict face) :=
    eLpNorm_mono_ae (h_diff_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono h_pt)
  exact h_mono.trans (eLpNorm_box_intervalSlice_le i hp hp_top hdu_cont hs ht)

/-- **Evans, §5.5, Theorem 1, step 1 of the proof (printed p. 272), flat face**: for `1 ≤ p < ∞`,
`u` of class `C¹` near the closed box `Set.Icc a b` (`a ≤ b`, `a_i < b_i`), and any coordinate
value `c ∈ [a_i, b_i]` (in particular the faces `c = a_i` and `c = b_i`), the `L^p` norm of
`y ↦ u (i.insertNth c y)` on the face is bounded by `(b_i - a_i) ^ (-1 / p) * ‖u‖_{L^p(box)}`
plus `(b_i - a_i) ^ (1 - 1 / p) * ‖∂_i u‖_{L^p(box)}`. -/
theorem box_c1_face_trace_le_of_ne_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) (hi : a i < b i) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth c y)) p
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ *
          eLpNorm u p (volume.restrict (Set.Icc a b)) +
        ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹) *
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
            (volume.restrict (Set.Icc a b)) := by
  let _ := hab
  let face : Set (Fin n → ℝ) := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let du : (Fin (n + 1) → ℝ) → ℝ := fun x => fderiv ℝ u x (Pi.single i 1)
  have hba_pos : 0 < b i - a i := sub_pos.mpr hi
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hdu_cont : ContinuousOn du (Set.Icc a b) := continuousOn_partial_of_contDiffAt i hu
  let f₁ : (Fin n → ℝ) → ℝ :=
    (b i - a i)⁻¹ • fun y => ∫ r in Set.uIcc (a i) (b i), |u (i.insertNth r y)|
  let f₂ : (Fin n → ℝ) → ℝ :=
    fun y => ∫ r in Set.uIcc (a i) (b i), |du (i.insertNth r y)|
  have h_pt : ∀ y ∈ face, ‖u (i.insertNth c y)‖ ≤ ‖(f₁ + f₂) y‖ := by
    intro y hy
    have h_uy_cont : ContinuousOn (fun t => |u (i.insertNth t y)|) (Set.Icc (a i) (b i)) :=
      (hu_cont.comp (continuous_insertNth_left i y).continuousOn
        fun r hr => insertNth_mem_Icc i hr hy).abs
    have h_duy_cont : ContinuousOn (fun t => du (i.insertNth t y)) (Set.Icc (a i) (b i)) :=
      hdu_cont.comp (continuous_insertNth_left i y).continuousOn
        fun r hr => insertNth_mem_Icc i hr hy
    have h_each : ∀ t ∈ Set.Icc (a i) (b i),
        |u (i.insertNth c y)| ≤ |u (i.insertNth t y)| + f₂ y := by
      intro t ht
      have h_sub : Set.uIcc t c ⊆ Set.Icc (a i) (b i) := uIcc_subset_Icc ht hc
      have h_deriv : ∀ r ∈ Set.uIcc t c,
          HasDerivAt (fun r => u (i.insertNth r y)) (du (i.insertNth r y)) r :=
        fun r hr => hasDerivAt_slice i hu hy (h_sub hr)
      have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
        (h_duy_cont.mono h_sub).intervalIntegrable
      have h_uc_eq : u (i.insertNth c y) =
          u (i.insertNth t y) + ∫ r in t..c, du (i.insertNth r y) := by linarith
      have h_int_le : |∫ r in t..c, du (i.insertNth r y)| ≤ f₂ y := by
        dsimp only [f₂]
        rw [uIcc_of_le hi.le]
        rcases le_total t c with htc | hct
        · rw [intervalIntegral.integral_of_le htc, ← integral_Icc_eq_integral_Ioc]
          refine abs_integral_le_integral_abs.trans ?_
          exact setIntegral_mono_set h_duy_cont.abs.integrableOn_Icc
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall fun _ hr => (uIcc_of_le htc ▸ h_sub) hr)
        · rw [intervalIntegral.integral_of_ge hct, abs_neg, ← integral_Icc_eq_integral_Ioc]
          refine abs_integral_le_integral_abs.trans ?_
          exact setIntegral_mono_set h_duy_cont.abs.integrableOn_Icc
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall fun _ hr => (uIcc_of_ge hct ▸ h_sub) hr)
      calc
        |u (i.insertNth c y)| =
            |u (i.insertNth t y) + ∫ r in t..c, du (i.insertNth r y)| := by rw [h_uc_eq]
        _ ≤ |u (i.insertNth t y)| + |∫ r in t..c, du (i.insertNth r y)| := abs_add_le _ _
        _ ≤ |u (i.insertNth t y)| + f₂ y := add_le_add_right h_int_le _
    have hvol_ne_top : volume (Set.Icc (a i) (b i)) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have h_int_mono := setIntegral_mono_on (integrableOn_const hvol_ne_top)
      (Integrable.add h_uy_cont.integrableOn_Icc (integrableOn_const hvol_ne_top))
      measurableSet_Icc h_each
    have hvol_real : volume.real (Set.Icc (a i) (b i)) = b i - a i := by
      simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hba_pos.le]
    have h_add_int : (∫ t in Set.Icc (a i) (b i), (|u (i.insertNth t y)| + f₂ y)) =
        (∫ t in Set.Icc (a i) (b i), |u (i.insertNth t y)|) +
          (b i - a i) * f₂ y := by
      rw [integral_add h_uy_cont.integrableOn_Icc (integrableOn_const hvol_ne_top),
        setIntegral_const, hvol_real, smul_eq_mul]
    rw [setIntegral_const, hvol_real, smul_eq_mul] at h_int_mono
    change (b i - a i) * |u (i.insertNth c y)| ≤
        ∫ t in Set.Icc (a i) (b i), (|u (i.insertNth t y)| + f₂ y) at h_int_mono
    rw [h_add_int] at h_int_mono
    rw [← le_div_iff₀' hba_pos, div_eq_inv_mul, mul_add,
      inv_mul_cancel_left₀ hba_pos.ne'] at h_int_mono
    have hf₁_nn : 0 ≤ f₁ y := by
      dsimp only [f₁, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hba_pos.le)
        (setIntegral_nonneg measurableSet_uIcc fun _ _ => abs_nonneg _)
    have hf₂_nn : 0 ≤ f₂ y :=
      setIntegral_nonneg measurableSet_uIcc fun _ _ => abs_nonneg _
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (add_nonneg hf₁_nn hf₂_nn)]
    dsimp only [f₁, Pi.smul_apply, smul_eq_mul]
    rwa [uIcc_of_le hi.le]
  have ha_mem : a i ∈ Set.Icc (a i) (b i) := left_mem_Icc.mpr hi.le
  have hb_mem : b i ∈ Set.Icc (a i) (b i) := right_mem_Icc.mpr hi.le
  have h_f₁_bound :
      eLpNorm f₁ p (volume.restrict face) ≤
        ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ *
          eLpNorm u p (volume.restrict (Set.Icc a b)) := by
    dsimp only [f₁]
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hba_pos.le)]
    have h_slice := eLpNorm_box_intervalSlice_le i hp hp_top hu_cont ha_mem hb_mem
    rw [abs_sub_comm, abs_of_pos hba_pos] at h_slice
    calc
      ENNReal.ofReal (b i - a i)⁻¹ *
          eLpNorm (fun y => ∫ r in Set.uIcc (a i) (b i), |u (i.insertNth r y)|) p
            (volume.restrict face) ≤
        ENNReal.ofReal (b i - a i)⁻¹ *
          (ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹) *
            eLpNorm u p (volume.restrict (Set.Icc a b))) :=
        mul_le_mul_right h_slice _
      _ = (ENNReal.ofReal (b i - a i)⁻¹ * ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹)) *
            eLpNorm u p (volume.restrict (Set.Icc a b)) := by ring
      _ = ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ *
            eLpNorm u p (volume.restrict (Set.Icc a b)) := by
        congr 1
        have h_ne_zero : ENNReal.ofReal (b i - a i) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hba_pos).ne'
        rw [ENNReal.ofReal_inv_of_pos hba_pos,
          ENNReal.rpow_sub _ _ h_ne_zero ENNReal.ofReal_ne_top, ENNReal.rpow_one,
          ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal (b i - a i) ^ p.toReal⁻¹)⁻¹,
          ← mul_assoc, ENNReal.inv_mul_cancel h_ne_zero ENNReal.ofReal_ne_top, one_mul,
          ENNReal.inv_rpow]
  have h_f₂_bound :
      eLpNorm f₂ p (volume.restrict face) ≤
        ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹) *
          eLpNorm du p (volume.restrict (Set.Icc a b)) := by
    have h_slice := eLpNorm_box_intervalSlice_le i hp hp_top hdu_cont ha_mem hb_mem
    rwa [abs_sub_comm, abs_of_pos hba_pos] at h_slice
  have h_uc_cont : ContinuousOn (fun y => u (i.insertNth c y)) face :=
    hu_cont.comp (continuous_insertNth_right i c).continuousOn
      fun _ hy => insertNth_mem_Icc i hc hy
  calc
    eLpNorm (fun y => u (i.insertNth c y)) p (volume.restrict face) ≤
        eLpNorm (f₁ + f₂) p (volume.restrict face) :=
      eLpNorm_mono_ae (h_uc_cont.aestronglyMeasurable measurableSet_Icc)
        ((ae_restrict_mem measurableSet_Icc).mono h_pt)
    _ ≤ eLpNorm f₁ p (volume.restrict face) + eLpNorm f₂ p (volume.restrict face) :=
      eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ *
          eLpNorm u p (volume.restrict (Set.Icc a b)) +
        ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹) *
          eLpNorm du p (volume.restrict (Set.Icc a b)) :=
      add_le_add h_f₁_bound h_f₂_bound

/-- **Slice increments at `p = ∞`** (the endpoint of `box_c1_slice_holder`): for `u` of class
`C¹` near the closed box `Set.Icc a b` (`a ≤ b`) and `s, t ∈ [a_i, b_i]`, the `L^∞` norm on the
`i`-th face of `y ↦ u (i.insertNth s y) - u (i.insertNth t y)` is at most `|s - t|` times the box
`L^∞` norm of the `i`-th partial derivative. A collapsed side makes both sides trivial. -/
theorem box_c1_slice_holder_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1))
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i)) (ht : t ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) ⊤
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      ENNReal.ofReal |s - t| *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤
          (volume.restrict (Set.Icc a b)) := by
  by_cases hface : ∀ j : Fin n, a (i.succAbove j) < b (i.succAbove j)
  · rcases eq_or_ne s t with rfl | hst
    · simp
    have hi : a i < b i := lt_of_le_of_ne (hab i) fun h =>
      hst (le_antisymm (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2]))
    have hlt : ∀ j, a j < b j := i.forall_iff_succAbove.mpr ⟨hi, hface⟩
    have hu_cont : ContinuousOn u (Set.Icc a b) :=
      fun x hx => (hu x hx).continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun y => u (i.insertNth s y) - u (i.insertNth t y))
        (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      (hu_cont.comp (continuous_insertNth_right i s).continuousOn
          fun _ hy => insertNth_mem_Icc i hs hy).sub
        (hu_cont.comp (continuous_insertNth_right i t).continuousOn
          fun _ hy => insertNth_mem_Icc i ht hy)
    exact BoxEndpoint.eLpNorm_top_restrict_le_of_forall measurableSet_Icc hcont
      fun y hy => BoxEndpoint.enorm_insertNth_sub_le hlt i hu hy hs ht
  · push Not at hface
    obtain ⟨j, hj⟩ := hface
    rw [BoxEndpoint.eLpNorm_restrict_Icc_eq_zero_of_le (a := a ∘ i.succAbove)
      (b := b ∘ i.succAbove) j hj]
    exact zero_le

/-- **Face trace at `p = ∞`** (the endpoint of `box_c1_face_trace_le`, whose constants
specialize to `1` and `b_i - a_i`): for `u` of class `C¹` near the closed box `Set.Icc a b`
(`a ≤ b`, `a_i < b_i`) and `c ∈ [a_i, b_i]`, the `L^∞` norm on the face of
`y ↦ u (i.insertNth c y)` is at most `‖u‖_{L^∞(box)} + (b_i - a_i) ‖∂_i u‖_{L^∞(box)}`. The proof
gives the stronger bound by `‖u‖_{L^∞(box)}` alone. -/
theorem box_c1_face_trace_le_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) (hi : a i < b i)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth c y)) ⊤
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      eLpNorm u ⊤ (volume.restrict (Set.Icc a b)) +
        ENNReal.ofReal (b i - a i) *
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤
            (volume.restrict (Set.Icc a b)) := by
  let _ := hab
  by_cases hface : ∀ j : Fin n, a (i.succAbove j) < b (i.succAbove j)
  · have hlt : ∀ j, a j < b j := i.forall_iff_succAbove.mpr ⟨hi, hface⟩
    have hu_cont : ContinuousOn u (Set.Icc a b) :=
      fun x hx => (hu x hx).continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun y => u (i.insertNth c y))
        (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      hu_cont.comp (continuous_insertNth_right i c).continuousOn
        fun _ hy => insertNth_mem_Icc i hc hy
    exact (BoxEndpoint.eLpNorm_top_restrict_le_of_forall measurableSet_Icc hcont
      fun y hy => BoxEndpoint.enorm_le_eLpNorm_top_restrict_Icc hlt hu_cont
        (insertNth_mem_Icc i hc hy)).trans le_self_add
  · push Not at hface
    obtain ⟨j, hj⟩ := hface
    rw [BoxEndpoint.eLpNorm_restrict_Icc_eq_zero_of_le (a := a ∘ i.succAbove)
      (b := b ∘ i.succAbove) j hj]
    exact zero_le

/-- **Slice continuity on a box, `1 ≤ p ≤ ∞`**: for `u` of class `C¹` near the closed box
`Set.Icc a b` (`a ≤ b`) and `s, t ∈ [a_i, b_i]`, the `L^p` norm of the slice difference
`y ↦ u (i.insertNth s y) - u (i.insertNth t y)` over the remaining coordinates is at most
`|s - t| ^ (1 - 1 / p)` times the box `L^p` norm of the `i`-th partial derivative; at `p = ∞`
the factor is `|s - t|` and the proof is `box_c1_slice_holder_top`. -/
theorem box_c1_slice_holder {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i)) (ht : t ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) p
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      ENNReal.ofReal |s - t| ^ (1 - p.toReal⁻¹) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
          (volume.restrict (Set.Icc a b)) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    simpa using box_c1_slice_holder_top hab i hu hs ht
  · exact box_c1_slice_holder_of_ne_top hab i hp hp_top hu hs ht

/-- **Face trace on a box, `1 ≤ p ≤ ∞`** (Evans, §5.5, Theorem 1, step 1 of the proof, printed
p. 272, flat face): for `u` of class `C¹` near the closed box `Set.Icc a b` (`a ≤ b`,
`a_i < b_i`) and `c ∈ [a_i, b_i]`, the `L^p` norm of `y ↦ u (i.insertNth c y)` on the face is
bounded by `(b_i - a_i) ^ (-1 / p) * ‖u‖_{L^p(box)}` plus
`(b_i - a_i) ^ (1 - 1 / p) * ‖∂_i u‖_{L^p(box)}`; at `p = ∞` the constants are `1` and `b_i - a_i`
and the proof is `box_c1_face_trace_le_top`. -/
theorem box_c1_face_trace_le {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) (hi : a i < b i) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth c y)) p
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹ *
          eLpNorm u p (volume.restrict (Set.Icc a b)) +
        ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹) *
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
            (volume.restrict (Set.Icc a b)) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    simpa using box_c1_face_trace_le_top hab i hi hu hc
  · exact box_c1_face_trace_le_of_ne_top hab i hi hp hp_top hu hc

end
end AnalysisBase.Sobolev
