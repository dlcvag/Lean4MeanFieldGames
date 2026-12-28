/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaSliceBound
import AnalysisBase.GeometricMeasure.CoareaSliceCompact
import AnalysisBase.GeometricMeasure.Isodiametric

/-!
# The coarea inequality for Hausdorff measure

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Remark after
Lemma 3.5 (printed p. 132), the case `l = m`: for `f : ℝ^N → ℝ^m` Lipschitz with constant `K` and
any `A ⊆ ℝ^N`, `∫* H^k(A ∩ f⁻¹{y}) dy ≤ (α(k) α(m) / α(k+m)) K^m H^{k+m}(A)`.

The book says that the proof is similar to that of Lemma 3.5 (iii), step 1 (see
`CoareaSliceBound.lean`): `A` is covered by arbitrary sets `T` of small diameter with total cost
`∑ α(k+m) (diam T / 2)^{k+m}` close to `H^{k+m}(A)`, in place of the Besicovitch balls. A piece `T`
contributes `α(k) (diam T / 2)^k` times the indicator of `closure (f '' T)`, whose volume is at
most `α(m) (K diam T / 2)^m` by the isodiametric inequality. Fatou's lemma then gives the bound.
The book prints `H^{k+1}(A)` on the right; it is a misprint of `H^{k+l}(A)`.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

section Cover

/-- A countable cover of `A` by sets of diameter at most `ofReal ρ` whose total cost is at most
`μH[d] A + ε`: the definition of the Hausdorff measure, also when `μH[d] A = ∞`. -/
theorem exists_cover_cost_le {N : ℕ} (d : ℝ) (A : Set (EuclideanSpace ℝ (Fin N))) {ρ : ℝ}
    (hρ : 0 < ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t : ℕ → Set (EuclideanSpace ℝ (Fin N)), A ⊆ ⋃ n, t n ∧
      (∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal ρ) ∧
      ∑' n, pieceCost d (t n) ≤ (μH[d] : Measure (EuclideanSpace ℝ (Fin N))) A + ε := by
  by_cases h : hausdorffPre d (ENNReal.ofReal ρ) A <
      (μH[d] : Measure (EuclideanSpace ℝ (Fin N))) A + ε
  · simp only [hausdorffPre, iInf_lt_iff] at h
    obtain ⟨t, hcov, hdiam, hsum⟩ := h
    exact ⟨t, hcov, hdiam, hsum.le⟩
  · have htop : (μH[d] : Measure (EuclideanSpace ℝ (Fin N))) A = ⊤ := by
      by_contra hne
      exact h ((hausdorffPre_le_hausdorffMeasure d A (by simpa using hρ)).trans_lt
        (ENNReal.lt_add_right hne hε))
    refine ⟨fun n => closedBall (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin N)) n) (ρ / 2),
      ?_, fun n => ?_, by simp [htop]⟩
    · intro x _
      obtain ⟨n, hn⟩ :=
        (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin N))).exists_dist_lt
          x (by linarith : 0 < ρ / 2)
      exact mem_iUnion.2 ⟨n, by rw [mem_closedBall]; exact hn.le⟩
    · refine (ediam_closedBall_le_two_mul' _ _).trans ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact le_of_eq (by congr 1; ring)

end Cover

section Piece

variable {N m k : ℕ}

/-- The per-piece estimate: the isodiametric inequality in the target and the Lipschitz bound. -/
theorem piece_term {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m)}
    (hf : LipschitzWith K f) (T : Set (EuclideanSpace ℝ (Fin N))) :
    alpha k * (Metric.ediam T / 2) ^ k * volume (closure (f '' T)) ≤
      (alpha k * alpha m / alpha (k + m) * (K : ℝ≥0∞) ^ m) *
        (alpha (k + m) / 2 ^ (k + m) * pieceCost ((k + m : ℕ) : ℝ) T) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hiso := isodiametric_inequality (closure (f '' T))
  rw [← alpha_eq m, Metric.ediam_closure] at hiso
  have hd2 : Metric.ediam (f '' T) / 2 ≤ K * (Metric.ediam T / 2) := by
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (hf.ediam_image_le T) 2
  have hvol : volume (closure (f '' T)) ≤ alpha m * ((K : ℝ≥0∞) * (Metric.ediam T / 2)) ^ m :=
    hiso.trans (by gcongr)
  have hα0 := (alpha_pos (k + m)).ne'
  have hαt := (alpha_lt_top (k + m)).ne
  have hcost : pieceCost ((k + m : ℕ) : ℝ) T = Metric.ediam T ^ (k + m) := by
    have : Nonempty T.Nonempty := ⟨hT⟩
    unfold pieceCost
    rw [iSup_const, ENNReal.rpow_natCast]
  rw [hcost]
  have h1 : alpha k * alpha m / alpha (k + m) * alpha (k + m) = alpha k * alpha m :=
    ENNReal.div_mul_cancel hα0 hαt
  have h2 : alpha (k + m) / 2 ^ (k + m) * Metric.ediam T ^ (k + m) =
      alpha (k + m) * (Metric.ediam T / 2) ^ (k + m) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
  rw [h2]
  calc alpha k * (Metric.ediam T / 2) ^ k * volume (closure (f '' T))
      ≤ alpha k * (Metric.ediam T / 2) ^ k *
          (alpha m * ((K : ℝ≥0∞) * (Metric.ediam T / 2)) ^ m) := by gcongr
    _ = (alpha k * alpha m / alpha (k + m) * alpha (k + m)) * (K : ℝ≥0∞) ^ m *
          (Metric.ediam T / 2) ^ (k + m) := by
        rw [h1, mul_pow, pow_add]; ring
    _ = _ := by ring

end Piece

/-- **The coarea inequality for Hausdorff measure** (Evans–Gariepy, Remark after Lemma 3.5,
p. 132, the case `l = m`). See the module docstring for the proof, which follows that of
Lemma 3.5 (iii) with arbitrary sets of small diameter in place of Besicovitch balls. -/
theorem exists_measurable_slice_bound_hausdorff {N m k : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin N) → 𝔼 m} (hf : LipschitzWith K f)
    (A : Set (EuclideanSpace ℝ (Fin N))) :
    ∃ G : 𝔼 m → ℝ≥0∞, Measurable G ∧
      (∀ y, (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
            volume (Metric.ball (0 : 𝔼 m) 1) /
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + m))) 1)) *
          (K : ℝ≥0∞) ^ m *
          (μHE[k + m] : Measure (EuclideanSpace ℝ (Fin N))) A := by
  set C0 : ℝ≥0∞ := alpha k * alpha m / alpha (k + m) * (K : ℝ≥0∞) ^ m with hC0
  set c' : ℝ≥0∞ := alpha (k + m) / 2 ^ (k + m) with hc'
  have hC0t : C0 ≠ ∞ := by
    have h1 : alpha k * alpha m / alpha (k + m) ≠ ∞ :=
      (ENNReal.div_lt_top (ENNReal.mul_ne_top (alpha_lt_top _).ne (alpha_lt_top _).ne)
        (alpha_pos _).ne').ne
    exact ENNReal.mul_ne_top h1 (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hc't : c' ≠ ∞ :=
    (ENNReal.div_lt_top (alpha_lt_top _).ne (pow_ne_zero _ two_ne_zero)).ne
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hεe : ∀ j : ℕ, ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≠ 0 := fun j => by
    simpa using hε j
  have hcov := fun j : ℕ => exists_cover_cost_le (N := N) ((k + m : ℕ) : ℝ) A (hε j) (hεe j)
  choose t hcover hdiam hsum using hcov
  have hBm : ∀ (j i : ℕ), MeasurableSet (closure (f '' t j i)) := fun j i =>
    isClosed_closure.measurableSet
  set g : ℕ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun j y =>
    ∑' i : ℕ, (alpha k * (Metric.ediam (t j i) / 2) ^ k) *
      (closure (f '' t j i)).indicator 1 y with hg
  have hgm : ∀ j, Measurable (g j) := fun j =>
    Measurable.tsum fun i => (measurable_one.indicator (hBm j i)).const_mul _
  have hint : ∀ j, ∫⁻ y, g j y ≤
      C0 * (c' * ((μH[((k + m : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) A +
        ENNReal.ofReal (1 / ((j : ℝ) + 1)))) := by
    intro j
    simp only [hg]
    rw [lintegral_tsum fun i => ((measurable_one.indicator (hBm j i)).const_mul _).aemeasurable]
    calc ∑' i : ℕ, ∫⁻ y, (alpha k * (Metric.ediam (t j i) / 2) ^ k) *
            (closure (f '' t j i)).indicator 1 y
        = ∑' i : ℕ, (alpha k * (Metric.ediam (t j i) / 2) ^ k) *
            volume (closure (f '' t j i)) := by
          refine tsum_congr fun i => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator (hBm j i)),
            lintegral_indicator_one (hBm j i)]
      _ ≤ ∑' i : ℕ, C0 * (c' * pieceCost ((k + m : ℕ) : ℝ) (t j i)) :=
          ENNReal.tsum_le_tsum fun i => piece_term hf _
      _ = C0 * (c' * ∑' i : ℕ, pieceCost ((k + m : ℕ) : ℝ) (t j i)) := by
          rw [ENNReal.tsum_mul_left]; congr 1; rw [ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr; exact hsum j
  have hpt : ∀ y, (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) (A ∩ f ⁻¹' {y}) ≤
      liminf (fun j => g j y) atTop := by
    intro y
    classical
    rw [euclideanHausdorffMeasure_eq_smul]
    set c : ℝ≥0∞ := alpha k / 2 ^ k with hc
    let P : ℕ → Type := fun j => {i : ℕ // (t j i ∩ f ⁻¹' {y}).Nonempty}
    have hPc : ∀ j, Countable (P j) := fun j => by infer_instance
    have hr0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have key := hausdorffMeasure_le_liminf_tsum (X := EuclideanSpace ℝ (Fin N)) (ι := P)
      (k : ℝ) (A ∩ f ⁻¹' {y}) (l := atTop)
      (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) hr0
      (fun j i => t j i.1 ∩ f ⁻¹' {y})
      (Eventually.of_forall fun j i => (Metric.ediam_mono inter_subset_left).trans (hdiam j i.1))
      (Eventually.of_forall fun j z hz => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover j hz.1)
        exact mem_iUnion.2 ⟨⟨i, ⟨z, hi, hz.2⟩⟩, hi, hz.2⟩)
    calc c * (μH[(k : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) (A ∩ f ⁻¹' {y})
        ≤ c * liminf (fun j => ∑' i : P j, Metric.ediam (t j i.1 ∩ f ⁻¹' {y}) ^ (k : ℝ))
            atTop := by gcongr
      _ = liminf (fun _ : ℕ => c) atTop * liminf (fun j => ∑' i : P j,
            Metric.ediam (t j i.1 ∩ f ⁻¹' {y}) ^ (k : ℝ)) atTop := by rw [liminf_const]
      _ ≤ liminf (fun j => c * ∑' i : P j, Metric.ediam (t j i.1 ∩ f ⁻¹' {y}) ^ (k : ℝ))
            atTop := ENNReal.le_liminf_mul
      _ ≤ liminf (fun j => g j y) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
        have := hPc j
        rw [← ENNReal.tsum_mul_left]
        calc ∑' i : P j, c * Metric.ediam (t j i.1 ∩ f ⁻¹' {y}) ^ (k : ℝ)
            ≤ ∑' i : P j, (alpha k * (Metric.ediam (t j i.1) / 2) ^ k) *
              (closure (f '' t j i.1)).indicator 1 y := by
              refine ENNReal.tsum_le_tsum fun i => ?_
              obtain ⟨z, hz1, hz2⟩ := i.2
              have hy : y ∈ closure (f '' t j i.1) := subset_closure ⟨z, hz1, hz2⟩
              rw [indicator_of_mem hy, Pi.one_apply, mul_one]
              have h1 : Metric.ediam (t j i.1 ∩ f ⁻¹' {y}) ^ (k : ℝ) ≤
                  Metric.ediam (t j i.1) ^ k := by
                rw [← ENNReal.rpow_natCast]
                exact ENNReal.rpow_le_rpow (Metric.ediam_mono inter_subset_left)
                  (Nat.cast_nonneg k)
              calc c * _ ≤ c * Metric.ediam (t j i.1) ^ k := by gcongr
                _ = alpha k * (Metric.ediam (t j i.1) / 2) ^ k := by
                    rw [hc, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
          _ ≤ ∑' i : ℕ, (alpha k * (Metric.ediam (t j i) / 2) ^ k) *
              (closure (f '' t j i)).indicator 1 y :=
              ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : P j => i.1)
                Subtype.val_injective
                (fun i : ℕ => (alpha k * (Metric.ediam (t j i) / 2) ^ k) *
                  (closure (f '' t j i)).indicator 1 y)
  refine ⟨fun y => liminf (fun j => g j y) atTop, Measurable.liminf hgm, hpt, ?_⟩
  have hHE : (μHE[k + m] : Measure (EuclideanSpace ℝ (Fin N))) A =
      c' * (μH[((k + m : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) A :=
    euclideanHausdorffMeasure_eq_smul (k + m) A
  calc ∫⁻ y, liminf (fun j => g j y) atTop ≤ liminf (fun j => ∫⁻ y, g j y) atTop :=
        lintegral_liminf_le hgm
    _ ≤ liminf (fun j : ℕ => C0 * (c' * ((μH[((k + m : ℕ) : ℝ)] :
          Measure (EuclideanSpace ℝ (Fin N))) A + ENNReal.ofReal (1 / ((j : ℝ) + 1)))))
          atTop := liminf_le_liminf (Eventually.of_forall hint)
    _ = C0 * (μHE[k + m] : Measure (EuclideanSpace ℝ (Fin N))) A := by
        rw [hHE]
        refine Tendsto.liminf_eq ?_
        have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h1 : Tendsto (fun j : ℕ => (μH[((k + m : ℕ) : ℝ)] :
            Measure (EuclideanSpace ℝ (Fin N))) A + ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop
            (𝓝 ((μH[((k + m : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin N))) A + 0)) :=
          tendsto_const_nhds.add h0
        have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hc't)
        have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hC0t)
        simpa [mul_assoc] using h3

end AnalysisBase.GeometricMeasure
