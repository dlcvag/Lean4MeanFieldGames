/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.HausdorffLebesgue

/-!
# The upper bound (⋆) for slices of a set by a Lipschitz map

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 3.5, proof, step 1 (printed pp. 128 to 129).
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

/-- The volume of the unit ball of `ℝ^d`: the book's `α(d)`. -/
noncomputable abbrev alpha (d : ℕ) : ℝ≥0∞ :=
  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem alpha_pos (d : ℕ) : 0 < alpha d := by
  unfold alpha; exact measure_ball_pos _ _ one_pos

theorem alpha_lt_top (d : ℕ) : alpha d < ∞ := by
  unfold alpha; exact measure_ball_lt_top

/-- On any metric space, `μHE[d] = (α(d) / 2^d) • μH[d]`: the book's `H^d`. -/
theorem euclideanHausdorffMeasure_eq_smul (d : ℕ) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : Set X) :
    (μHE[d] : Measure X) S = (alpha d / 2 ^ d) * (μH[(d : ℝ)] : Measure X) S := by
  have hc : (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) =
      alpha d / 2 ^ d := by
    have h1 := isAddLeftInvariant_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
    have h2 := Lp.hausdorffMeasure_normalized_eq_volume d
    have h3 := congr($h1 (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    have h4 := congr($h2 (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h3 h4
    have hpos : (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.ball 0 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
    have hfin : (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
    refine (ENNReal.mul_left_inj hpos hfin).mp ?_
    rw [← h3, ← h4]
  rw [euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hc]

theorem alpha_eq (d : ℕ) :
    alpha d = ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hb : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = {0} := by
      ext y; simp [Subsingleton.elim y 0]
    let basis : OrthonormalBasis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0)) :=
      EuclideanSpace.basisFun (Fin 0) ℝ
    have heq : ({0} : Set (EuclideanSpace ℝ (Fin 0))) = parallelepiped basis := by
      simp [parallelepiped]
    rw [alpha, hb, heq, OrthonormalBasis.volume_parallelepiped]
    simp
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    rw [alpha, InnerProductSpace.volume_ball, finrank_euclideanSpace_fin]; simp

theorem volume_closedBall_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal r ^ n * alpha n := by
  rw [Measure.addHaar_closedBall _ x hr, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr]

theorem ediam_closedBall_le_two_mul' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Metric.ediam (closedBall x r) ≤ 2 * ENNReal.ofReal r := by
  calc Metric.ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
        refine Metric.ediam_le_of_forall_dist_le fun a ha b hb => ?_
        have := dist_triangle_right a b x
        rw [mem_closedBall] at ha hb
        linarith
    _ = 2 * ENNReal.ofReal r := by
        rcases le_total 0 r with h | h
        · rw [ENNReal.ofReal_mul (by norm_num)]; simp
        · simp [ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_of_nonpos (by linarith : 2 * r ≤ 0)]

/-- Per-ball estimate: the isodiametric inequality in the target and the Lipschitz bound. -/
theorem ball_term {n m : ℕ} (hmn : m ≤ n) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    alpha (n - m) * ENNReal.ofReal r ^ (n - m) * volume (f '' closedBall x r) ≤
      (alpha (n - m) * alpha m / alpha n * (K : ℝ≥0∞) ^ m) * volume (closedBall x r) := by
  have hiso := isodiametric_inequality (f '' closedBall x r)
  rw [← alpha_eq m] at hiso
  have hdiam : Metric.ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
    refine Metric.ediam_le_of_forall_dist_le fun a ha b hb => ?_
    have := dist_triangle_right a b x
    rw [mem_closedBall] at ha hb
    linarith
  have hd2 : Metric.ediam (f '' closedBall x r) / 2 ≤ K * ENNReal.ofReal r := by
    refine ENNReal.div_le_of_le_mul ?_
    calc Metric.ediam (f '' closedBall x r) ≤ K * Metric.ediam (closedBall x r) :=
          hf.ediam_image_le _
      _ ≤ K * ENNReal.ofReal (2 * r) := by gcongr
      _ = K * ENNReal.ofReal r * 2 := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp [mul_comm, mul_assoc]
  have hvol : volume (f '' closedBall x r) ≤ alpha m * (K * ENNReal.ofReal r) ^ m :=
    hiso.trans (by gcongr)
  have hα0 := (alpha_pos n).ne'
  have hαt := (alpha_lt_top n).ne
  rw [volume_closedBall_eq n x hr]
  have hn : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
  calc alpha (n - m) * ENNReal.ofReal r ^ (n - m) * volume (f '' closedBall x r)
      ≤ alpha (n - m) * ENNReal.ofReal r ^ (n - m) * (alpha m * (K * ENNReal.ofReal r) ^ m) := by
        gcongr
    _ = (alpha (n - m) * alpha m / alpha n * (K : ℝ≥0∞) ^ m) *
          (ENNReal.ofReal r ^ n * alpha n) := by
        have h1 : alpha (n - m) * alpha m / alpha n * alpha n = alpha (n - m) * alpha m :=
          ENNReal.div_mul_cancel hα0 hαt
        have h2 : ENNReal.ofReal r ^ n = ENNReal.ofReal r ^ (n - m) * ENNReal.ofReal r ^ m := by
          rw [← pow_add, ← hn]
        calc _ = alpha (n - m) * alpha m * (K : ℝ≥0∞) ^ m * ENNReal.ofReal r ^ (n - m) *
              ENNReal.ofReal r ^ m := by rw [mul_pow]; ring
          _ = (alpha (n - m) * alpha m / alpha n * alpha n) * (K : ℝ≥0∞) ^ m *
              ENNReal.ofReal r ^ (n - m) * ENNReal.ofReal r ^ m := by rw [h1]
          _ = _ := by rw [h2]; ring

/-- **The bound (⋆)** (Evans–Gariepy, Lemma 3.5, proof, step 1): for every set `A` there is a
measurable function above the slice measure `y ↦ H^{n-m}(A ∩ f⁻¹{y})` whose integral is at most
`α(n-m) α(m) / α(n) · K^m · ℒⁿ(A)`. -/
theorem exists_measurable_slice_bound {n m : ℕ} (hmn : m ≤ n) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ G : EuclideanSpace ℝ (Fin m) → ℝ≥0∞, Measurable G ∧
      (∀ y, (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ≤ (alpha (n - m) * alpha m / alpha n * (K : ℝ≥0∞) ^ m) * volume A := by
  set C0 : ℝ≥0∞ := alpha (n - m) * alpha m / alpha n * (K : ℝ≥0∞) ^ m with hC0
  have hC0t : C0 ≠ ∞ := by
    have h1 : alpha (n - m) * alpha m / alpha n ≠ ∞ :=
      (ENNReal.div_lt_top (ENNReal.mul_ne_top (alpha_lt_top _).ne (alpha_lt_top _).ne)
        (alpha_pos n).ne').ne
    exact ENNReal.mul_ne_top h1 (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hcov : ∀ j : ℕ, ∃ (t : Set (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n) → ℝ),
      t.Countable ∧ t ⊆ A ∧ (∀ x ∈ t, r x ∈ Ioo (0 : ℝ) (1 / ((j : ℝ) + 1))) ∧
      A ⊆ ⋃ x ∈ t, closedBall x (r x) ∧
      ∑' x : t, (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (closedBall (x : EuclideanSpace ℝ (Fin n)) (r x)) ≤
        volume A + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    obtain ⟨t, r, h1, h2, h3, h4, h5⟩ := Besicovitch.exists_closedBall_covering_tsum_measure_le
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (ε := ENNReal.ofReal (1 / ((j : ℝ) + 1)))
      (by simpa using hε j) (fun _ => Ioo 0 (1 / ((j : ℝ) + 1))) A
      (fun x _ δ hδ => ⟨min (1 / ((j : ℝ) + 1)) δ / 2,
        ⟨by have := hε j; positivity, by
          have := min_le_left (1 / ((j : ℝ) + 1)) δ; have := lt_min (hε j) hδ; linarith⟩,
        by have := hε j; positivity,
        by have := min_le_right (1 / ((j : ℝ) + 1)) δ; have := lt_min (hε j) hδ; linarith⟩)
    exact ⟨t, r, h1, h2, h3, h4, h5⟩
  choose t r htc htA hr hcover hsum using hcov
  set d := n - m with hd
  have hBm : ∀ (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
      MeasurableSet (f '' closedBall x ρ) := fun x ρ =>
    ((isCompact_closedBall x ρ).image hf.continuous).isClosed.measurableSet
  set g : ℕ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun j y =>
    ∑' x : t j, (alpha d * ENNReal.ofReal (r j x) ^ d) *
      (f '' closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x)).indicator 1 y with hg
  have hgm : ∀ j, Measurable (g j) := fun j => by
    have := (htc j).to_subtype
    exact Measurable.tsum fun x => (measurable_one.indicator (hBm _ _)).const_mul _
  have hint : ∀ j, ∫⁻ y, g j y ≤ C0 * (volume A + ENNReal.ofReal (1 / ((j : ℝ) + 1))) := by
    intro j
    have hcnt : Countable (t j) := (htc j).to_subtype
    simp only [hg]
    rw [lintegral_tsum fun x => ((measurable_one.indicator (hBm _ _)).const_mul _).aemeasurable]
    calc ∑' x : t j, ∫⁻ y, (alpha d * ENNReal.ofReal (r j x) ^ d) *
            (f '' closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x)).indicator 1 y
        = ∑' x : t j, (alpha d * ENNReal.ofReal (r j x) ^ d) *
            volume (f '' closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x)) := by
          refine tsum_congr fun x => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator (hBm _ _)),
            lintegral_indicator_one (hBm _ _)]
      _ ≤ ∑' x : t j, C0 * volume (closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x)) :=
          ENNReal.tsum_le_tsum fun x => ball_term hmn hf _ (hr j x x.2).1.le
      _ = C0 * ∑' x : t j, volume (closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x)) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hsum j
  have hpt : ∀ y, (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (A ∩ f ⁻¹' {y}) ≤
      liminf (fun j => g j y) atTop := by
    intro y
    classical
    rw [euclideanHausdorffMeasure_eq_smul]
    set c : ℝ≥0∞ := alpha d / 2 ^ d with hc
    let P : ℕ → Type := fun j =>
      {x : t j // (closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x) ∩ f ⁻¹' {y}).Nonempty}
    have hPc : ∀ j, Countable (P j) := fun j => by
      have := (htc j).to_subtype
      infer_instance
    have hr0 : Tendsto (fun j : ℕ => ENNReal.ofReal (2 * (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    have key := hausdorffMeasure_le_liminf_tsum (X := EuclideanSpace ℝ (Fin n)) (ι := P)
      (d : ℝ) (A ∩ f ⁻¹' {y}) (l := atTop)
      (fun j : ℕ => ENNReal.ofReal (2 * (1 / ((j : ℝ) + 1)))) hr0
      (fun j i => closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1) ∩ f ⁻¹' {y})
      (Eventually.of_forall fun j i => by
        refine (Metric.ediam_mono inter_subset_left).trans ?_
        refine (ediam_closedBall_le_two_mul' _ _).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        gcongr
        exact (hr j i.1.1 i.1.2).2.le)
      (Eventually.of_forall fun j z hz => by
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcover j hz.1)
        exact mem_iUnion.2 ⟨⟨⟨x, hx⟩, ⟨z, hzx, hz.2⟩⟩, hzx, hz.2⟩)
    calc c * (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (A ∩ f ⁻¹' {y})
        ≤ c * liminf (fun j => ∑' i : P j, Metric.ediam
            (closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1) ∩ f ⁻¹' {y}) ^ (d : ℝ))
            atTop := by gcongr
      _ = liminf (fun _ : ℕ => c) atTop * liminf (fun j => ∑' i : P j, Metric.ediam
            (closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1) ∩ f ⁻¹' {y}) ^ (d : ℝ))
            atTop := by rw [liminf_const]
      _ ≤ liminf (fun j => c * ∑' i : P j, Metric.ediam
            (closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1) ∩ f ⁻¹' {y}) ^ (d : ℝ))
            atTop := ENNReal.le_liminf_mul
      _ ≤ liminf (fun j => g j y) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
        have := (htc j).to_subtype
        have := hPc j
        rw [← ENNReal.tsum_mul_left]
        calc ∑' i : P j, c * Metric.ediam
              (closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1) ∩ f ⁻¹' {y}) ^ (d : ℝ)
            ≤ ∑' i : P j, (alpha d * ENNReal.ofReal (r j i.1) ^ d) *
              (f '' closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1)).indicator 1 y := by
              refine ENNReal.tsum_le_tsum fun i => ?_
              obtain ⟨z, hz1, hz2⟩ := i.2
              have hy : y ∈ f '' closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1) :=
                ⟨z, hz1, hz2⟩
              rw [indicator_of_mem hy, Pi.one_apply, mul_one]
              have h1 : Metric.ediam
                  (closedBall (i.1 : EuclideanSpace ℝ (Fin n)) (r j i.1) ∩ f ⁻¹' {y}) ^ (d : ℝ) ≤
                  (2 * ENNReal.ofReal (r j i.1)) ^ d := by
                rw [← ENNReal.rpow_natCast]
                exact ENNReal.rpow_le_rpow
                  ((Metric.ediam_mono inter_subset_left).trans (ediam_closedBall_le_two_mul' _ _))
                  (Nat.cast_nonneg d)
              calc c * _ ≤ c * (2 * ENNReal.ofReal (r j i.1)) ^ d := by gcongr
                _ = alpha d * ENNReal.ofReal (r j i.1) ^ d := by
                    rw [mul_pow, hc, ← mul_assoc, ENNReal.div_mul_cancel
                      (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
          _ ≤ ∑' x : t j, (alpha d * ENNReal.ofReal (r j x) ^ d) *
              (f '' closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x)).indicator 1 y :=
              ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : P j => i.1)
                Subtype.val_injective
                (fun x : t j => (alpha d * ENNReal.ofReal (r j x) ^ d) *
                  (f '' closedBall (x : EuclideanSpace ℝ (Fin n)) (r j x)).indicator 1 y)
  refine ⟨fun y => liminf (fun j => g j y) atTop, Measurable.liminf hgm, hpt, ?_⟩
  calc ∫⁻ y, liminf (fun j => g j y) atTop ≤ liminf (fun j => ∫⁻ y, g j y) atTop :=
        lintegral_liminf_le hgm
    _ ≤ liminf (fun j : ℕ => C0 * (volume A + ENNReal.ofReal (1 / ((j : ℝ) + 1)))) atTop :=
        liminf_le_liminf (Eventually.of_forall hint)
    _ = C0 * volume A := by
        refine Tendsto.liminf_eq ?_
        have h0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (Or.inr hC0t)

end AnalysisBase.GeometricMeasure
