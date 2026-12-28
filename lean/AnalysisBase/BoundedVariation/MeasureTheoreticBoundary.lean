/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.MeasureTheoreticBoundary

/-!
# Measure-theoretic interior, exterior, and boundary

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Definition 5.13, Remark, and Lemma 5.9 (p. 250); cf. also Definition 5.7 (p. 235).

* `AnalysisBase.BoundedVariation.measureTheoreticInterior E` (Definition 5.13): points `x ∈ ℝ^n`
  where `ℒⁿ(B(x, r) \ E) / ℒⁿ(B(x, r)) → 0` as `r → 0⁺` (points of density one when `E` is
  Lebesgue-measurable).
* `AnalysisBase.BoundedVariation.measureTheoreticExterior E` (Definition 5.13): points `x ∈ ℝ^n`
  where `ℒⁿ(B(x, r) ∩ E) / ℒⁿ(B(x, r)) → 0` as `r → 0⁺` (points of density zero).
* `AnalysisBase.BoundedVariation.measureTheoreticBoundary E` (Definition 5.7 / Remark p. 250):
  `ℝ^n \ (measureTheoreticInterior E ∪ measureTheoreticExterior E)`.
* `AnalysisBase.BoundedVariation.measurableSet_measureTheoreticInterior`,
  `AnalysisBase.BoundedVariation.measurableSet_measureTheoreticExterior`,
  `AnalysisBase.BoundedVariation.measurableSet_measureTheoreticBoundary` (Lemma 5.9(i)): all three
  sets are Borel measurable, for arbitrary `E ⊆ ℝ^n`.
* `AnalysisBase.BoundedVariation.measure_symmDiff_measureTheoreticInterior` (Lemma 5.9(ii)): for
  Lebesgue-measurable `E` (`NullMeasurableSet E volume`), `ℒⁿ(E ∆ I) = 0`.

Since `ℒⁿ(B(x, r)) = r^n ℒⁿ(B(0, 1))` with `0 < ℒⁿ(B(0, 1)) < ∞`, dividing by `ℒⁿ(B(x, r))`
defines the exact same sets as dividing by `r^n` as in Definition 5.13; see
`mem_measureTheoreticInterior_iff_div_rpow` and `mem_measureTheoreticExterior_iff_div_rpow`.
-/

set_option autoImplicit false

namespace AnalysisBase.BoundedVariation

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem measureTheoreticInterior_eq_exterior_compl {n : ℕ} (s : Set (E n)) :
    measureTheoreticInterior s = measureTheoreticExterior sᶜ := by
  rfl

/-- Equivalence between dividing by `ℒⁿ(B(x, r))` and dividing by `r^n` as written in
Evans–Gariepy, Definition 5.13 (p. 250), for the measure-theoretic exterior. -/
theorem mem_measureTheoreticExterior_iff_div_rpow {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ measureTheoreticExterior s ↔
      Tendsto (fun r : ℝ => volume (closedBall x r ∩ s) / ENNReal.ofReal (r ^ n))
        (𝓝[>] 0) (𝓝 0) := by
  set ω : ℝ≥0∞ := volume (closedBall (0 : E n) 1)
  have hω0 : ω ≠ 0 := (measure_closedBall_pos volume (0 : E n) one_pos).ne'
  have hωtop : ω ≠ ∞ := measure_closedBall_lt_top.ne
  have hcongr1 :
      (fun r : ℝ => volume (closedBall x r ∩ s) / ENNReal.ofReal (r ^ n)) =ᶠ[𝓝[>] 0]
        fun r : ℝ => ω * (volume (closedBall x r ∩ s) / volume (closedBall x r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hvol : volume (closedBall x r) = ENNReal.ofReal (r ^ n) * ω := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.addHaar_closedBall' (μ := (volume : Measure (E n))) x hr'.le
    have hr0 : ENNReal.ofReal (r ^ n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hr' n)).ne'
    have hrtop : ENNReal.ofReal (r ^ n) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [hvol, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hr0) (Or.inl hrtop), ← mul_assoc, ← mul_assoc,
      mul_comm ω _, mul_assoc _ ω ω⁻¹, ENNReal.mul_inv_cancel hω0 hωtop, mul_one]
  constructor
  · intro hx
    refine Tendsto.congr' hcongr1.symm ?_
    simpa using ENNReal.Tendsto.const_mul hx (Or.inr hωtop)
  · intro hx
    have hmul : Tendsto (fun r : ℝ =>
        ω⁻¹ * (volume (closedBall x r ∩ s) / ENNReal.ofReal (r ^ n))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hx (Or.inr (ENNReal.inv_ne_top.mpr hω0))
    refine hmul.congr' ?_
    filter_upwards [hcongr1] with r hr
    rw [hr, ← mul_assoc, ENNReal.inv_mul_cancel hω0 hωtop, one_mul]

/-- Equivalence between dividing by `ℒⁿ(B(x, r))` and dividing by `r^n` as written in
Evans–Gariepy, Definition 5.13 (p. 250), for the measure-theoretic interior. -/
theorem mem_measureTheoreticInterior_iff_div_rpow {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ measureTheoreticInterior s ↔
      Tendsto (fun r : ℝ => volume (closedBall x r \ s) / ENNReal.ofReal (r ^ n))
        (𝓝[>] 0) (𝓝 0) :=
  mem_measureTheoreticExterior_iff_div_rpow (s := sᶜ)

/-- For Lebesgue-measurable `E`, `x` belongs to `measureTheoreticInterior E` if and only if `E`
has density `1` at `x` with respect to closed balls. -/
theorem mem_measureTheoreticInterior_iff_tendsto_one {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : NullMeasurableSet s volume) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ measureTheoreticInterior s ↔
      Tendsto (fun r : ℝ => volume (closedBall x r ∩ s) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 1) := by
  have hsum : ∀ {r : ℝ}, 0 < r →
      volume (closedBall x r ∩ s) / volume (closedBall x r) +
        volume (closedBall x r \ s) / volume (closedBall x r) = 1 := by
    intro r hr
    have h0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr).ne'
    have htop : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    rw [← ENNReal.add_div, measure_inter_add_sdiff₀ _ hs]
    exact ENNReal.div_self h0 htop
  constructor
  · intro hx
    have hcongr :
        (fun r : ℝ => 1 - volume (closedBall x r \ s) / volume (closedBall x r)) =ᶠ[𝓝[>] 0]
          fun r : ℝ => volume (closedBall x r ∩ s) / volume (closedBall x r) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have htop : volume (closedBall x r \ s) / volume (closedBall x r) ≠ ∞ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
        rw [← hsum hr]
        exact le_add_self
      rw [← hsum hr, ENNReal.add_sub_cancel_right htop]
    refine Tendsto.congr' hcongr ?_
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hx (Or.inl ENNReal.one_ne_top)
  · intro hx
    have hcongr :
        (fun r : ℝ => 1 - volume (closedBall x r ∩ s) / volume (closedBall x r)) =ᶠ[𝓝[>] 0]
          fun r : ℝ => volume (closedBall x r \ s) / volume (closedBall x r) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have htop : volume (closedBall x r ∩ s) / volume (closedBall x r) ≠ ∞ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
        rw [← hsum hr]
        exact le_self_add
      rw [← hsum hr, ENNReal.add_sub_cancel_left htop]
    refine Tendsto.congr' hcongr ?_
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hx (Or.inl ENNReal.one_ne_top)

private theorem measurable_measure_closedBall_inter {n : ℕ} {c : Set (E n)} (hc : MeasurableSet c)
    (r : ℝ) :
    Measurable fun x : E n => volume (closedBall x r ∩ c) / volume (closedBall x r) := by
  have hpair : MeasurableSet {p : E n × E n | dist p.2 p.1 ≤ r ∧ p.2 ∈ c} := by
    have h1 : MeasurableSet {p : E n × E n | dist p.2 p.1 ≤ r} :=
      isClosed_le (continuous_snd.dist continuous_fst) continuous_const |>.measurableSet
    have h2 : MeasurableSet {p : E n × E n | p.2 ∈ c} := measurable_snd hc
    exact h1.inter h2
  have hnum : Measurable fun x : E n => volume (closedBall x r ∩ c) := by
    have heq : (fun x : E n => volume (closedBall x r ∩ c)) =
        fun x : E n => volume (Prod.mk x ⁻¹' {p : E n × E n | dist p.2 p.1 ≤ r ∧ p.2 ∈ c}) := by
      funext x
      rfl
    rw [heq]
    exact measurable_measure_prodMk_left hpair
  have hdiv : (fun x : E n => volume (closedBall x r ∩ c) / volume (closedBall x r)) =
      fun x : E n => volume (closedBall x r ∩ c) / volume (closedBall (0 : E n) r) := by
    funext x
    rw [Measure.addHaar_closedBall_center]
  rw [hdiv]
  exact hnum.div_const _

private theorem tendsto_density_zero_iff_dyadic {n : ℕ} (c : Set (E n)) (x : E n) :
    Tendsto (fun r : ℝ => volume (closedBall x r ∩ c) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun j : ℕ =>
        volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) / volume (closedBall x ((2⁻¹ : ℝ) ^ j)))
        atTop (𝓝 0) := by
  have hpow0 : Tendsto (fun j : ℕ => (2⁻¹ : ℝ) ^ j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      (Eventually.of_forall fun j => mem_Ioi.mpr (by positivity))
  constructor
  · exact fun h => h.comp hpow0
  · intro hseq
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hmul : Tendsto (fun j : ℕ =>
        (2 : ℝ≥0∞) ^ n *
          (volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) / volume (closedBall x ((2⁻¹ : ℝ) ^ j))))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hseq (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    rcases Filter.eventually_atTop.mp ((tendsto_order.mp hmul).2 ε hε) with ⟨N, hN⟩
    have hIoo : Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ N) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio ((2⁻¹ : ℝ) ^ N), isOpen_Iio, mem_Iio.mpr (by positivity),
        fun r ⟨hr1, hr0⟩ => ⟨hr0, hr1⟩⟩
    filter_upwards [hIoo] with r ⟨hr0, hrN⟩
    have hex : ∃ k : ℕ, (2⁻¹ : ℝ) ^ k < r :=
      ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))).2 r hr0).exists
    classical
    set m : ℕ := Nat.find hex
    have hm_spec : (2⁻¹ : ℝ) ^ m < r := Nat.find_spec hex
    have hNm : N < m := by
      by_contra hle
      have hpow_le : (2⁻¹ : ℝ) ^ N ≤ (2⁻¹ : ℝ) ^ m :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (not_lt.mp hle)
      linarith
    set j : ℕ := m - 1
    have hj_succ : j + 1 = m := Nat.sub_add_cancel (Nat.one_le_of_lt hNm)
    have hjN : N ≤ j := Nat.le_pred_of_lt hNm
    have hjm : j < m := by omega
    have hr_gt : (2⁻¹ : ℝ) ^ (j + 1) < r := by rwa [hj_succ]
    have hr_le : r ≤ (2⁻¹ : ℝ) ^ j := le_of_not_gt (Nat.find_min hex hjm)
    have hnum_le : volume (closedBall x r ∩ c) ≤ volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) :=
      measure_mono (inter_subset_inter_left c (closedBall_subset_closedBall hr_le))
    have hden_le : volume (closedBall x ((2⁻¹ : ℝ) ^ j)) ≤
        (2 : ℝ≥0∞) ^ n * volume (closedBall x r) := by
      have hscale : (2⁻¹ : ℝ) ^ j = 2 * (2⁻¹ : ℝ) ^ (j + 1) := by
        rw [pow_succ]; ring
      rw [hscale, Measure.addHaar_closedBall_mul_of_pos volume x two_pos,
        finrank_euclideanSpace_fin, ← Measure.addHaar_closedBall_center volume x]
      have h2 : ENNReal.ofReal ((2 : ℝ) ^ n) = (2 : ℝ≥0∞) ^ n := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [h2]
      exact mul_le_mul' le_rfl (measure_mono (closedBall_subset_closedBall hr_gt.le))
    have hB0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr0).ne'
    have hBtop : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hBj0 : volume (closedBall x ((2⁻¹ : ℝ) ^ j)) ≠ 0 :=
      (measure_closedBall_pos volume x (by positivity)).ne'
    have hBjtop : volume (closedBall x ((2⁻¹ : ℝ) ^ j)) ≠ ∞ := measure_closedBall_lt_top.ne
    have hratio : volume (closedBall x r ∩ c) / volume (closedBall x r) ≤
        (2 : ℝ≥0∞) ^ n *
          (volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) / volume (closedBall x ((2⁻¹ : ℝ) ^ j))) := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hB0) (Or.inl hBtop)]
      calc volume (closedBall x r ∩ c)
          ≤ volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) := hnum_le
        _ = (volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) /
              volume (closedBall x ((2⁻¹ : ℝ) ^ j))) *
              volume (closedBall x ((2⁻¹ : ℝ) ^ j)) :=
            (ENNReal.div_mul_cancel hBj0 hBjtop).symm
        _ ≤ (volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) /
              volume (closedBall x ((2⁻¹ : ℝ) ^ j))) *
              ((2 : ℝ≥0∞) ^ n * volume (closedBall x r)) :=
            mul_le_mul' le_rfl hden_le
        _ = (2 : ℝ≥0∞) ^ n *
              (volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) /
                volume (closedBall x ((2⁻¹ : ℝ) ^ j))) *
              volume (closedBall x r) := by ring
    exact le_of_lt (lt_of_le_of_lt hratio (hN j hjN))

/-- **Borel measurability of the measure-theoretic exterior** (Evans–Gariepy, Lemma 5.9(i),
p. 250). -/
theorem measurableSet_measureTheoreticExterior {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (measureTheoreticExterior s) := by
  set c : Set (E n) := toMeasurable volume s
  have hc : MeasurableSet c := measurableSet_toMeasurable volume s
  have heq : measureTheoreticExterior s =
      {x : E n | Tendsto (fun j : ℕ =>
        volume (closedBall x ((2⁻¹ : ℝ) ^ j) ∩ c) / volume (closedBall x ((2⁻¹ : ℝ) ^ j)))
        atTop (𝓝 0)} := by
    ext x
    have hvol : ∀ r : ℝ, volume (closedBall x r ∩ s) = volume (closedBall x r ∩ c) := fun r => by
      rw [inter_comm _ s, inter_comm _ c]
      exact (Measure.measure_toMeasurable_inter_of_sfinite measurableSet_closedBall s).symm
    simp only [measureTheoreticExterior, mem_ofPred_eq, hvol]
    exact tendsto_density_zero_iff_dyadic c x
  rw [heq]
  exact measurableSet_tendsto (𝓝 0)
    (fun j => measurable_measure_closedBall_inter hc ((2⁻¹ : ℝ) ^ j))

/-- **Borel measurability of the measure-theoretic interior** (Evans–Gariepy, Lemma 5.9(i),
p. 250). -/
theorem measurableSet_measureTheoreticInterior {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (measureTheoreticInterior s) := by
  rw [measureTheoreticInterior_eq_exterior_compl]
  exact measurableSet_measureTheoreticExterior sᶜ

/-- **Borel measurability of the measure-theoretic boundary** (Evans–Gariepy, Lemma 5.9(i),
p. 250). -/
theorem measurableSet_measureTheoreticBoundary {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (measureTheoreticBoundary s) :=
  MeasurableSet.univ.diff
    ((measurableSet_measureTheoreticInterior s).union (measurableSet_measureTheoreticExterior s))

/-- **Symmetric difference with the measure-theoretic interior is null** (Evans–Gariepy,
Lemma 5.9(ii), p. 250): for any Lebesgue-measurable set `E ⊆ ℝ^n`,
`ℒⁿ((E \ I) ∪ (I \ E)) = 0`. -/
theorem measure_symmDiff_measureTheoreticInterior {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : NullMeasurableSet s volume) :
    volume (symmDiff s (measureTheoreticInterior s)) = 0 := by
  rw [measure_symmDiff_eq_zero_iff]
  set b : Set (E n) := toMeasurable volume s
  have hb_meas : MeasurableSet b := measurableSet_toMeasurable volume s
  have hb_ae : b =ᵐ[volume] s := hs.toMeasurable_ae_eq
  have hI_eq : measureTheoreticInterior s = measureTheoreticInterior b := by
    ext x
    have hdiff : ∀ r : ℝ, volume (closedBall x r \ s) = volume (closedBall x r \ b) := fun r =>
      measure_congr (ae_eq_set_sdiff EventuallyEq.rfl hb_ae.symm)
    simp only [measureTheoreticInterior, mem_ofPred_eq, hdiff]
  rw [hI_eq]
  refine hb_ae.symm.trans ?_
  change ∀ᵐ x ∂volume, (x ∈ b) = (x ∈ measureTheoreticInterior b)
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure (E n)) hb_meas.compl] with x hx
  have hx' : Tendsto (fun r : ℝ => volume (closedBall x r \ b) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 (bᶜ.indicator (1 : E n → ℝ≥0∞) x)) := by
    refine hx.congr fun r => ?_
    rw [Set.sdiff_eq, inter_comm]
  apply propext
  by_cases hxb : x ∈ b
  · simp only [hxb, true_iff]
    change Tendsto (fun r : ℝ => volume (closedBall x r \ b) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 0)
    simpa [hxb] using hx'
  · simp only [hxb, false_iff]
    intro hmem
    have h1 : Tendsto (fun r : ℝ => volume (closedBall x r \ b) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 1) := by
      simpa [hxb] using hx'
    have h01 : (0 : ℝ≥0∞) = 1 := tendsto_nhds_unique hmem h1
    exact zero_ne_one h01

end AnalysisBase.BoundedVariation
