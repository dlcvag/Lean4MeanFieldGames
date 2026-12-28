/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Differentiation with noncentered balls

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 1.34 (p. 55): if `f ∈ L^p_loc(ℝⁿ)`, `1 ≤ p < ∞`, then for a.e. `x`
`⨍_B |f - f x|^p dy → 0` as `B → {x}` over closed balls `B ∋ x`, `diam B → 0`.

The limit over "all closed balls `B` containing `x` with `diam B → 0`" is stated through an
arbitrary family of balls: for every filter `l` and every `w : ι → ℝⁿ`, `δ : ι → ℝ` with
`δ → 0⁺` along `l` and `x ∈ closedBall (w j) (δ j)` eventually, the averages over the balls
`closedBall (w j) (δ j)` tend to `0`. (A ball of radius `δ` has diameter `2 δ`, so `δ → 0⁺` is
`diam B → 0` for nondegenerate balls.) Taking `ι = ℕ` gives the book's sequences `B_k`, and a
filter on the set of balls gives the limit as `B → {x}`.

The proof applies Mathlib's differentiation theorem for doubling measures
(`IsUnifLocDoublingMeasure.ae_tendsto_average`) to `|f - q|^p`, `q ∈ ℚ`, as in the proof of
Theorem 1.33 in `Lp/LebesgueBesicovitch.lean`. `L^p_loc` is `MemLp f p (volume.restrict K)` for
every compact `K`.
-/

noncomputable section

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {n : ℕ}

/-- Elementary inequality `|a - c|^p ≤ 2^(p-1) (|a - b|^p + |b - c|^p)` for `p ≥ 1`. -/
private lemma norm_sub_rpow_le' (a b c : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ‖a - c‖ ^ p ≤ 2 ^ (p - 1) * (‖a - b‖ ^ p + ‖b - c‖ ^ p) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ‖a - b‖₊ ‖b - c‖₊ hp
  have h' : ((‖a - b‖₊ + ‖b - c‖₊ : ℝ≥0) : ℝ) ^ p ≤
      ((2 : ℝ≥0) ^ (p - 1) * (‖a - b‖₊ ^ p + ‖b - c‖₊ ^ p) : ℝ≥0) := by
    rw [← NNReal.coe_rpow]; exact_mod_cast h
  have h'' : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub a b c
  calc ‖a - c‖ ^ p ≤ (‖a - b‖ + ‖b - c‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h'' (by linarith)
    _ ≤ _ := by simpa using h'

/-- If `f ∈ L^p_loc`, then `|f - c|^p` is integrable on every compact set. -/
private lemma integrableOn_norm_sub_rpow' {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp f (ENNReal.ofReal p) (volume.restrict K)) (c : ℝ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    IntegrableOn (fun y => ‖f y - c‖ ^ p) K volume := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h := (hf K hK).sub (memLp_const c)
  have h0 : ENNReal.ofReal p ≠ 0 := by simpa using (by linarith : 0 < p)
  have := h.integrable_norm_rpow h0 ENNReal.ofReal_ne_top
  simpa [IntegrableOn, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using this

/-- **Differentiation with noncentered balls** (Evans–Gariepy, Theorem 1.34, p. 55).
Let `f ∈ L^p_loc(ℝⁿ)`, `1 ≤ p < ∞` (here: `MemLp f p (volume.restrict K)` for every compact `K`).
Then for Lebesgue-a.e. `x`, whenever closed balls `closedBall (w j) (δ j)` contain `x` eventually
along a filter `l` and `δ → 0⁺` along `l` (so their diameters tend to `0`), the averages
`⨍_{B} |f y - f x|^p dy` over these balls tend to `0`. -/
theorem ae_tendsto_average_norm_sub_rpow_closedBall_mem {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hf : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp f (ENNReal.ofReal p) (volume.restrict K)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n), ∀ {ι : Type*} {l : Filter ι}
      (w : ι → EuclideanSpace ℝ (Fin n)) (δ : ι → ℝ), Tendsto δ l (𝓝[>] 0) →
      (∀ᶠ j in l, x ∈ closedBall (w j) (δ j)) →
      Tendsto (fun j => ⨍ y in closedBall (w j) (δ j), ‖f y - f x‖ ^ p) l (𝓝 0) := by
  have hloc : ∀ c : ℝ, LocallyIntegrable (fun y => ‖f y - c‖ ^ p) volume := fun c =>
    locallyIntegrable_iff.2 fun K hK => integrableOn_norm_sub_rpow' hp hf c hK
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), ∀ q : ℚ, ∀ {ι : Type _} {l : Filter ι}
      (w : ι → EuclideanSpace ℝ (Fin n)) (δ : ι → ℝ), Tendsto δ l (𝓝[>] 0) →
      (∀ᶠ j in l, x ∈ closedBall (w j) (1 * δ j)) →
      Tendsto (fun j => ⨍ y in closedBall (w j) (δ j), ‖f y - (q : ℝ)‖ ^ p) l
        (𝓝 (‖f x - (q : ℝ)‖ ^ p)) :=
    ae_all_iff.2 fun q => by
      filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure
        (EuclideanSpace ℝ (Fin n))) (hloc (q : ℝ)) 1] with x hx ι l w δ hδ hxm using hx w δ hδ hxm
  filter_upwards [hae] with x hx ι l w δ hδ hxm
  have hxm' : ∀ᶠ j in l, x ∈ closedBall (w j) (1 * δ j) := by simpa using hxm
  rw [tendsto_order]
  have hnn : ∀ j, 0 ≤ ⨍ y in closedBall (w j) (δ j), ‖f y - f x‖ ^ p := fun j => by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => by positivity)
  refine ⟨fun a ha => Eventually.of_forall fun j => lt_of_lt_of_le ha (hnn j), fun ε hε => ?_⟩
  have hcont : Continuous fun t : ℝ => 2 ^ p * ‖f x - t‖ ^ p :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
      fun _ => Or.inr (by linarith))
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hcont.isOpen_preimage (Iio ε) isOpen_Iio)
    ⟨f x, by simpa [Real.zero_rpow (by linarith : p ≠ 0)] using hε⟩
  have hq' : 2 ^ p * ‖f x - (q : ℝ)‖ ^ p < ε := hq
  set c : ℝ := ‖(q : ℝ) - f x‖ ^ p with hc
  have hc' : ‖f x - (q : ℝ)‖ ^ p = c := by rw [hc, norm_sub_rev]
  have hlim : Tendsto (fun j => 2 ^ (p - 1) * ((⨍ y in closedBall (w j) (δ j),
      ‖f y - (q : ℝ)‖ ^ p) + c)) l (𝓝 (2 ^ (p - 1) * (c + c))) :=
    ((hc' ▸ hx q w δ hδ hxm').add_const c).const_mul _
  have hval : 2 ^ (p - 1) * (c + c) < ε := by
    have : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; field_simp
    calc 2 ^ (p - 1) * (c + c) = 2 ^ p * c := by rw [this]; ring
      _ = 2 ^ p * ‖f x - (q : ℝ)‖ ^ p := by rw [hc']
      _ < ε := hq'
  filter_upwards [hlim.eventually (gt_mem_nhds hval)] with j hj
  refine lt_of_le_of_lt ?_ hj
  set B := closedBall (w j) (δ j) with hB
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hint1 : IntegrableOn (fun y => ‖f y - (q : ℝ)‖ ^ p) B volume :=
    integrableOn_norm_sub_rpow' hp hf _ hBc
  have hint2 : IntegrableOn (fun y => ‖f y - f x‖ ^ p) B volume :=
    integrableOn_norm_sub_rpow' hp hf _ hBc
  have hint3 : IntegrableOn (fun y => 2 ^ (p - 1) * (‖f y - (q : ℝ)‖ ^ p + c)) B volume :=
    (hint1.add (integrableOn_const hBc.measure_lt_top.ne)).const_mul _
  have hmono : ∫ y in B, ‖f y - f x‖ ^ p ≤
      2 ^ (p - 1) * ((∫ y in B, ‖f y - (q : ℝ)‖ ^ p) + volume.real B * c) := by
    calc ∫ y in B, ‖f y - f x‖ ^ p
        ≤ ∫ y in B, 2 ^ (p - 1) * (‖f y - (q : ℝ)‖ ^ p + c) :=
          integral_mono hint2 hint3 fun y => by
            simpa [hc, norm_sub_rev] using norm_sub_rpow_le' (f y) (q : ℝ) (f x) hp
      _ = _ := by
          rw [integral_const_mul, integral_add hint1
            (integrableOn_const hBc.measure_lt_top.ne), setIntegral_const]
          simp [smul_eq_mul, mul_comm]
  have hA : 0 ≤ ⨍ y in B, ‖f y - (q : ℝ)‖ ^ p := by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => by positivity)
  have hc0 : 0 ≤ c := by positivity
  rw [setAverage_eq, smul_eq_mul]
  by_cases hm : volume.real B = 0
  · rw [hm, inv_zero, zero_mul]
    have := hA; positivity
  · calc (volume.real B)⁻¹ * ∫ y in B, ‖f y - f x‖ ^ p
        ≤ (volume.real B)⁻¹ * (2 ^ (p - 1) * ((∫ y in B, ‖f y - (q : ℝ)‖ ^ p)
            + volume.real B * c)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 measureReal_nonneg)
      _ = 2 ^ (p - 1) * ((volume.real B)⁻¹ * (∫ y in B, ‖f y - (q : ℝ)‖ ^ p) + c) := by
          field_simp
      _ = _ := by rw [setAverage_eq, smul_eq_mul]

end AnalysisBase.Lp
