/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Riemann–Stieltjes sums against a continuous function of bounded variation

Let `g` be continuous and `h` continuous and of bounded variation on `[0, t]`. The
Riemann–Stieltjes sums `∑_j g(σ_j) (h(τ_{j+1}) - h(τ_j))`, over tagged partitions
`0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t` with tags `σ_j ∈ [τ_j, τ_{j+1}]`, converge to one limit along every
sequence of such partitions whose mesh tends to `0`. This is the deterministic fact behind
Øksendal's Theorem 4.1.5 (integration by parts for the Itô integral), whose term
`∫_0^t B_s df_s` is such a Riemann–Stieltjes integral, taken path by path, with the continuous path
`s ↦ B_s(ω)` as `g` and the path `s ↦ f(s, ω)` as `h`.

The proof writes `h` as the difference of two continuous functions monotone on `[0, t]`: its
variation `p(s) = V_0^s(h)` and `p - h`. For a continuous `m` monotone on `[0, t]`, extended to `ℝ`
by clamping to `[0, t]`, the limit is the integral of `g` (clamped the same way) against the
Stieltjes measure of `m` over `(0, t]`: the sum differs from it by at most
`ε (m(t) - m(0))` as soon as the mesh is below the modulus of uniform continuity of `g` at `ε`.

## Main results

* `AnalysisBase.Stochastic.exists_tendsto_riemannStieltjes_sum`: the Riemann–Stieltjes sums of a
  continuous `g` against a continuous function of bounded variation on `[0, t]` converge to one
  limit along every sequence of tagged partitions of `[0, t]` whose mesh tends to `0`.
-/

open Filter Topology MeasureTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The integral of a constant on `[a, b]` against a Stieltjes measure. -/
private lemma integral_const_stieltjes (F : StieltjesFunction ℝ) {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) : ∫ _ in a..b, c ∂F.measure = (F b - F a) * c := by
  rw [intervalIntegral.integral_const', Set.Ioc_eq_empty (not_lt.2 hab), measureReal_empty,
    sub_zero, measureReal_def, F.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (F.mono hab)),
    smul_eq_mul]

/-- One interval of a partition: replacing `G` by its value at a tag costs at most
`ε (F b - F a)`. -/
private lemma abs_mul_sub_integral_le (F : StieltjesFunction ℝ) {G : ℝ → ℝ} (hG : Continuous G)
    {a b c ε : ℝ} (hab : a ≤ b) (hc : ∀ x ∈ Set.Ioc a b, |G c - G x| ≤ ε) :
    |G c * (F b - F a) - ∫ x in a..b, G x ∂F.measure| ≤ ε * (F b - F a) := by
  have h1 : G c * (F b - F a) = ∫ _ in a..b, G c ∂F.measure := by
    rw [integral_const_stieltjes F hab, mul_comm]
  rw [h1, ← intervalIntegral.integral_sub intervalIntegrable_const (hG.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  calc ‖∫ x in a..b, (G c - G x) ∂F.measure‖ ≤ ∫ _ in a..b, ε ∂F.measure :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall fun x hx ↦ by rw [Real.norm_eq_abs]; exact hc x hx)
          intervalIntegrable_const
    _ = ε * (F b - F a) := by rw [integral_const_stieltjes F hab, mul_comm]

/-- A tagged partition finer than the modulus of uniform continuity of `G` at `ε` gives a
Riemann–Stieltjes sum within `ε (F(a_n) - F(a_0))` of the integral. -/
private lemma abs_sum_sub_integral_le (F : StieltjesFunction ℝ) {G : ℝ → ℝ} (hG : Continuous G)
    {n : ℕ} {a s : ℕ → ℝ} (ha : Monotone a) {A B ε δ : ℝ} (ha0 : a 0 = A) (han : a n = B)
    (huc : ∀ x ∈ Set.Icc A B, ∀ y ∈ Set.Icc A B, dist x y < δ → dist (G x) (G y) < ε)
    (hs : ∀ j < n, s j ∈ Set.Icc (a j) (a (j + 1))) (hmesh : ∀ j < n, a (j + 1) - a j < δ) :
    |∑ j ∈ Finset.range n, G (s j) * (F (a (j + 1)) - F (a j)) - ∫ x in A..B, G x ∂F.measure|
      ≤ ε * (F B - F A) := by
  subst ha0 han
  rw [← intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ hG.intervalIntegrable _ _,
    ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j ∈ Finset.range n,
          |G (s j) * (F (a (j + 1)) - F (a j)) - ∫ x in a j..a (j + 1), G x ∂F.measure| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, ε * (F (a (j + 1)) - F (a j)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' := Finset.mem_range.1 hj
        refine abs_mul_sub_integral_le F hG (ha (Nat.le_succ j)) fun x hx ↦ ?_
        have hsj := hs j hj'
        have h0j : a 0 ≤ a j := ha (Nat.zero_le j)
        have hj1n : a (j + 1) ≤ a n := ha (Nat.succ_le_of_lt hj')
        have hd := hmesh j hj'
        rw [← Real.dist_eq]
        refine (huc (s j) ⟨h0j.trans hsj.1, hsj.2.trans hj1n⟩ x
          ⟨h0j.trans hx.1.le, hx.2.trans hj1n⟩ ?_).le
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hsj.1, hsj.2, hx.1, hx.2]
    _ = ε * (F (a n) - F (a 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ F (a j))]

/-- The monotone case of `exists_tendsto_riemannStieltjes_sum`. -/
private lemma exists_tendsto_riemannStieltjes_sum_of_monotoneOn {g m : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Set.Icc 0 t)) (hmc : ContinuousOn m (Set.Icc 0 t))
    (hmm : MonotoneOn m (Set.Icc 0 t)) :
    ∃ L : ℝ, ∀ (K : ℕ → ℕ) (τ σ : ℕ → ℕ → ℝ≥0), (∀ N, Monotone (τ N)) → (∀ N, τ N 0 = 0) →
      (∀ N, τ N (K N) = t) → (∀ N, ∀ j < K N, σ N j ∈ Set.Icc (τ N j) (τ N (j + 1))) →
      Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop (𝓝 0) →
      Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N), g (σ N j) * (m (τ N (j + 1)) - m (τ N j)))
        atTop (𝓝 L) := by
  -- `c` clamps `ℝ` to `[0, t]`; it extends `m` and `g` to continuous functions on `ℝ`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ≥0, c = fun x ↦ min x.toNNReal t := ⟨_, rfl⟩
  have hcc : Continuous c := hc ▸ continuous_real_toNNReal.min continuous_const
  have hcm : ∀ x, c x ∈ Set.Icc 0 t := fun x ↦ ⟨zero_le, hc ▸ min_le_right _ _⟩
  have hcmono : Monotone c := fun x y hxy ↦ by
    rw [hc]; exact min_le_min_right t (Real.toNNReal_le_toNNReal hxy)
  have hcoe : ∀ s : ℝ≥0, s ≤ t → c s = s := fun s hs ↦ by
    rw [hc]; simp only [Real.toNNReal_coe, min_eq_left hs]
  have hc0 : c 0 = 0 := by simpa using hcoe 0 zero_le
  have h0 : (0 : ℝ≥0) ∈ Set.Icc 0 t := ⟨le_rfl, zero_le⟩
  have ht : t ∈ Set.Icc 0 t := ⟨zero_le, le_rfl⟩
  have hMc : Continuous fun x ↦ m (c x) := hmc.comp_continuous hcc hcm
  have hMm : Monotone fun x ↦ m (c x) := fun x y hxy ↦ hmm (hcm x) (hcm y) (hcmono hxy)
  have hGc : Continuous fun x ↦ g (c x) := hg.comp_continuous hcc hcm
  obtain ⟨F, hF⟩ : ∃ F : StieltjesFunction ℝ, ∀ x, F x = m (c x) :=
    ⟨⟨fun x ↦ m (c x), hMm, fun _ ↦ hMc.continuousWithinAt⟩, fun _ ↦ rfl⟩
  refine ⟨∫ x in (0 : ℝ)..t, g (c x) ∂F.measure, ?_⟩
  intro K τ σ hτ hτ0 hτK hσ hmesh
  have hV : 0 ≤ m t - m 0 := sub_nonneg.2 (hmm h0 ht zero_le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε₁ : 0 < ε / (m t - m 0 + 1) := div_pos hε (by linarith)
  have hlt : ε / (m t - m 0 + 1) * (m t - m 0) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) t)).uniformContinuousOn_of_continuous
      hGc.continuousOn) _ hε₁
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((tendsto_order.1 hmesh).2 δ.toNNReal (Real.toNNReal_pos.2 hδ))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hτt : ∀ j ≤ K N, τ N j ≤ t := fun j hj ↦ (hτ N hj).trans_eq (hτK N)
  have hmesh' : ∀ j < K N, (τ N (j + 1) : ℝ) - τ N j < δ := by
    intro j hj
    have h1 : τ N (j + 1) - τ N j < δ.toNNReal :=
      (Finset.le_sup (f := fun j ↦ τ N (j + 1) - τ N j) (Finset.mem_range.2 hj)).trans_lt
        (hN₀ N hN)
    rw [← NNReal.coe_sub (hτ N (Nat.le_succ j))]
    exact Real.lt_toNNReal_iff_coe_lt.1 h1
  have key := abs_sum_sub_integral_le F hGc (n := K N) (a := fun j ↦ (τ N j : ℝ))
    (s := fun j ↦ (σ N j : ℝ)) (fun i j hij ↦ NNReal.coe_le_coe.2 (hτ N hij))
    (A := 0) (B := t) (by simp [hτ0 N]) (by simp [hτK N]) hδuc
    (fun j hj ↦ ⟨NNReal.coe_le_coe.2 (hσ N j hj).1, NNReal.coe_le_coe.2 (hσ N j hj).2⟩)
    hmesh'
  have hsum : ∑ j ∈ Finset.range (K N), g (σ N j) * (m (τ N (j + 1)) - m (τ N j)) =
      ∑ j ∈ Finset.range (K N), g (c (σ N j)) * (F (τ N (j + 1)) - F (τ N j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [hF, hF, hcoe _ (hτt _ (Nat.succ_le_of_lt hj')), hcoe _ (hτt _ hj'.le),
      hcoe _ ((hσ N j hj').2.trans (hτt _ (Nat.succ_le_of_lt hj')))]
  rw [Real.dist_eq, hsum]
  calc _ ≤ ε / (m t - m 0 + 1) * (F t - F 0) := key
    _ = ε / (m t - m 0 + 1) * (m t - m 0) := by rw [hF, hF, hcoe t le_rfl, hc0]
    _ < ε := hlt

/-- **Riemann–Stieltjes sums converge** against a continuous function of bounded variation: if `g`
is continuous on `[0, t]` and `h` is continuous and of bounded variation on `[0, t]`, there is `L`
such that the sums `∑_j g(σ_j) (h(τ_{j+1}) - h(τ_j))` tend to `L` along every sequence of tagged
partitions `0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_K = t`, `σ_j ∈ [τ_j, τ_{j+1}]`, whose mesh tends to `0`. This is
the Riemann–Stieltjes integral `L = ∫_0^t g dh` of Øksendal's Theorem 4.1.5. -/
theorem exists_tendsto_riemannStieltjes_sum {g h : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Set.Icc 0 t)) (hhc : ContinuousOn h (Set.Icc 0 t))
    (hhv : BoundedVariationOn h (Set.Icc 0 t)) :
    ∃ L : ℝ, ∀ (K : ℕ → ℕ) (τ σ : ℕ → ℕ → ℝ≥0), (∀ N, Monotone (τ N)) → (∀ N, τ N 0 = 0) →
      (∀ N, τ N (K N) = t) → (∀ N, ∀ j < K N, σ N j ∈ Set.Icc (τ N j) (τ N (j + 1))) →
      Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop (𝓝 0) →
      Tendsto (fun N ↦ ∑ j ∈ Finset.range (K N), g (σ N j) * (h (τ N (j + 1)) - h (τ N j)))
        atTop (𝓝 L) := by
  have h0 : (0 : ℝ≥0) ∈ Set.Icc 0 t := ⟨le_rfl, zero_le⟩
  have hpm : MonotoneOn (variationOnFromTo h (Set.Icc 0 t) 0) (Set.Icc 0 t) :=
    variationOnFromTo.monotoneOn hhv.locallyBoundedVariationOn h0
  have hqm : MonotoneOn (variationOnFromTo h (Set.Icc 0 t) 0 - h) (Set.Icc 0 t) :=
    variationOnFromTo.sub_self_monotoneOn hhv.locallyBoundedVariationOn h0
  have hpc : ContinuousOn (variationOnFromTo h (Set.Icc 0 t) 0) (Set.Icc 0 t) :=
    fun x hx ↦ (hhv.continuousWithinAt_variationOnFromTo_iff h0 hx).2 (hhc x hx)
  obtain ⟨Lp, hLp⟩ := exists_tendsto_riemannStieltjes_sum_of_monotoneOn hg hpc hpm
  obtain ⟨Lq, hLq⟩ := exists_tendsto_riemannStieltjes_sum_of_monotoneOn hg (hpc.sub hhc) hqm
  refine ⟨Lp - Lq, fun K τ σ h1 h2 h3 h4 h5 ↦ ?_⟩
  refine ((hLp K τ σ h1 h2 h3 h4 h5).sub (hLq K τ σ h1 h2 h3 h4 h5)).congr fun N ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

end AnalysisBase.Stochastic
