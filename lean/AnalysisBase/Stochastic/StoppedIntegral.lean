/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # From fixed times to stopping times

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 7.2.4 (the strong Markov
property). Let `D` be a bounded process with almost surely continuous paths such that
`E[D_t 1_A] = 0` for every time `t` and every `A ∈ ℱ_t`. Then `E[D_τ 1_A] = 0` for every almost
surely finite stopping time `τ` and every `A ∈ ℱ_τ`. `D` need not be adapted. For the Markov
property, `D_t = F(X_{t+h_1}, …, X_{t+h_k}) - u(X_t)`, and then the Markov property at fixed times
is the hypothesis and the one at the stopping time is the conclusion.

The theorem asks less of `τ` and `A`: that `A ∩ {τ < t}` is in `ℱ_t` up to a null set, for every
`t`. The first exit time of a diffusion from a Borel set satisfies this for `A = Ω`, with no
assumption on the filtration.

**Proof.** Let `τ_n = (⌊2ⁿ τ⌋ + 1) / 2ⁿ`, the first dyadic time of level `n` after `τ`. The event
`A ∩ {τ_n = (k + 1) / 2ⁿ}` is the difference of `A ∩ {τ < (k + 1) / 2ⁿ}` and `A ∩ {τ < k / 2ⁿ}`,
so it is in `ℱ_{(k + 1) / 2ⁿ}` up to a null set. The hypothesis applies to it at the time
`(k + 1) / 2ⁿ`, and the sum over `k` is `E[D_{τ_n} 1_A] = 0`. As `n → ∞`, `τ_n → τ` and the paths
are continuous, so `D_{τ_n} → D_τ`, and the integrals converge by dominated convergence.

## Main results

* `AnalysisBase.Stochastic.setIntegral_stoppedValue_eq_zero_of_forall_ae_eq`: for a random time `τ`
  and an event `A` such that `A ∩ {τ < t}` is in `ℱ_t` up to a null set, for every `t`.
* `AnalysisBase.Stochastic.measurableSet_inter_lt`: for a stopping time `τ`, every `A ∈ ℱ_τ` is
  such an event. -/

open MeasureTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- A time `y`, finite or not, is before `(k + 1) / 2ⁿ` and not before `k / 2ⁿ` exactly when it is
finite and `⌊2ⁿ y⌋ = k`. -/
private lemma lt_and_not_lt_iff_floor_eq {n k : ℕ} {y : WithTop ℝ≥0} :
    (y < (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) ∧ ¬ y < ((k : ℝ≥0) / 2 ^ n : ℝ≥0)) ↔
      y ≠ ⊤ ∧ ⌊y.untopA * 2 ^ n⌋₊ = k := by
  induction y using WithTop.recTopCoe with
  | top => exact iff_of_false (fun h ↦ not_top_lt h.1) fun h ↦ h.1 rfl
  | coe x =>
    have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
    simp only [WithTop.coe_lt_coe, not_lt, ne_eq, WithTop.coe_ne_top, not_false_eq_true, true_and,
      WithTop.untopD_coe]
    rw [Nat.floor_eq_iff zero_le, div_le_iff₀ h2, lt_div_iff₀ h2, Nat.cast_add_one, and_comm]

/-- The first dyadic times after `x`, `(⌊2ⁿ x⌋ + 1) / 2ⁿ` at level `n`, converge to `x`. -/
private lemma tendsto_floor_add_one_div_two_pow (x : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((⌊x * 2 ^ n⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n) atTop (𝓝 x) := by
  have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n ↦ pow_pos two_pos n
  have hlim : Tendsto (fun n : ℕ ↦ x + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by norm_num : (1 / 2 : ℝ≥0) < 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ (le_div_iff₀ (h2 n)).2 ?_) fun n ↦ (div_le_iff₀ (h2 n)).2 ?_
  · rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  · rw [Nat.cast_add_one, add_mul, one_div, inv_pow, inv_mul_cancel₀ (h2 n).ne']
    gcongr
    exact Nat.floor_le zero_le

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {M : ℝ} {τ : Ω → WithTop ℝ≥0} {A : Set Ω}

/-- **From fixed times to random times**: let `D` be a process bounded by `M` with almost surely
continuous paths, and suppose that `∫_C D_t dP = 0` for every `t` and `C ∈ ℱ_t`. Let `τ` be a random
time that is finite almost surely on an event `A`, and suppose that, for every `t`, `A ∩ {τ < t}`
agrees with an event of `ℱ_t` up to a null set. Then `∫_A D_τ dP = 0`. -/
theorem setIntegral_stoppedValue_eq_zero_of_forall_ae_eq (hDm : ∀ t, Measurable (D t))
    (hDb : ∀ t ω, |D t ω| ≤ M) (hDc : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω)
    (h0 : ∀ t C, MeasurableSet[ℱ t] C → ∫ ω in C, D t ω ∂P = 0)
    (hAf : ∀ᵐ ω ∂P, ω ∈ A → τ ω ≠ ⊤)
    (hA : ∀ t : ℝ≥0, ∃ C, MeasurableSet[ℱ t] C ∧ C =ᵐ[P] (A ∩ {ω | τ ω < t} : Set Ω)) :
    ∫ ω in A, stoppedValue D τ ω ∂P = 0 := by
  -- `S n k` is the part of `A` where `τ` is finite and `⌊2ⁿ τ⌋ = k`
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → Set Ω, ∀ n k ω,
      ω ∈ S n k ↔ ω ∈ A ∧ τ ω ≠ ⊤ ∧ ⌊(τ ω).untopA * 2 ^ n⌋₊ = k :=
    ⟨fun n k ↦ {ω | ω ∈ A ∧ τ ω ≠ ⊤ ∧ ⌊(τ ω).untopA * 2 ^ n⌋₊ = k}, fun _ _ _ ↦ Iff.rfl⟩
  -- `g n` is the value of `D` at the first dyadic time of level `n` after `τ`
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Ω → ℝ, ∀ n ω,
      g n ω = D (((⌊(τ ω).untopA * 2 ^ n⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω := ⟨_, fun _ _ ↦ rfl⟩
  have hgb : ∀ n ω, ‖g n ω‖ ≤ M := fun n ω ↦ by
    rw [hg, Real.norm_eq_abs]
    exact hDb _ ω
  -- up to a null set, `S n k` is an event of `ℱ` at the time `(k + 1) / 2ⁿ`
  have hSC : ∀ n k, ∃ C, MeasurableSet[ℱ (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)] C ∧ S n k =ᵐ[P] C := by
    intro n k
    obtain ⟨C, hC, hCA⟩ := hA (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)
    obtain ⟨C', hC', hCA'⟩ := hA ((k : ℝ≥0) / 2 ^ n)
    have hle : (k : ℝ≥0) / 2 ^ n ≤ ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
      gcongr
      exact k.le_succ
    refine ⟨C \ C', hC.diff (ℱ.mono hle _ hC'), .trans (.of_eq ?_) (hCA.diff hCA').symm⟩
    ext ω
    rw [hS, ← lt_and_not_lt_iff_floor_eq]
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hSm : ∀ n k, NullMeasurableSet (S n k) P := fun n k ↦ by
    obtain ⟨C, hC, hCS⟩ := hSC n k
    exact (ℱ.le _ _ hC).nullMeasurableSet.congr hCS.symm
  -- on `S n k`, `g n` is `D` at the time `(k + 1) / 2ⁿ`, so its integral there is zero
  have hgS : ∀ n k, Set.EqOn (g n) (D (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)) (S n k) := fun n k ω hω ↦ by
    rw [hg, ((hS n k ω).1 hω).2.2]
  have hg0 : ∀ n k, ∫ ω in S n k, g n ω ∂P = 0 := fun n k ↦ by
    obtain ⟨C, hC, hCS⟩ := hSC n k
    rw [setIntegral_congr_fun₀ (hSm n k) (hgS n k), setIntegral_congr_set hCS]
    exact h0 _ C hC
  -- the sets `S n k` are disjoint in `k` and make up `A` up to a null set, so `∫_A g n dP = 0`
  have hSd : ∀ n i j, i ≠ j → Disjoint (S n i) (S n j) := fun n i j hij ↦
    Set.disjoint_left.2 fun ω hi hj ↦
      hij (((hS n i ω).1 hi).2.2.symm.trans ((hS n j ω).1 hj).2.2)
  have hSU : ∀ n, (⋃ k, S n k : Set Ω) =ᵐ[P] A := fun n ↦ by
    refine eventuallyEqSet_iff.2 (hAf.mono fun ω hω ↦ ?_)
    simp only [Set.mem_iUnion, hS]
    exact ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ ⟨_, h, hω h, rfl⟩⟩
  have hgm : ∀ n, AEStronglyMeasurable (g n) (P.restrict A) := fun n ↦ by
    rw [← Measure.restrict_congr_set (hSU n)]
    exact aestronglyMeasurable_iUnion_iff.2 fun k ↦ (hDm _).aestronglyMeasurable.congr
      ((ae_restrict_mem₀ (hSm n k)).mono fun ω hω ↦ (hgS n k hω).symm)
  have hgA : ∀ n, ∫ ω in A, g n ω ∂P = 0 := fun n ↦ by
    have hint : IntegrableOn (g n) A P := Integrable.of_bound (hgm n) M (ae_of_all _ (hgb n))
    rw [← setIntegral_congr_set (hSU n), integral_iUnion_ae (hSm n)
      (fun i j hij ↦ (hSd n i j hij).aedisjoint) (hint.congr_set_ae (hSU n))]
    simp only [hg0, tsum_zero]
  -- as `n → ∞`, the dyadic times converge to `τ` and the paths are continuous, so `g n → D_τ`
  have hlim : Tendsto (fun n ↦ ∫ ω in A, g n ω ∂P) atTop
      (𝓝 (∫ ω in A, stoppedValue D τ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) hgm (integrable_const M)
      (fun n ↦ ae_of_all _ (hgb n)) (ae_restrict_of_ae (hDc.mono fun ω hω ↦ ?_))
    simp only [hg, stoppedValue]
    exact (hω.tendsto _).comp (tendsto_floor_add_one_div_two_pow _)
  exact tendsto_nhds_unique (hlim.congr hgA) tendsto_const_nhds

/-- An event `A` of `ℱ_τ`, for a stopping time `τ`, satisfies the condition of
`setIntegral_stoppedValue_eq_zero_of_forall_ae_eq`: `A ∩ {τ < t}` is in `ℱ_t` for every `t`. -/
theorem measurableSet_inter_lt (hτ : IsStoppingTime ℱ τ)
    (hA : MeasurableSet[hτ.measurableSpace] A) (t : ℝ≥0) :
    MeasurableSet[ℱ t] (A ∩ {ω | τ ω < t}) := by
  have h : (A ∩ {ω | τ ω < t} : Set Ω) = A ∩ {ω | τ ω ≤ t} ∩ {ω | τ ω < t} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨⟨hω.1, hω.2.le⟩, hω.2⟩, fun hω ↦ ⟨hω.1.1, hω.2⟩⟩
  rw [h]
  exact (hA.2 t).inter (hτ.measurableSet_lt t)

end AnalysisBase.Stochastic
