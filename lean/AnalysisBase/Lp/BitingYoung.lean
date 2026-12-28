/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# The Biting Lemma and Existence of Young Measures

This module proves the biting lemma (Chacon's / Ball–Murat's biting lemma, Evans and Gariepy,
Theorem 1.44) and the fundamental existence theorem for Young measures associated with bounded
sequences in `L^∞` (Evans and Gariepy, Theorem 1.46).

## Main results

* `AnalysisBase.Lp.biting_lemma`: on a bounded open set `U ⊆ ℝⁿ`, every `L¹(U)`-bounded sequence
  has a subsequence `φ` and an integrable limit `f₀` on `U` such that for every `δ > 0` there is a
  measurable subset `E ⊆ U` of measure at most `δ` with `f (φ j)` converging weakly in
  `L¹(U \ E)` to `f₀`.
* `AnalysisBase.Lp.young_measure_existence`: on a bounded open set `U ⊆ ℝⁿ`, every
  `L^∞(U; ℝᵐ)`-bounded sequence has a subsequence `φ` and a Markov kernel `ν` from `ℝⁿ` to `ℝᵐ`
  such that for every continuous `F : ℝᵐ → ℝ`, `x ↦ F (f (φ j) x)` converges weakly in `L²(U)`
  to `x ↦ ∫ y, F y ∂(ν x)`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace AnalysisBase.Lp

private lemma eLpNorm_one_eq_ofReal_integral_abs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hf]
  simp only [Real.norm_eq_abs]

private lemma exists_l2_approx_of_high_tails {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} (hf_meas : ∀ n, Measurable (f n))
    (hf : ∀ n, Integrable (f n) μ)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n, ∫ x in {x | (M : ℝ) ≤ |f n x|}, |f n x| ∂μ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ) (u : ℕ → Lp ℝ 2 μ),
      Bornology.IsBounded (Set.range u) ∧
        ∀ n, ‖(hf n).toL1 (f n) - T (u n)‖ ≤ ε := by
  classical
  obtain ⟨M, hM⟩ := htail ε hε
  let t : ℕ → Set α := fun n => {x | (M : ℝ) ≤ |f n x|}
  have ht (n : ℕ) : MeasurableSet (t n) :=
    measurableSet_le measurable_const (hf_meas n).abs
  let v : ℕ → α → ℝ := fun n => (t n)ᶜ.indicator (f n)
  have hvmeas (n : ℕ) : AEStronglyMeasurable (v n) μ :=
    (hf n).aestronglyMeasurable.indicator (ht n).compl
  have hvbound (n : ℕ) (x : α) : ‖v n x‖ ≤ ‖(fun _ : α => (M : ℝ)) x‖ := by
    change ‖v n x‖ ≤ ‖(M : ℝ)‖
    rw [Real.norm_eq_abs (M : ℝ), abs_of_nonneg (Nat.cast_nonneg M)]
    by_cases hxt : x ∈ t n
    · simp [v, hxt]
    · have hxt' : x ∈ (t n)ᶜ := hxt
      dsimp [v]
      rw [Set.indicator_of_mem hxt']
      exact le_of_lt (lt_of_not_ge hxt)
  have hconst : MemLp (fun _ : α => (M : ℝ)) 2 μ := memLp_const (M : ℝ)
  have hv (n : ℕ) : MemLp (v n) 2 μ :=
    hconst.mono (hvmeas n) (Eventually.of_forall (hvbound n))
  let u : ℕ → Lp ℝ 2 μ := fun n => (hv n).toLp (v n)
  let a : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℝ)
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1 a
  have hT (n : ℕ) : (T (u n) : α → ℝ) =ᵐ[μ] v n := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) a (u n),
      indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
      (hv n).coeFn_toLp] with x h₁ h₂ h₃
    rw [show T (u n) x = a x * u n x from h₁, h₂, h₃]
    simp
  refine ⟨T, u, ?_, ?_⟩
  · apply (isBounded_iff_forall_norm_le).mpr
    refine ⟨‖hconst.toLp _‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hv n).coeFn_toLp, hconst.coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact hvbound n x
  · intro n
    have hdecomp : f n - v n = (t n).indicator (f n) := by
      ext x
      by_cases htx : x ∈ t n <;> simp [v, htx]
    have he : eLpNorm (f n - v n) 1 μ ≤ ENNReal.ofReal ε := by
      rw [hdecomp, eLpNorm_indicator_eq_eLpNorm_restrict (ht n).nullMeasurableSet,
        eLpNorm_one_eq_ofReal_integral_abs (hf n).integrableOn]
      exact ENNReal.ofReal_le_ofReal (hM n)
    have hcoe : ⇑((hf n).toL1 (f n) - T (u n)) =ᵐ[μ] f n - v n :=
      (Lp.coeFn_sub _ _).trans ((hf n).coeFn_toL1.sub (hT n))
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hε.le)

private theorem exists_weakL1_subseq_of_high_tails {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} (hf_meas : ∀ n, Measurable (f n))
    (hf : ∀ n, Integrable (f n) μ)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n, ∫ x in {x | (M : ℝ) ≤ |f n x|}, |f n x| ∂μ ≤ ε) :
    ∃ (y : Lp ℝ 1 μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ F : StrongDual ℝ (Lp ℝ 1 μ),
        Tendsto (fun n => F ((hf (φ n)).toL1 (f (φ n)))) atTop (𝓝 (F y)) := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  choose T u hu herr using fun k =>
    exists_l2_approx_of_high_tails hf_meas hf htail (hδpos k)
  exact FunctionalAnalysis.exists_weak_subsequence_of_approximations
    (fun n => (hf n).toL1 (f n)) (fun k n => T k (u k n)) δ
    (fun k => (hδpos k).le) tendsto_one_div_add_atTop_nhds_zero_nat herr (by
      intro k σ hσ
      have hb : Bornology.IsBounded (Set.range (u k ∘ σ)) :=
        (hu k).subset (Set.range_comp_subset_range _ _)
      obtain ⟨y, τ, hτ, hy⟩ :=
        AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive
          AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace hb
      exact ⟨T k y, τ, hτ, fun F => hy (F.comp (T k))⟩)

private lemma single_high_tail_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh_meas : Measurable h) (hh : Integrable h μ) :
    Tendsto (fun m : ℕ => ∫ x in {x | (m : ℝ) ≤ |h x|}, |h x| ∂μ) atTop (𝓝 0) := by
  have heq : ∀ m : ℕ,
      (∫ x in {x | (m : ℝ) ≤ |h x|}, |h x| ∂μ) =
        ∫ x, ({x | (m : ℝ) ≤ |h x|}.indicator (fun y => |h y|)) x ∂μ := fun m =>
    (integral_indicator (measurableSet_le measurable_const hh_meas.abs)).symm
  simp_rw [heq]
  have hzero : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence (fun x => |h x|) ?_ hh.abs ?_ ?_
  · exact fun m => hh.abs.aestronglyMeasurable.indicator
      (measurableSet_le measurable_const hh_meas.abs)
  · intro m
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ {x | (m : ℝ) ≤ |h x|} <;> simp [hx]
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨Nat.floor |h x| + 1, fun m hm => ?_⟩
    have hx : x ∉ {y | (m : ℝ) ≤ |h y|} :=
      not_le.mpr ((Nat.lt_floor_add_one |h x|).trans_le (by exact_mod_cast hm))
    simp [hx]

private lemma biting_extract_tail_limits {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf_meas : ∀ k, Measurable (f k)) (hf : ∀ k, Integrable (f k) μ)
    {C : ℝ} (_hC0 : 0 ≤ C) (hbdd : ∀ k, ∫ x, |f k x| ∂μ ≤ C) :
    ∃ (σ : ℕ → ℕ) (β : ℕ → ℝ) (β_inf : ℝ),
      StrictMono σ ∧
      (∀ m : ℕ, Tendsto (fun n => ∫ x in {x | (m : ℝ) ≤ |f (σ n) x|}, |f (σ n) x| ∂μ)
        atTop (𝓝 (β m))) ∧
      Tendsto β atTop (𝓝 β_inf) ∧ ∀ m : ℕ, β_inf ≤ β m := by
  let S : ℕ → ℕ → Set α := fun k m => {x | (m : ℝ) ≤ |f k x|}
  have hS_meas (k m : ℕ) : MeasurableSet (S k m) :=
    measurableSet_le measurable_const (hf_meas k).abs
  let a : ℕ → ℕ → ℝ := fun m k => ∫ x in S k m, |f k x| ∂μ
  have ha_nonneg (m k : ℕ) : 0 ≤ a m k :=
    setIntegral_nonneg (hS_meas k m) (fun x _ => abs_nonneg _)
  have ha_le_C (m k : ℕ) : a m k ≤ C :=
    (setIntegral_le_integral (hf k).abs (Eventually.of_forall fun x => abs_nonneg _)).trans (hbdd k)
  have ha_anti (k : ℕ) : Antitone (fun m => a m k) := fun m₁ m₂ hm =>
    setIntegral_mono_set (hf k).abs.integrableOn
      (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x hx => by
        change (m₁ : ℝ) ≤ |f k x|; exact (Nat.cast_le.mpr hm).trans hx)
  obtain ⟨σ, β, hσ, hβ_dual⟩ := FunctionalAnalysis.weak_subsequence_diagonal a (by
    intro m ρ _hρ
    obtain ⟨y, -, τ, hτ, hy⟩ :=
      isCompact_Icc.isSeqCompact (fun n => ⟨ha_nonneg m (ρ n), ha_le_C m (ρ n)⟩)
    exact ⟨y, τ, hτ, fun F => (F.continuous.tendsto y).comp hy⟩)
  have hβ (m : ℕ) : Tendsto (fun n => a m (σ n)) atTop (𝓝 (β m)) :=
    hβ_dual m (ContinuousLinearMap.id ℝ ℝ)
  have hβ_nonneg (m : ℕ) : 0 ≤ β m :=
    ge_of_tendsto (hβ m) (Eventually.of_forall fun n => ha_nonneg m (σ n))
  have hβ_anti : Antitone β := fun m₁ m₂ hm =>
    le_of_tendsto_of_tendsto (hβ m₂) (hβ m₁) (Eventually.of_forall fun n => ha_anti (σ n) hm)
  have hβ_bdd : BddBelow (Set.range β) := ⟨0, by rintro _ ⟨m, rfl⟩; exact hβ_nonneg m⟩
  refine ⟨σ, β, ⨅ m, β m, hσ, hβ, tendsto_atTop_ciInf hβ_anti hβ_bdd, fun m => ciInf_le hβ_bdd m⟩

private lemma biting_select_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf_meas : ∀ k, Measurable (f k)) (hf : ∀ k, Integrable (f k) μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hbdd : ∀ k, ∫ x, |f k x| ∂μ ≤ C) :
    let l : ℕ → ℕ := fun j => 2 ^ (j + 1) * (Nat.ceil C + 1)
    ∃ (ψ : ℕ → ℕ) (β : ℕ → ℝ) (β_inf : ℝ),
      StrictMono ψ ∧ Tendsto β atTop (𝓝 β_inf) ∧ (∀ m : ℕ, β_inf ≤ β m) ∧
      (∀ m : ℕ, Tendsto (fun j => ∫ x in {x | (m : ℝ) ≤ |f (ψ j) x|}, |f (ψ j) x| ∂μ)
        atTop (𝓝 (β m))) ∧
      ∀ j : ℕ, β_inf - 1 / (j + 1 : ℝ) <
        ∫ x in {x | (l j : ℝ) ≤ |f (ψ j) x|}, |f (ψ j) x| ∂μ := by
  intro l
  obtain ⟨σ, β, β_inf, hσ, hβ, hβ_tendsto, hβ_ge⟩ :=
    biting_extract_tail_limits hf_meas hf hC0 hbdd
  let a : ℕ → ℕ → ℝ := fun m k => ∫ x in {x | (m : ℝ) ≤ |f k x|}, |f k x| ∂μ
  have hex (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, β_inf - 1 / (j + 1 : ℝ) < a (l j) (σ n) := by
    have hlt : β_inf - 1 / (j + 1 : ℝ) < β (l j) := by
      linarith [hβ_ge (l j), show (0 : ℝ) < 1 / (j + 1 : ℝ) by positivity]
    exact eventually_atTop.mp ((hβ (l j)).eventually (lt_mem_nhds hlt))
  choose N hN using hex
  let τ : ℕ → ℕ := fun j => Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1))) j
  have hτ_mono : StrictMono τ :=
    strictMono_nat_of_lt_succ fun j => (Nat.lt_succ_self (τ j)).trans_le (le_max_left _ _)
  have hτ_ge (j : ℕ) : N j ≤ τ j := by cases j <;> simp [τ]
  refine ⟨σ ∘ τ, β, β_inf, hσ.comp hτ_mono, hβ_tendsto, hβ_ge,
    fun m => (hβ m).comp hτ_mono.tendsto_atTop, fun j => hN j (τ j) (hτ_ge j)⟩

private lemma biting_set_measure_le {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf : ∀ k, Integrable (f k) (volume.restrict U))
    {C : ℝ} (hC0 : 0 ≤ C) (hbdd : ∀ k, ∫ x, |f k x| ∂volume.restrict U ≤ C) (ψ : ℕ → ℕ) :
    let l : ℕ → ℕ := fun j => 2 ^ (j + 1) * (Nat.ceil C + 1)
    let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j => U ∩ {x | (l j : ℝ) ≤ |f (ψ j) x|}
    let D : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun N => ⋃ k : ℕ, B (N + k)
    (∀ N, MeasurableSet (D N)) ∧ (∀ N, D N ⊆ U) ∧ Antitone D ∧
      ∀ N, volume (D N) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ N) := by
  intro l B D
  let μ := volume.restrict U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU_bdd.measure_lt_top.ne
  have hB_meas (j : ℕ) : MeasurableSet (B j) :=
    hU_open.measurableSet.inter (measurableSet_le measurable_const (hf_meas (ψ j)).abs)
  have hD_meas (N : ℕ) : MeasurableSet (D N) := MeasurableSet.iUnion fun k => hB_meas (N + k)
  have hD_sub (N : ℕ) : D N ⊆ U := iUnion_subset fun k => Set.inter_subset_left
  have hD_anti : Antitone D := by
    intro N₁ N₂ hN x hx
    rcases mem_iUnion.mp hx with ⟨k, hk⟩
    refine mem_iUnion.mpr ⟨(N₂ - N₁) + k, ?_⟩
    have heq : N₁ + (N₂ - N₁ + k) = N₂ + k := by omega
    rwa [heq]
  have hB_vol (j : ℕ) : volume (B j) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (j + 1)) := by
    let Sj : Set (EuclideanSpace ℝ (Fin n)) := {x | (l j : ℝ) ≤ |f (ψ j) x|}
    have hSj_meas : MeasurableSet Sj := measurableSet_le measurable_const (hf_meas (ψ j)).abs
    have hvol_eq : volume (B j) = μ Sj := by
      rw [Measure.restrict_apply hSj_meas, Set.inter_comm]
    have hmarkov : (l j : ℝ) * μ.real Sj ≤ C := by
      have h1 : ∫ _ in Sj, (l j : ℝ) ∂μ ≤ ∫ x in Sj, |f (ψ j) x| ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ Sj))
          (hf (ψ j)).abs.integrableOn hSj_meas (fun x hx => hx)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans ((setIntegral_le_integral (hf (ψ j)).abs
        (Eventually.of_forall fun x => abs_nonneg _)).trans (hbdd (ψ j)))
    have hlj_ge : (2 : ℝ) ^ (j + 1) * (C + 1) ≤ (l j : ℝ) := by
      dsimp [l]
      push_cast
      gcongr
      exact Nat.le_ceil C
    have hlj_pos : (0 : ℝ) < (l j : ℝ) := by
      refine lt_of_lt_of_le ?_ hlj_ge
      positivity
    have hreal_le : μ.real Sj ≤ (2⁻¹ : ℝ) ^ (j + 1) := by
      have hmarkov' : μ.real Sj ≤ C / (l j : ℝ) := (le_div_iff₀' hlj_pos).mpr hmarkov
      refine hmarkov'.trans ?_
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) * (C + 1) := by positivity
      calc
        C / (l j : ℝ) ≤ (C + 1) / ((2 : ℝ) ^ (j + 1) * (C + 1)) := by
          refine div_le_div₀ (by positivity) (by linarith) hpos hlj_ge
        _ = ((2 : ℝ) ^ (j + 1))⁻¹ := by
          have hC1 : C + 1 ≠ 0 := by positivity
          rw [div_mul_eq_div_div_swap, div_self hC1, one_div]
        _ = (2⁻¹ : ℝ) ^ (j + 1) := (inv_pow 2 (j + 1)).symm
    rw [hvol_eq, ← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine ⟨hD_meas, hD_sub, hD_anti, fun N => ?_⟩
  calc
    volume (D N) ≤ ∑' k : ℕ, volume (B (N + k)) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (N + k + 1)) :=
        ENNReal.tsum_le_tsum fun k => hB_vol (N + k)
    _ = ENNReal.ofReal (∑' k : ℕ, (2⁻¹ : ℝ) ^ (N + 1) * (2⁻¹ : ℝ) ^ k) := by
        have h_eq : ∀ k : ℕ, (2⁻¹ : ℝ) ^ (N + k + 1) = (2⁻¹ : ℝ) ^ (N + 1) * (2⁻¹ : ℝ) ^ k :=
          fun k => by rw [← pow_add]; ring_nf
        simp_rw [h_eq]
        refine (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ?_).symm
        exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    _ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ N) := by
        congr 1
        rw [tsum_mul_left, tsum_geometric_inv_two, pow_succ, mul_assoc]
        norm_num

private lemma biting_high_tails_on_complement {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf : ∀ k, Integrable (f k) (volume.restrict U))
    {C : ℝ} {ψ : ℕ → ℕ} {β : ℕ → ℝ} {β_inf : ℝ}
    (hβ_tendsto : Tendsto β atTop (𝓝 β_inf))
    (ha_tendsto : ∀ m : ℕ,
      Tendsto (fun j => ∫ x in {x | (m : ℝ) ≤ |f (ψ j) x|}, |f (ψ j) x| ∂volume.restrict U)
        atTop (𝓝 (β m)))
    (hl_bound : ∀ j : ℕ,
      β_inf - 1 / (j + 1 : ℝ) <
        ∫ x in {x | ((2 ^ (j + 1) * (Nat.ceil C + 1) : ℕ) : ℝ) ≤ |f (ψ j) x|},
          |f (ψ j) x| ∂volume.restrict U)
    (N : ℕ) (hDN_meas : MeasurableSet
      (⋃ k : ℕ, U ∩ {x | ((2 ^ (N + k + 1) * (Nat.ceil C + 1) : ℕ) : ℝ) ≤ |f (ψ (N + k)) x|}))
    {ε : ℝ} (hε : 0 < ε) :
    let l : ℕ → ℕ := fun j => 2 ^ (j + 1) * (Nat.ceil C + 1)
    let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun j => U ∩ {x | (l j : ℝ) ≤ |f (ψ j) x|}
    let D_N : Set (EuclideanSpace ℝ (Fin n)) := ⋃ k : ℕ, B (N + k)
    let u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j => D_Nᶜ.indicator (f (ψ j))
    ∃ M : ℕ, ∀ j : ℕ,
      ∫ x in {x | (M : ℝ) ≤ |u j x|}, |u j x| ∂volume.restrict U ≤ ε := by
  intro l B D_N u
  let μ := volume.restrict U
  let S : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k m => {x | (m : ℝ) ≤ |f k x|}
  have hS_meas (k m : ℕ) : MeasurableSet (S k m) :=
    measurableSet_le measurable_const (hf_meas k).abs
  have hu_meas (j : ℕ) : Measurable (u j) := (hf_meas (ψ j)).indicator hDN_meas.compl
  have hu_int (j : ℕ) : Integrable (u j) μ := (hf (ψ j)).indicator hDN_meas.compl
  obtain ⟨m₀, hm₀_ge, hm₀_lt⟩ : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ β m₀ < β_inf + ε / 3 := by
    have hev := (eventually_ge_atTop 1).and
      (hβ_tendsto.eventually (gt_mem_nhds (by linarith : β_inf < β_inf + ε / 3)))
    rcases hev.exists with ⟨m₀, hm₀1, hm₀2⟩
    exact ⟨m₀, hm₀1, hm₀2⟩
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, ∀ j ≥ J₀,
      (∫ x in S (ψ j) m₀, |f (ψ j) x| ∂μ) < β m₀ + ε / 3 ∧
      1 / (j + 1 : ℝ) < ε / 3 := by
    have hev1 := (ha_tendsto m₀).eventually (gt_mem_nhds (by linarith : β m₀ < β m₀ + ε / 3))
    have hev2 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
    exact eventually_atTop.mp (hev1.and hev2)
  let J := max N J₀
  have h_large (j : ℕ) (hj : J ≤ j) (M : ℕ) (hM : m₀ ≤ M) :
      ∫ x in {x | (M : ℝ) ≤ |u j x|}, |u j x| ∂μ ≤ ε := by
    have hjN : N ≤ j := (le_max_left N J₀).trans hj
    have hjJ₀ : J₀ ≤ j := (le_max_right N J₀).trans hj
    have h_sub_m₀ : {x | (M : ℝ) ≤ |u j x|} ⊆ {x | (m₀ : ℝ) ≤ |u j x|} := by
      intro x hx
      change (m₀ : ℝ) ≤ |u j x|
      exact (Nat.cast_le.mpr hM).trans hx
    have h_ae_sub : {x | (m₀ : ℝ) ≤ |u j x|} ≤ᵐ[μ] S (ψ j) m₀ \ S (ψ j) (l j) := by
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with x hxU hx
      have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_ge
      have hx_not_DN : x ∈ D_Nᶜ := by
        by_contra hxDN
        have : u j x = 0 := Set.indicator_of_notMem hxDN _
        have : (m₀ : ℝ) ≤ 0 := by simpa [this] using hx
        linarith
      have h_eq_fx : u j x = f (ψ j) x := Set.indicator_of_mem hx_not_DN _
      refine ⟨by simpa [S, h_eq_fx] using hx, ?_⟩
      intro hx_lj
      have hx_Bj : x ∈ B (N + (j - N)) := by
        have heq : N + (j - N) = j := by omega
        rw [heq]
        exact ⟨hxU, hx_lj⟩
      exact hx_not_DN (mem_iUnion.mpr ⟨j - N, hx_Bj⟩)
    have h_int_le1 :
        (∫ x in {x | (M : ℝ) ≤ |u j x|}, |u j x| ∂μ) ≤
          ∫ x in {x | (m₀ : ℝ) ≤ |u j x|}, |f (ψ j) x| ∂μ := by
      calc
        (∫ x in {x | (M : ℝ) ≤ |u j x|}, |u j x| ∂μ) ≤
            ∫ x in {x | (m₀ : ℝ) ≤ |u j x|}, |u j x| ∂μ :=
          setIntegral_mono_set (hu_int j).abs.integrableOn
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall h_sub_m₀)
        _ ≤ ∫ x in {x | (m₀ : ℝ) ≤ |u j x|}, |f (ψ j) x| ∂μ := by
          refine setIntegral_mono_ae_restrict (hu_int j).abs.integrableOn
            (hf (ψ j)).abs.integrableOn ?_
          refine Eventually.of_forall fun x => ?_
          dsimp [u]
          by_cases hx : x ∈ D_Nᶜ <;> simp [hx]
    have h_int_le2 :
        (∫ x in {x | (m₀ : ℝ) ≤ |u j x|}, |f (ψ j) x| ∂μ) ≤
          ∫ x in S (ψ j) m₀ \ S (ψ j) (l j), |f (ψ j) x| ∂μ :=
      setIntegral_mono_set (hf (ψ j)).abs.integrableOn
        (Eventually.of_forall fun _ => abs_nonneg _) h_ae_sub
    by_cases hml : m₀ ≤ l j
    · have hS_sub : S (ψ j) (l j) ⊆ S (ψ j) m₀ := by
        intro x hx; change (m₀ : ℝ) ≤ |f (ψ j) x|; exact (Nat.cast_le.mpr hml).trans hx
      have hdiff_eq :
          (∫ x in S (ψ j) m₀ \ S (ψ j) (l j), |f (ψ j) x| ∂μ) =
            (∫ x in S (ψ j) m₀, |f (ψ j) x| ∂μ) -
              (∫ x in S (ψ j) (l j), |f (ψ j) x| ∂μ) :=
        setIntegral_sdiff (hS_meas (ψ j) (l j)) (hf (ψ j)).abs.integrableOn hS_sub
      linarith [(hJ₀ j hjJ₀).1, (hJ₀ j hjJ₀).2, hl_bound j]
    · have hS_empty : S (ψ j) m₀ \ S (ψ j) (l j) = ∅ := by
        rw [Set.sdiff_eq_empty]
        intro x hx; change (l j : ℝ) ≤ |f (ψ j) x|
        exact (by exact_mod_cast le_of_not_ge hml : (l j : ℝ) ≤ (m₀ : ℝ)).trans hx
      have hzero : ∫ x in S (ψ j) m₀ \ S (ψ j) (l j), |f (ψ j) x| ∂μ = 0 := by
        rw [hS_empty, setIntegral_empty]
      linarith
  have h_small (j : ℕ) : ∃ M_j : ℕ, ∀ M ≥ M_j,
      ∫ x in {x | (M : ℝ) ≤ |u j x|}, |u j x| ∂μ ≤ ε := by
    rcases eventually_atTop.mp
      ((single_high_tail_tendsto_zero (hu_meas j) (hu_int j)).eventually (gt_mem_nhds hε))
      with ⟨M_j, hM_j⟩
    exact ⟨M_j, fun M hM => (hM_j M hM).le⟩
  choose M_fn hM_fn using h_small
  let M : ℕ := max m₀ ((Finset.range J).sup M_fn)
  refine ⟨M, fun j => ?_⟩
  by_cases hj : J ≤ j
  · exact h_large j hj M (le_max_left _ _)
  · exact hM_fn j M
      ((Finset.le_sup (Finset.mem_range.mpr (lt_of_not_ge hj))).trans (le_max_right _ _))

private lemma memLp_top_indicator_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) :
    MemLp (s.indicator (fun _ => (1 : ℝ))) ∞ μ :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator hs) 1
    (Eventually.of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx])

private noncomputable def projL1 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 1 1
    ((memLp_top_indicator_one μ s hs).toLp (s.indicator (fun _ => (1 : ℝ))))

private lemma projL1_coeFn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (v : Lp ℝ 1 μ) :
    (projL1 μ s hs v : α → ℝ) =ᵐ[μ] s.indicator v := by
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1)
    ((memLp_top_indicator_one μ s hs).toLp (s.indicator (fun _ => (1 : ℝ)))) v,
    (memLp_top_indicator_one μ s hs).coeFn_toLp] with x h1 h2
  rw [show projL1 μ s hs v x =
    (memLp_top_indicator_one μ s hs).toLp (s.indicator (fun _ => (1 : ℝ))) x * v x from h1, h2]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma projL1_toL1_indicator_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : Integrable h μ) {s₁ s₂ : Set α} (hs₁ : MeasurableSet s₁)
    (hs₂ : MeasurableSet s₂) (hsub : s₁ ⊆ s₂) :
    projL1 μ s₁ hs₁ ((hh.indicator hs₂).toL1 (s₂.indicator h)) =
      (hh.indicator hs₁).toL1 (s₁.indicator h) := by
  rw [Lp.ext_iff]
  refine (projL1_coeFn μ s₁ hs₁ _).trans ?_
  filter_upwards [(hh.indicator hs₂).coeFn_toL1, (hh.indicator hs₁).coeFn_toL1] with x hx₂ hx₁
  rw [hx₁]
  by_cases hx : x ∈ s₁
  · rw [Set.indicator_of_mem hx, hx₂, Set.indicator_of_mem (hsub hx), Set.indicator_of_mem hx]
  · simp [hx]

private lemma norm_eq_norm_projL1_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) (v : Lp ℝ 1 μ) :
    ‖v‖ = ‖projL1 μ s hs v‖ + ‖v - projL1 μ s hs v‖ := by
  rw [L1.norm_eq_integral_norm v, L1.norm_eq_integral_norm (projL1 μ s hs v),
    L1.norm_eq_integral_norm (v - projL1 μ s hs v)]
  have h1 : (∫ x, ‖projL1 μ s hs v x‖ ∂μ) = ∫ x in s, ‖v x‖ ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [projL1_coeFn μ s hs v] with x hx
    rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
  have h2 : (∫ x, ‖(v - projL1 μ s hs v) x‖ ∂μ) = ∫ x in sᶜ, ‖v x‖ ∂μ := by
    rw [← integral_indicator hs.compl]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v (projL1 μ s hs v), projL1_coeFn μ s hs v] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]; by_cases hxs : x ∈ s <;> simp [hxs]
  rw [h1, h2, integral_add_compl hs (L1.integrable_coeFn v).norm]

/-- **The biting lemma** (Evans and Gariepy, Theorem 1.44). On a bounded open set `U ⊆ ℝⁿ`,
every `L¹(U)`-bounded sequence has a subsequence `φ` and an integrable function `f₀` on `U` such
that for every `δ > 0` there is a measurable set `E ⊆ U` with `volume E ≤ ENNReal.ofReal δ` and
`f (φ j)` converging weakly in `L¹(U \ E)` to `f₀`. -/
theorem biting_lemma {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ k, IntegrableOn (f k) U volume)
    (hbdd : ∃ M : ℝ, ∀ k, ∫ x in U, |f k x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono φ ∧ IntegrableOn f₀ U volume ∧
        ∀ δ : ℝ, 0 < δ →
          ∃ E : Set (EuclideanSpace ℝ (Fin n)),
            MeasurableSet E ∧ E ⊆ U ∧ volume E ≤ ENNReal.ofReal δ ∧
              ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemLp g ∞ (volume.restrict (U \ E)) →
                Tendsto (fun j => ∫ x in U \ E, f (φ j) x * g x) atTop
                  (𝓝 (∫ x in U \ E, f₀ x * g x)) := by
  let μ := volume.restrict U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU_bdd.measure_lt_top.ne
  obtain ⟨M₀, hM₀⟩ := hbdd
  let C : ℝ := max M₀ 0
  have hC0 : 0 ≤ C := le_max_right M₀ 0
  let f' : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k => (hf k).aestronglyMeasurable.mk (f k)
  have hf'_meas (k : ℕ) : Measurable (f' k) :=
    ((hf k).aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hf'_ae (k : ℕ) : f k =ᵐ[μ] f' k := (hf k).aestronglyMeasurable.ae_eq_mk
  have hf'_int (k : ℕ) : Integrable (f' k) μ := (hf k).congr (hf'_ae k)
  have hf'_bdd (k : ℕ) : ∫ x, |f' k x| ∂μ ≤ C := by
    have heq : ∫ x, |f' k x| ∂μ = ∫ x in U, |f k x| :=
      integral_congr_ae (((hf'_ae k).symm).fun_comp abs)
    rw [heq]; exact (hM₀ k).trans (le_max_left M₀ 0)
  obtain ⟨ψ, β, β_inf, hψ, hβ_tendsto, _hβ_ge, ha_tendsto, hl_bound⟩ :=
    biting_select_subseq hf'_meas hf'_int hC0 hf'_bdd
  let l : ℕ → ℕ := fun j => 2 ^ (j + 1) * (Nat.ceil C + 1)
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j => U ∩ {x | (l j : ℝ) ≤ |f' (ψ j) x|}
  let D : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun N => ⋃ k : ℕ, B (N + k)
  obtain ⟨hD_meas, hD_sub, hD_anti, hD_vol⟩ :=
    biting_set_measure_le hU_open hU_bdd hf'_meas hf'_int hC0 hf'_bdd ψ
  let u : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N j => (D N)ᶜ.indicator (f' (ψ j))
  have hu_meas (N j : ℕ) : Measurable (u N j) := (hf'_meas (ψ j)).indicator (hD_meas N).compl
  have hu_int (N j : ℕ) : Integrable (u N j) μ := (hf'_int (ψ j)).indicator (hD_meas N).compl
  let v : ℕ → ℕ → Lp ℝ 1 μ := fun N j => (hu_int N j).toL1 (u N j)
  obtain ⟨ρ, y, hρ, hy⟩ := FunctionalAnalysis.weak_subsequence_diagonal v (by
    intro N σ _hσ
    refine exists_weakL1_subseq_of_high_tails (fun n => hu_meas N (σ n))
      (fun n => hu_int N (σ n)) fun ε hε => ?_
    obtain ⟨M, hM⟩ := biting_high_tails_on_complement hU_open hf'_meas hf'_int
      hβ_tendsto ha_tendsto hl_bound N (hD_meas N) hε
    exact ⟨M, fun n => hM (σ n)⟩)
  have hy_norm (N : ℕ) : ‖y N‖ ≤ C := by
    refine NormedSpace.norm_le_dual_bound (𝕜 := ℝ) _ hC0 fun F =>
      le_of_tendsto (hy N F).norm ?_
    filter_upwards [] with j
    calc
      ‖F (v N (ρ j))‖ ≤ ‖F‖ * ‖v N (ρ j)‖ := F.le_opNorm _
      _ ≤ ‖F‖ * C := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg F)
        rw [L1.norm_eq_integral_norm]
        have h1 : (∫ x, ‖v N (ρ j) x‖ ∂μ) = ∫ x, |u N (ρ j) x| ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(hu_int N (ρ j)).coeFn_toL1] with x hx
          rw [show v N (ρ j) x = u N (ρ j) x from hx, Real.norm_eq_abs]
        rw [h1]
        refine (integral_mono (hu_int N (ρ j)).abs (hf'_int (ψ (ρ j))).abs fun x => ?_).trans
          (hf'_bdd (ψ (ρ j)))
        dsimp [u]
        by_cases hx : x ∈ (D N)ᶜ <;> simp [hx]
      _ = C * ‖F‖ := mul_comm _ _
  have hy_proj {N K : ℕ} (hNK : N ≤ K) :
      projL1 μ (D N)ᶜ (hD_meas N).compl (y K) = y N := by
    refine sub_eq_zero.mp (norm_le_zero_iff.mp
      (NormedSpace.norm_le_dual_bound (𝕜 := ℝ) _ le_rfl fun F => ?_))
    have hsub : (D N)ᶜ ⊆ (D K)ᶜ := compl_subset_compl.mpr (hD_anti hNK)
    have hv_eq (j : ℕ) : projL1 μ (D N)ᶜ (hD_meas N).compl (v K (ρ j)) = v N (ρ j) :=
      projL1_toL1_indicator_of_subset (hf'_int (ψ (ρ j))) (hD_meas N).compl (hD_meas K).compl hsub
    have ht1 : Tendsto (fun j => F (projL1 μ (D N)ᶜ (hD_meas N).compl (v K (ρ j)))) atTop
        (𝓝 (F (projL1 μ (D N)ᶜ (hD_meas N).compl (y K)))) :=
      hy K (F.comp (projL1 μ (D N)ᶜ (hD_meas N).compl))
    simp_rw [hv_eq] at ht1
    simp [map_sub, tendsto_nhds_unique ht1 (hy N F)]
  have hy_norm_add {N K : ℕ} (hNK : N ≤ K) : ‖y K‖ = ‖y N‖ + ‖y K - y N‖ := by
    have h := norm_eq_norm_projL1_add μ (D N)ᶜ (hD_meas N).compl (y K)
    rwa [hy_proj hNK] at h
  have hy_mono : Monotone (fun N => ‖y N‖) := fun N K hNK => by
    linarith [hy_norm_add hNK, norm_nonneg (y K - y N)]
  have hy_bdd : BddAbove (Set.range (fun N => ‖y N‖)) := ⟨C, by rintro _ ⟨N, rfl⟩; exact hy_norm N⟩
  have hy_cauchy_norm : CauchySeq (fun N => ‖y N‖) :=
    (tendsto_atTop_ciSup hy_mono hy_bdd).cauchySeq
  have hy_cauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff] at hy_cauchy_norm ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hy_cauchy_norm ε hε
    refine ⟨N₀, fun m hm k hk => ?_⟩
    have hdist_eq : dist (y m) (y k) = dist ‖y m‖ ‖y k‖ := by
      rcases le_total m k with hmk | hkm
      · rw [dist_eq_norm, Real.dist_eq, abs_of_nonpos (by linarith [hy_mono hmk]), norm_sub_rev]
        linarith [hy_norm_add hmk]
      · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith [hy_mono hkm])]
        linarith [hy_norm_add hkm]
    exact hdist_eq ▸ hN₀ m hm k hk
  obtain ⟨y_inf, hy_inf⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hy_inf_proj (N : ℕ) : projL1 μ (D N)ᶜ (hD_meas N).compl y_inf = y N := by
    have ht1 : Tendsto (fun k => projL1 μ (D N)ᶜ (hD_meas N).compl (y (k + N))) atTop
        (𝓝 (projL1 μ (D N)ᶜ (hD_meas N).compl y_inf)) :=
      ((projL1 μ (D N)ᶜ (hD_meas N).compl).continuous.tendsto y_inf).comp
        (hy_inf.comp (tendsto_add_atTop_nat N))
    have ht2 :
        Tendsto (fun k => projL1 μ (D N)ᶜ (hD_meas N).compl (y (k + N))) atTop (𝓝 (y N)) := by
      simp_rw [hy_proj (Nat.le_add_left N _)]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  let φ : ℕ → ℕ := ψ ∘ ρ
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := y_inf
  refine ⟨φ, f₀, hψ.comp hρ, L1.integrable_coeFn y_inf, fun δ hδ => ?_⟩
  have hpow_tendsto : Tendsto (fun N : ℕ => (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := (hpow_tendsto.eventually (gt_mem_nhds hδ)).exists
  let E := D N
  refine ⟨E, hD_meas N, hD_sub N, (hD_vol N).trans (ENNReal.ofReal_le_ofReal hN.le), fun g hg => ?_⟩
  have h_restrict_eq : volume.restrict (U \ E) = μ.restrict Eᶜ := by
    rw [Measure.restrict_restrict (hD_meas N).compl, Set.inter_comm, Set.sdiff_eq]
  have hg' : MemLp (Eᶜ.indicator g) ∞ μ := by
    rwa [memLp_indicator_iff_restrict (hD_meas N).compl.nullMeasurableSet, ← h_restrict_eq]
  let H : StrongDual ℝ (Lp ℝ 1 μ) :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ∞).flip (hg'.toLp (Eᶜ.indicator g))
  have hH_apply (w : Lp ℝ 1 μ) : H w = ∫ x, w x * Eᶜ.indicator g x ∂μ := by
    rw [show H w = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 ∞ w (hg'.toLp (Eᶜ.indicator g))
      from rfl, (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
    exact integral_congr_ae (hg'.coeFn_toLp.mono fun x hx => by simp [hx])
  have hH_v (j : ℕ) : H (v N (ρ j)) = ∫ x in U \ E, f (φ j) x * g x := by
    rw [hH_apply, h_restrict_eq, ← integral_indicator (hD_meas N).compl]
    refine integral_congr_ae ?_
    filter_upwards [(hu_int N (ρ j)).coeFn_toL1, hf'_ae (φ j)] with x hx1 hx2
    rw [show v N (ρ j) x = u N (ρ j) x from hx1]
    change Eᶜ.indicator (f' (φ j)) x * Eᶜ.indicator g x =
      Eᶜ.indicator (fun y => f (φ j) y * g y) x
    by_cases hxE : x ∈ Eᶜ
    · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, hx2]
    · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxE,
        Set.indicator_of_notMem hxE, mul_zero]
  have hH_y : H (y N) = ∫ x in U \ E, f₀ x * g x := by
    rw [← hy_inf_proj N, hH_apply, h_restrict_eq, ← integral_indicator (hD_meas N).compl]
    refine integral_congr_ae ?_
    filter_upwards [projL1_coeFn μ Eᶜ (hD_meas N).compl y_inf] with x hx
    rw [hx]
    change Eᶜ.indicator f₀ x * Eᶜ.indicator g x = Eᶜ.indicator (fun y => f₀ y * g y) x
    by_cases hxE : x ∈ Eᶜ
    · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, Set.indicator_of_mem hxE]
    · rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxE,
        Set.indicator_of_notMem hxE, mul_zero]
  simpa only [hH_v, hH_y] using hy N H

private lemma exists_boundedContinuousFunction_eq_on_closedBall {m : ℕ}
    (R : ℝ) {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF : Continuous F) :
    ∃ (Fb : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (B : ℝ),
      0 ≤ B ∧ (∀ y, ‖Fb y‖ ≤ B) ∧
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R, Fb y = F y := by
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).bddAbove_image hF.norm.continuousOn
  let B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right B₀ 0
  let Fb_fun : EuclideanSpace ℝ (Fin m) → ℝ := fun y => max (-B) (min B (F y))
  have hFb_cont : Continuous Fb_fun := continuous_const.max (continuous_const.min hF)
  have hFb_bound (y : EuclideanSpace ℝ (Fin m)) : ‖Fb_fun y‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left (-B) _, max_le (by linarith) (min_le_left B (F y))⟩
  let Fb : EuclideanSpace ℝ (Fin m) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup Fb_fun hFb_cont B hFb_bound
  refine ⟨Fb, B, hB0, hFb_bound, fun y hy => ?_⟩
  have hy_norm : ‖F y‖ ≤ B := (hB₀ ⟨y, hy, rfl⟩).trans (le_max_left B₀ 0)
  rw [Real.norm_eq_abs] at hy_norm
  rcases abs_le.mp hy_norm with ⟨hy1, hy2⟩
  change max (-B) (min B (F y)) = F y
  rw [min_eq_right hy2, max_eq_right hy1]

private lemma integrable_and_memLp_of_kernel_closedBall {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] {R : ℝ}
    {ν : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))}
    [ProbabilityTheory.IsMarkovKernel ν]
    (hν_supp : ∀ x, ν x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ = 0)
    {F : EuclideanSpace ℝ (Fin m) → ℝ} (hF : Continuous F)
    {Fb : EuclideanSpace ℝ (Fin m) →ᵇ ℝ} {B : ℝ} (hFb_bound : ∀ y, ‖Fb y‖ ≤ B)
    (hFb_eq : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R, Fb y = F y) :
    (∀ x, Integrable F (ν x)) ∧ (∀ x, ∫ y, F y ∂(ν x) = ∫ y, Fb y ∂(ν x)) ∧
      (∀ x, ‖∫ y, F y ∂(ν x)‖ ≤ B) ∧ MemLp (fun x => ∫ y, F y ∂(ν x)) 2 μ := by
  have hae (x : EuclideanSpace ℝ (Fin n)) : F =ᵐ[ν x] Fb := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) (hν_supp x)
    exact fun hy_ball => hy (hFb_eq y hy_ball).symm
  have hint (x : EuclideanSpace ℝ (Fin n)) : Integrable F (ν x) :=
    (Fb.integrable (ν x)).congr (hae x).symm
  have hint_eq (x : EuclideanSpace ℝ (Fin n)) : ∫ y, F y ∂(ν x) = ∫ y, Fb y ∂(ν x) :=
    integral_congr_ae (hae x)
  have hbound (x : EuclideanSpace ℝ (Fin n)) : ‖∫ y, F y ∂(ν x)‖ ≤ B := by
    rw [hint_eq x]
    calc
      ‖∫ y, Fb y ∂(ν x)‖ ≤ ∫ y, ‖Fb y‖ ∂(ν x) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, B ∂(ν x) :=
        integral_mono (Fb.integrable (ν x)).norm (integrable_const B) hFb_bound
      _ = B := by simp [integral_const]
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, F y ∂(ν x)) μ :=
    hF.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  exact ⟨hint, hint_eq, hbound, MemLp.of_bound hmeas B (Eventually.of_forall hbound)⟩

private lemma tendsto_integral_mul_of_forall_bcf {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {h_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {h_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : ℝ} (hB0 : 0 ≤ B)
    (h_seq_meas : ∀ j, AEStronglyMeasurable (h_seq j) μ)
    (h_lim_meas : AEStronglyMeasurable h_lim μ)
    (h_seq_bdd : ∀ j, ∀ᵐ x ∂μ, ‖h_seq j x‖ ≤ B) (h_lim_bdd : ∀ x, ‖h_lim x‖ ≤ B)
    (hbcf : ∀ gb : EuclideanSpace ℝ (Fin n) →ᵇ ℝ,
      Tendsto (fun j => ∫ x, h_seq j x * gb x ∂μ) atTop (𝓝 (∫ x, h_lim x * gb x ∂μ)))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 μ) :
    Tendsto (fun j => ∫ x, h_seq j x * g x ∂μ) atTop (𝓝 (∫ x, h_lim x * g x ∂μ)) := by
  have hg1 : MemLp g 1 μ := hg.mono_exponent one_le_two
  have hg_int : Integrable g μ := memLp_one_iff_integrable.mp hg1
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * (B + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hBδ_lt : B * δ < ε / 3 := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (B + 1))]
    linarith
  obtain ⟨gc, hgc_supp, heLp, hgc_cont, hgc_mem⟩ :=
    hg1.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hgc_int : Integrable gc μ := memLp_one_iff_integrable.mp hgc_mem
  have hdiff_int : Integrable (g - gc) μ := hg_int.sub hgc_int
  have h_l1_le : ∫ x, |g x - gc x| ∂μ ≤ δ := by
    rw [eLpNorm_one_eq_ofReal_integral_abs hdiff_int] at heLp
    exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp heLp
  let gc_cc : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ :=
    ⟨⟨gc, hgc_cont⟩, hgc_supp⟩
  let gb : EuclideanSpace ℝ (Fin n) →ᵇ ℝ := gc_cc.toBoundedContinuousFunction
  have hgb_apply (x : EuclideanSpace ℝ (Fin n)) : gb x = gc x := rfl
  have h_err {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_meas : AEStronglyMeasurable w μ)
      (hw_bdd : ∀ᵐ x ∂μ, ‖w x‖ ≤ B) :
      dist (∫ x, w x * g x ∂μ) (∫ x, w x * gb x ∂μ) < ε / 3 := by
    have hw_g : Integrable (fun x => w x * g x) μ := hg_int.bdd_mul hw_meas hw_bdd
    have hw_gc : Integrable (fun x => w x * gc x) μ := hgc_int.bdd_mul hw_meas hw_bdd
    simp_rw [hgb_apply]
    rw [Real.dist_eq, ← integral_sub hw_g hw_gc]
    have hsub_eq : (fun x => w x * g x - w x * gc x) = fun x => w x * (g x - gc x) := by
      ext x; ring
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc
      ‖∫ x, w x * (g x - gc x) ∂μ‖ ≤ ∫ x, ‖w x * (g x - gc x)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, B * |g x - gc x| ∂μ := by
        refine integral_mono_ae (hdiff_int.bdd_mul hw_meas hw_bdd).norm
          (hdiff_int.abs.const_mul B) ?_
        filter_upwards [hw_bdd] with x hx
        rw [norm_mul, Real.norm_eq_abs (g x - gc x)]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = B * ∫ x, |g x - gc x| ∂μ := integral_const_mul B _
      _ ≤ B * δ := mul_le_mul_of_nonneg_left h_l1_le hB0
      _ < ε / 3 := hBδ_lt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hbcf gb) (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  calc
    dist (∫ x, h_seq j x * g x ∂μ) (∫ x, h_lim x * g x ∂μ) ≤
        dist (∫ x, h_seq j x * g x ∂μ) (∫ x, h_seq j x * gb x ∂μ) +
          dist (∫ x, h_seq j x * gb x ∂μ) (∫ x, h_lim x * gb x ∂μ) +
          dist (∫ x, h_lim x * gb x ∂μ) (∫ x, h_lim x * g x ∂μ) :=
      dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
      gcongr
      · exact h_err (h_seq_meas j) (h_seq_bdd j)
      · exact hN j hj
      · rw [dist_comm]; exact h_err h_lim_meas (Eventually.of_forall h_lim_bdd)
    _ = ε := by ring

/-- **Existence of Young measures** (Evans and Gariepy, Theorem 1.46). On a bounded open set
`U ⊆ ℝⁿ`, every `L^∞(U; ℝᵐ)`-bounded sequence `f` has a subsequence `φ` and a Markov kernel `ν`
from `ℝⁿ` to `ℝᵐ` such that for every continuous function `F : ℝᵐ → ℝ`, `F` is integrable with
respect to `ν x` for all `x ∈ U`, `x ↦ ∫ y, F y ∂(ν x)` belongs to `L²(U)`, and
`x ↦ F (f (φ j) x)` converges weakly in `L²(U)` to `x ↦ ∫ y, F y ∂(ν x)`. -/
theorem young_measure_existence {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) (volume.restrict U))
    (hbdd : ∃ M : ℝ, ∀ k, ∀ᵐ x ∂volume.restrict U, ‖f k x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ)
      (ν : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))),
      StrictMono φ ∧ ProbabilityTheory.IsMarkovKernel ν ∧
        ∀ F : EuclideanSpace ℝ (Fin m) → ℝ, Continuous F →
          (∀ x ∈ U, Integrable F (ν x)) ∧
          MemLp (fun x => ∫ y, F y ∂(ν x)) 2 (volume.restrict U) ∧
          ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemLp g 2 (volume.restrict U) →
            Tendsto (fun j => ∫ x in U, F (f (φ j) x) * g x) atTop
              (𝓝 (∫ x in U, (∫ y, F y ∂(ν x)) * g x)) := by
  let X := EuclideanSpace ℝ (Fin n)
  let Y := EuclideanSpace ℝ (Fin m)
  let μ : Measure X := volume.restrict U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU_bdd.measure_lt_top.ne
  obtain ⟨M₀, hM₀⟩ := hbdd
  let R : ℝ := max M₀ 0
  have hR0 : 0 ≤ R := le_max_right M₀ 0
  let ν_dirac : ProbabilityTheory.Kernel X Y :=
    ProbabilityTheory.Kernel.deterministic (fun _ => (0 : Y)) measurable_const
  have hν_dirac_supp (x : X) : ν_dirac x (Metric.closedBall (0 : Y) R)ᶜ = 0 := by
    rw [ProbabilityTheory.Kernel.deterministic_apply, Measure.dirac_apply' _
      measurableSet_closedBall.compl]
    simp [Metric.mem_closedBall_self hR0]
  by_cases hvol0 : volume U = 0
  · have hμ_zero : μ = 0 := Measure.restrict_eq_zero.mpr hvol0
    refine ⟨id, ν_dirac, strictMono_id, inferInstance, fun F hF => ?_⟩
    obtain ⟨Fb, B, _hB0, hFb_bound, hFb_eq⟩ :=
      exists_boundedContinuousFunction_eq_on_closedBall R hF
    obtain ⟨hint, -, -, hmemLp⟩ :=
      integrable_and_memLp_of_kernel_closedBall (μ := μ) hν_dirac_supp hF hFb_bound hFb_eq
    refine ⟨fun x _ => hint x, hmemLp, fun g _ => ?_⟩
    change Tendsto (fun j => ∫ x, F (f j x) * g x ∂μ) atTop
      (𝓝 (∫ x, (∫ y, F y ∂(ν_dirac x)) * g x ∂μ))
    simp [hμ_zero]
  · have hvol_top : volume U ≠ ∞ := hU_bdd.measure_lt_top.ne
    let μ₀ : Measure X := (volume U)⁻¹ • μ
    have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
      simp only [μ₀, μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hvol0 hvol_top⟩
    let P₀ : ProbabilityMeasure X := ⟨μ₀, hμ₀_prob⟩
    let f_mk : ℕ → X → Y := fun k => (hf_meas k).mk (f k)
    have hf_mk_meas (k : ℕ) : Measurable (f_mk k) :=
      ((hf_meas k).stronglyMeasurable_mk).measurable
    let S_R : ℕ → Set X := fun k => {x | ‖f_mk k x‖ ≤ R}
    have hS_R_meas (k : ℕ) : MeasurableSet (S_R k) :=
      measurableSet_le (hf_mk_meas k).norm measurable_const
    let g_k : ℕ → X → Y := fun k => (S_R k).piecewise (f_mk k) (fun _ => 0)
    have hg_k_meas (k : ℕ) : Measurable (g_k k) :=
      Measurable.piecewise (hS_R_meas k) (hf_mk_meas k) measurable_const
    have hg_k_ball (k : ℕ) (x : X) : g_k k x ∈ Metric.closedBall (0 : Y) R := by
      dsimp [g_k, Set.piecewise]; split_ifs with hx
      · exact mem_closedBall_zero_iff.mpr hx
      · exact Metric.mem_closedBall_self hR0
    have hg_k_ae_μ (k : ℕ) : f k =ᵐ[μ] g_k k := by
      filter_upwards [(hf_meas k).ae_eq_mk, hM₀ k] with x hx1 hx2
      have hx_SR : x ∈ S_R k := by
        dsimp [S_R, f_mk]; rw [← hx1]; exact hx2.trans (le_max_left M₀ 0)
      dsimp [g_k]; rw [Set.piecewise_eq_of_mem _ _ _ hx_SR, hx1]
    have hg_k_ae_μ₀ (k : ℕ) : f k =ᵐ[μ₀] g_k k :=
      Measure.ae_smul_measure (hg_k_ae_μ k) (volume U)⁻¹
    let Γ : ℕ → X → X × Y := fun k x => (x, g_k k x)
    have hΓ_meas (k : ℕ) : Measurable (Γ k) := measurable_id.prodMk (hg_k_meas k)
    let P : ℕ → ProbabilityMeasure (X × Y) := fun k => P₀.map (Γ k)
    let K : Set (X × Y) := closure U ×ˢ Metric.closedBall (0 : Y) R
    have hK_comp : IsCompact K := hU_bdd.isCompact_closure.prod (isCompact_closedBall 0 R)
    have hP_K (k : ℕ) : (P k : Measure (X × Y)) Kᶜ = 0 := by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (hΓ_meas k) hK_comp.isClosed.isOpen_compl.measurableSet]
      have h_sub : Γ k ⁻¹' Kᶜ ⊆ Uᶜ := fun x hx hxU => hx ⟨subset_closure hxU, hg_k_ball k x⟩
      refine measure_mono_null h_sub ?_
      simp [P₀, μ₀, μ, Measure.restrict_apply hU_open.measurableSet.compl]
    have hComp : IsCompact {Q : ProbabilityMeasure (X × Y) | ∀ _ : ℕ, Q Kᶜ ≤ 0} :=
      isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
        tendsto_const_nhds (fun _ => hK_comp) (Or.inr monotone_const)
    have hP_mem (k : ℕ) : P k ∈ {Q : ProbabilityMeasure (X × Y) | ∀ _ : ℕ, Q Kᶜ ≤ 0} := fun _ =>
      ((ProbabilityMeasure.null_iff_toMeasure_null (P k) Kᶜ).mpr (hP_K k)).le
    obtain ⟨P_inf, hP_inf_mem, φ, hφ, hP_tendsto⟩ := hComp.isSeqCompact hP_mem
    have hP_inf_K : (P_inf : Measure (X × Y)) Kᶜ = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null P_inf Kᶜ).mp
        (nonpos_iff_eq_zero.mp (hP_inf_mem 0))
    have hP_inf_fst : (P_inf : Measure (X × Y)).fst = μ₀ := by
      have ht1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun j => P (φ j)) P_inf hP_tendsto continuous_fst
      have hmap_eq (j : ℕ) : (P (φ j)).map Prod.fst = P₀ := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
          Measure.map_map continuous_fst.measurable (hΓ_meas (φ j))]
        exact Measure.map_id
      simp_rw [hmap_eq] at ht1
      exact congr_arg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht1 tendsto_const_nhds)
    let ν₀ : ProbabilityTheory.Kernel X Y := (P_inf : Measure (X × Y)).condKernel
    let A : Set X := {x | ν₀ x (Metric.closedBall (0 : Y) R)ᶜ = 0}
    have hA_meas : MeasurableSet A :=
      ProbabilityTheory.Kernel.measurable_coe ν₀ measurableSet_closedBall.compl
        (measurableSet_singleton 0)
    have hA_ae : ∀ᵐ x ∂μ₀, x ∈ A := by
      have h_lint :
          ∫⁻ x, ν₀ x (Metric.closedBall (0 : Y) R)ᶜ ∂(P_inf : Measure (X × Y)).fst = 0 := by
        rw [← setLIntegral_univ,
          Measure.setLIntegral_condKernel_eq_measure_prod MeasurableSet.univ
            measurableSet_closedBall.compl]
        refine measure_mono_null (fun p hp => ?_) hP_inf_K
        intro hpK; exact hp.2 hpK.2
      rw [hP_inf_fst] at h_lint
      exact (lintegral_eq_zero_iff
        (ProbabilityTheory.Kernel.measurable_coe ν₀ measurableSet_closedBall.compl)).mp h_lint
    let ν : ProbabilityTheory.Kernel X Y :=
      ProbabilityTheory.Kernel.piecewise hA_meas ν₀ ν_dirac
    have hν_supp (x : X) : ν x (Metric.closedBall (0 : Y) R)ᶜ = 0 := by
      classical
      rw [ProbabilityTheory.Kernel.piecewise_apply]
      split_ifs with hx
      · exact hx
      · exact hν_dirac_supp x
    have hν_ae : ∀ᵐ x ∂μ₀, ν x = ν₀ x := by
      filter_upwards [hA_ae] with x hx
      classical
      rw [ProbabilityTheory.Kernel.piecewise_apply, ite_eq_left_iff.mpr (fun h => absurd hx h)]
    refine ⟨φ, ν, hφ, inferInstance, fun F hF => ?_⟩
    obtain ⟨Fb, B, hB0, hFb_bound, hFb_eq⟩ :=
      exists_boundedContinuousFunction_eq_on_closedBall R hF
    obtain ⟨hint, hint_eq, hbound, hmemLp⟩ :=
      integrable_and_memLp_of_kernel_closedBall (μ := μ) hν_supp hF hFb_bound hFb_eq
    refine ⟨fun x _ => hint x, hmemLp, fun g hg => ?_⟩
    have h_seq_meas (j : ℕ) : AEStronglyMeasurable (fun x => F (f (φ j) x)) μ :=
      hF.comp_aestronglyMeasurable (hf_meas (φ j))
    have h_seq_bdd (j : ℕ) : ∀ᵐ x ∂μ, ‖F (f (φ j) x)‖ ≤ B := by
      filter_upwards [hg_k_ae_μ (φ j)] with x hx
      rw [hx, ← hFb_eq (g_k (φ j) x) (hg_k_ball (φ j) x)]
      exact hFb_bound (g_k (φ j) x)
    refine tendsto_integral_mul_of_forall_bcf hB0 h_seq_meas hmemLp.aestronglyMeasurable
      h_seq_bdd hbound (fun gb => ?_) hg
    let H : (X × Y) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun p : X × Y => Fb p.2 * gb p.1)
        ((Fb.continuous.comp continuous_snd).mul (gb.continuous.comp continuous_fst))
        (B * ‖gb‖) (fun p => by
          rw [norm_mul]
          exact mul_le_mul (hFb_bound p.2) (gb.norm_coe_le_norm p.1) (norm_nonneg _) hB0)
    have hH_tendsto := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_tendsto H
    have hH_j (j : ℕ) :
        (∫ p, H p ∂(P (φ j) : Measure (X × Y))) = ∫ x, F (f (φ j) x) * gb x ∂μ₀ := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map (hΓ_meas (φ j)).aemeasurable H.continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_; filter_upwards [hg_k_ae_μ₀ (φ j)] with x hx
      change Fb (g_k (φ j) x) * gb x = F (f (φ j) x) * gb x
      rw [hFb_eq (g_k (φ j) x) (hg_k_ball (φ j) x), hx]
    have hH_inf :
        (∫ p, H p ∂(P_inf : Measure (X × Y))) = ∫ x, (∫ y, F y ∂(ν x)) * gb x ∂μ₀ := by
      rw [← (P_inf : Measure (X × Y)).integral_condKernel (H.integrable _), hP_inf_fst]
      refine integral_congr_ae ?_; filter_upwards [hν_ae] with x hx
      change (∫ y, Fb y * gb x ∂(ν₀ x)) = (∫ y, F y ∂(ν x)) * gb x
      rw [← hx, integral_mul_const, ← hint_eq x]
    have h_eq1 (j : ℕ) : (volume U).toReal * ∫ p, H p ∂((P ∘ φ) j : Measure (X × Y)) =
        ∫ x, F (f (φ j) x) * gb x ∂μ := by
      rw [Function.comp_apply, hH_j j, integral_smul_measure, smul_eq_mul, ← mul_assoc,
        ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hvol0 hvol_top, ENNReal.toReal_one, one_mul]
    have h_eq2 : (volume U).toReal * ∫ p, H p ∂(P_inf : Measure (X × Y)) =
        ∫ x, (∫ y, F y ∂(ν x)) * gb x ∂μ := by
      rw [hH_inf, integral_smul_measure, smul_eq_mul, ← mul_assoc,
        ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hvol0 hvol_top, ENNReal.toReal_one, one_mul]
    have h_lim := hH_tendsto.const_mul (volume U).toReal
    rw [h_eq2] at h_lim; exact h_lim.congr h_eq1

end AnalysisBase.Lp
