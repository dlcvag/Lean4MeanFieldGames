/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Non-reflexivity of `L¹(Ω)` on nonempty open subsets of `ℝⁿ`

This module formalizes Corollary 4.14.7 (printed p. 181) of Friedman, *Foundations of Modern
Analysis* (Dover, 1982):

* `AnalysisBase.Lp.not_reflexive_l1_open`: for `0 < n` and any nonempty open subset
  `Ω ⊆ EuclideanSpace ℝ (Fin n)`, the real Lebesgue space `Lp ℝ 1 (volume.restrict Ω)` is not
  reflexive, i.e., `NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 (volume.restrict Ω))` is not
  surjective.

Friedman's Theorem 4.10.6 (printed p. 161, a Banach space is reflexive if and only if its dual is
reflexive) is already formalized in `AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive`
(`lean/AnalysisBase/FunctionalAnalysis/Kakutani.lean`) and
`AnalysisBase.FunctionalAnalysis.reflexive_iff_strongDual_reflexive`
(`lean/AnalysisBase/FunctionalAnalysis/Separability.lean`).

## Mathematical notes and edge cases

Friedman deduces Corollary 4.14.7 from `(L¹(Ω))⋆ ≅ L^∞(Ω)` (Theorem 4.14.6), non-separability of
`L^∞(Ω)` (Problem 4.14.2), separability of `L¹(Ω)`, and Theorem 4.10.1. Here we give a direct
self-contained proof via sequential weak compactness
(`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`, cf. Brezis, §4.3,
Remark 5): choosing `B(x₀, r) ⊆ Ω`, the normalized indicators of the shrinking balls
`B_k = B(x₀, r / (k + 1))` have unit `L¹(Ω)` norm; if `L¹(Ω)` were reflexive, a subsequence would
converge weakly to some `u₀ ∈ L¹(Ω)` with `∫_Ω u₀ = 1`, whereas testing against `(B_m)ᶜ` yields
`∫_{Ω \ B_m} u₀ = 0` for all `m`, forcing `∫_Ω u₀ = 0` by dominated convergence because `{x₀}` has
Lebesgue measure zero when `0 < n`.

Both `0 < n` and `Ω.Nonempty` are essential in Lean (verified by the private counterexamples
`reflexive_l1_univ_fin_zero` and `reflexive_l1_empty` below): at `n = 0`,
`EuclideanSpace ℝ (Fin 0)` is a singleton with positive finite Lebesgue measure, so `L¹(Set.univ)`
is one-dimensional and reflexive; at `Ω = ∅`, `L¹(∅)` is the zero space and trivially reflexive.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- Continuous linear functional `v ↦ ∫ x in S, v x ∂μ` on `L¹(μ)`. -/
private noncomputable def setIntegralCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) : StrongDual ℝ (Lp ℝ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x in S, v x ∂μ
      map_add' := fun v w => by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))]
        exact integral_add (L1.integrable_coeFn v).integrableOn
          (L1.integrable_coeFn w).integrableOn
      map_smul' := fun c v => by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c v))]
        simpa [Pi.smul_apply, smul_eq_mul] using
          integral_const_mul c (v : α → ℝ) (μ := μ.restrict S) }
    1 fun v => by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral (L1.integrable_coeFn v).norm
          (Eventually.of_forall fun _ => norm_nonneg _))

private lemma setIntegralCLM_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (v : Lp ℝ 1 μ) : setIntegralCLM μ S v = ∫ x in S, v x ∂μ :=
  rfl

/-- In positive dimension `0 < n`, singletons have Lebesgue measure zero, so `y ≠ z` holds almost
everywhere. -/
private lemma ae_ne_point {n : ℕ} (hn : 0 < n) (z : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ≠ z := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  filter_upwards [(Set.countable_singleton z).ae_notMem volume] with y hy h
  exact hy (by simp [h])

/-- Counterexample when `n = 0`: `EuclideanSpace ℝ (Fin 0)` is a singleton of positive finite
Lebesgue measure, so `L¹(Set.univ)` is one-dimensional and reflexive. -/
private lemma reflexive_l1_univ_fin_zero :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ
        (Lp ℝ 1 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))))) := by
  let E0 := EuclideanSpace ℝ (Fin 0)
  let μ0 : Measure E0 := volume.restrict (Set.univ : Set E0)
  have hμ0_pos : 0 < μ0 Set.univ := by
    dsimp only [μ0]
    rw [Measure.restrict_univ]
    exact (measure_ball_pos volume (0 : E0) zero_lt_one).trans_le (measure_mono (subset_univ _))
  have hμ0_lt_top : μ0 Set.univ < ∞ := by
    dsimp only [μ0]
    rw [Measure.restrict_univ]
    exact isCompact_univ.measure_lt_top
  have hM_pos : 0 < μ0.real Set.univ := ENNReal.toReal_pos hμ0_pos.ne' hμ0_lt_top.ne
  let c0 : Lp ℝ 1 μ0 := indicatorConstLp 1 MeasurableSet.univ hμ0_lt_top.ne (1 : ℝ)
  let c1 : Lp ℝ 1 μ0 := (μ0.real Set.univ)⁻¹ • c0
  let ev1 : StrongDual ℝ (Lp ℝ 1 μ0) := setIntegralCLM μ0 Set.univ
  have hc0_ae : (c0 : E0 → ℝ) =ᵐ[μ0] fun _ => (1 : ℝ) := by
    filter_upwards [indicatorConstLp_coeFn (μ := μ0) (p := 1) (hs := MeasurableSet.univ)
      (hμs := hμ0_lt_top.ne) (c := (1 : ℝ))] with x hx
    rw [hx, Set.indicator_of_mem (mem_univ x)]
  have hf_span : ∀ f : Lp ℝ 1 μ0, f = (ev1 f) • c1 := by
    intro f
    have hf_const : (f : E0 → ℝ) =ᵐ[μ0] fun _ => f 0 :=
      Eventually.of_forall fun x => congr_arg f (Subsingleton.elim x 0)
    have hev1_f : ev1 f = μ0.real Set.univ * f 0 := by
      rw [setIntegralCLM_apply, Measure.restrict_univ, integral_congr_ae hf_const,
        integral_const, smul_eq_mul]
    have hf_c0 : f = f 0 • c0 := by
      apply Lp.ext
      filter_upwards [hf_const, Lp.coeFn_smul (f 0) c0, hc0_ae] with x hfx hsmul hc0x
      rw [hfx, hsmul, Pi.smul_apply, hc0x, smul_eq_mul, mul_one]
    rw [hev1_f, smul_smul, mul_comm (μ0.real Set.univ) (f 0), mul_assoc,
      mul_inv_cancel₀ hM_pos.ne', mul_one, ← hf_c0]
  intro Φ
  refine ⟨(Φ ev1) • c1, ?_⟩
  ext φ
  have hφ_eq : φ = (φ c1) • ev1 := by
    ext f
    conv_lhs => rw [hf_span f]
    rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hlhs : NormedSpace.inclusionInDoubleDual ℝ _ ((Φ ev1) • c1) φ = (Φ ev1) * (φ c1) := by
    rw [NormedSpace.dual_def, map_smul, smul_eq_mul]
  have hrhs : Φ φ = (Φ ev1) * (φ c1) := by
    conv_lhs => rw [hφ_eq]
    rw [map_smul, smul_eq_mul, mul_comm]
  exact hlhs.trans hrhs.symm

/-- Counterexample when `Ω = ∅`: `volume.restrict ∅ = 0`, so `L¹(∅)` is a subsingleton and
trivially reflexive. -/
private lemma reflexive_l1_empty (n : ℕ) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ
        (Lp ℝ 1 (volume.restrict (∅ : Set (EuclideanSpace ℝ (Fin n)))))) := by
  intro Φ
  refine ⟨0, ?_⟩
  ext φ
  have hφ0 : φ = 0 := by
    ext f
    have hf0 : f = 0 := by
      apply Lp.ext
      simp [Measure.restrict_empty, Filter.EventuallyEq]
    simp [hf0]
  simp [hφ0]

/-- **Friedman, Corollary 4.14.7 (printed p. 181).** For `0 < n` and any nonempty open subset
`Ω ⊆ ℝⁿ`, the real Banach space `L¹(Ω)` is not reflexive.

Friedman states "The space `L¹(Ω)` is not reflexive", where `Ω` is an open set in Euclidean space
`ℝⁿ` (Problem 4.14.2, p. 184; Section 1.7, p. 16, where `n ≥ 1`). In Lean we make explicit the
dimension condition `0 < n` and nonemptiness `Ω.Nonempty` (both necessary, since `L¹(Ω)` is
one-dimensional at `n = 0, Ω = Set.univ` and zero-dimensional at `Ω = ∅`), model `L¹(Ω)` over real
scalars as `Lp ℝ 1 (volume.restrict Ω)` following project convention, and express reflexivity via
surjectivity of the canonical bidual evaluation `NormedSpace.inclusionInDoubleDual`. -/
theorem not_reflexive_l1_open {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 (volume.restrict Ω))) := by
  intro h_refl
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume.restrict Ω
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  let rad : ℕ → ℝ := fun k => r / (k + 1 : ℝ)
  let B : ℕ → Set E := fun k => Metric.ball x₀ (rad k)
  have hrad_pos : ∀ k, 0 < rad k := fun k => div_pos hr_pos (Nat.cast_add_one_pos k)
  have hB_sub : ∀ k, B k ⊆ Ω := by
    intro k
    refine (Metric.ball_subset_ball ?_).trans hr_sub
    exact div_le_self hr_pos.le (by exact_mod_cast Nat.le_add_left 1 k)
  have hμB_eq : ∀ k, μ (B k) = volume (B k) := by
    intro k
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr (hB_sub k)]
  have hμB_pos : ∀ k, 0 < μ (B k) := by
    intro k
    rw [hμB_eq k]
    exact measure_ball_pos volume x₀ (hrad_pos k)
  have hμB_lt_top : ∀ k, μ (B k) < ∞ := by
    intro k
    rw [hμB_eq k]
    exact measure_ball_lt_top
  have hμB_real_pos : ∀ k, 0 < μ.real (B k) := fun k =>
    ENNReal.toReal_pos (hμB_pos k).ne' (hμB_lt_top k).ne
  let u : ℕ → Lp ℝ 1 μ := fun k =>
    (μ.real (B k))⁻¹ • indicatorConstLp 1 measurableSet_ball (hμB_lt_top k).ne (1 : ℝ)
  have hu_norm : ∀ k, ‖u k‖ = 1 := by
    intro k
    rw [norm_smul, norm_indicatorConstLp (by simp) (by simp), Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hμB_real_pos k)), norm_one, one_mul, ENNReal.toReal_one,
      div_one, Real.rpow_one]
    exact inv_mul_cancel₀ (hμB_real_pos k).ne'
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hu_norm k).le
  obtain ⟨u₀, φ, hφ, hweak⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive h_refl hu_bdd
  have hu_coe : ∀ k, (u k : E → ℝ) =ᵐ[μ] (B k).indicator fun _ => (μ.real (B k))⁻¹ := by
    intro k
    filter_upwards [Lp.coeFn_smul (μ.real (B k))⁻¹
      (indicatorConstLp 1 measurableSet_ball (hμB_lt_top k).ne (1 : ℝ)),
      indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := measurableSet_ball)
        (hμs := (hμB_lt_top k).ne) (c := (1 : ℝ))] with x hsmul hind
    rw [hsmul, Pi.smul_apply, hind]
    by_cases hx : x ∈ B k
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  have hu_int_univ : ∀ k, setIntegralCLM μ Set.univ (u k) = 1 := by
    intro k
    rw [setIntegralCLM_apply, Measure.restrict_univ, integral_congr_ae (hu_coe k),
      integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ (hμB_real_pos k).ne']
  have hu₀_univ : ∫ x, u₀ x ∂μ = 1 := by
    have hlim := hweak (setIntegralCLM μ Set.univ)
    simp only [hu_int_univ] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    simpa [setIntegralCLM_apply] using heq
  have hu₀_compl : ∀ m, ∫ x in (B m)ᶜ, u₀ x ∂μ = 0 := by
    intro m
    have h_ev : ∀ᶠ k in atTop, setIntegralCLM μ (B m)ᶜ (u (φ k)) = 0 := by
      rw [eventually_atTop]
      refine ⟨m, fun k hmk => ?_⟩
      have hmφ : m ≤ φ k := hmk.trans (hφ.id_le k)
      have hsub : B (φ k) ⊆ B m := by
        refine Metric.ball_subset_ball ?_
        exact div_le_div_of_nonneg_left hr_pos.le (Nat.cast_add_one_pos m)
          (by exact_mod_cast Nat.add_le_add_right hmφ 1)
      have hBm_meas : MeasurableSet (B m)ᶜ := (measurableSet_ball : MeasurableSet (B m)).compl
      have hzero : (u (φ k) : E → ℝ) =ᵐ[μ.restrict (B m)ᶜ] fun _ => (0 : ℝ) := by
        refine (ae_restrict_iff' hBm_meas).mpr ?_
        filter_upwards [hu_coe (φ k)] with x hx hx_compl
        rw [hx, Set.indicator_of_notMem (fun h => hx_compl (hsub h))]
      rw [setIntegralCLM_apply, integral_congr_ae hzero, integral_zero]
    have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (setIntegralCLM μ (B m)ᶜ u₀)) :=
      (hweak (setIntegralCLM μ (B m)ᶜ)).congr' h_ev
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have h_dct : Tendsto (fun m => ∫ x, (B m)ᶜ.indicator u₀ x ∂μ) atTop (𝓝 (∫ x, u₀ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u₀ x‖) ?_
      (L1.integrable_coeFn u₀).norm ?_ ?_
    · intro m
      exact (Lp.aestronglyMeasurable u₀).indicator measurableSet_ball.compl
    · intro m
      exact Eventually.of_forall fun x => norm_indicator_le_norm_self (u₀ : E → ℝ) x
    · filter_upwards [ae_restrict_of_ae (ae_ne_point hn x₀)] with x hx
      have hd : 0 < dist x x₀ := dist_pos.mpr hx
      obtain ⟨M, hM⟩ := exists_nat_gt (r / dist x x₀)
      refine tendsto_const_nhds.congr' ?_
      change ∀ᶠ m in atTop, u₀ x = (B m)ᶜ.indicator u₀ x
      rw [eventually_atTop]
      refine ⟨M, fun m hm => ?_⟩
      have hrad_le : rad m ≤ dist x x₀ := by
        have hm_pos : (0 : ℝ) < m + 1 := Nat.cast_add_one_pos m
        rw [div_le_iff₀ hm_pos, mul_comm]
        refine (div_le_iff₀ hd).mp (hM.le.trans ?_)
        exact_mod_cast Nat.le_succ_of_le hm
      have hx_compl : x ∈ (B m)ᶜ := by
        simpa [B, Metric.mem_ball] using hrad_le
      exact (Set.indicator_of_mem hx_compl u₀).symm
  have h_zero_seq : ∀ m, ∫ x, (B m)ᶜ.indicator u₀ x ∂μ = 0 := by
    intro m
    rw [integral_indicator measurableSet_ball.compl, hu₀_compl m]
  have hu₀_zero : ∫ x, u₀ x ∂μ = 0 := by
    have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (∫ x, u₀ x ∂μ)) :=
      h_dct.congr h_zero_seq
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  linarith

end AnalysisBase.Lp
