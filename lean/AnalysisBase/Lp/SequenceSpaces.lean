/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# Duality, non-separability, and non-reflexivity of endpoint sequence spaces

This module proves Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(`brezisFunctionalAnalysisSobolev2010`), §11.3, Propositions 11.17, 11.19, and 11.21 (printed
pp. 358–360):

* `AnalysisBase.Lp.not_separableSpace_lp_infty` (Proposition 11.17): the space
  `lp (fun _ : ℕ => ℝ) ∞` of bounded real sequences is not separable.
* `AnalysisBase.Lp.c0_dual_is_l1` (Proposition 11.19): the strong dual of the space
  `ZeroAtInftyContinuousMap ℕ ℝ` of real null sequences is linearly isometric to
  `lp (fun _ : ℕ => ℝ) 1` via the series pairing `φ x = ∑' n, T φ n * x n`.
* `AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive` (Proposition 11.21): none of the
  endpoint real sequence spaces `lp (fun _ : ℕ => ℝ) 1`, `lp (fun _ : ℕ => ℝ) ∞`, or
  `ZeroAtInftyContinuousMap ℕ ℝ` is reflexive.
-/

open Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-! ### Proposition 11.17: `ℓ^∞` is not separable -/

/-- **Brezis, Proposition 11.17.** The Banach space `ℓ^∞` of bounded real sequences is not
separable. -/
theorem not_separableSpace_lp_infty :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) ∞) := by
  intro hsep
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq (lp (fun _ : ℕ => ℝ) ∞)
  let bFun : ℕ → ℝ := fun n => if 0 ≤ a n n then -1 else 1
  have hb_mem : Memℓp bFun ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [bFun]
    split_ifs <;> simp
  let b : lp (fun _ : ℕ => ℝ) ∞ := ⟨bFun, hb_mem⟩
  obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (ha b) 1 one_pos
  rw [dist_eq_norm] at hn
  have hcoord : 1 ≤ ‖(b - a n) n‖ := by
    change 1 ≤ |bFun n - a n n|
    dsimp [bFun]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hle : ‖(b - a n) n‖ ≤ ‖b - a n‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero (b - a n) n
  linarith

/-! ### Helpers on `c₀ = ZeroAtInftyContinuousMap ℕ ℝ` and `ℓ¹` -/

private lemma c0_tendsto_zero (x : ZeroAtInftyContinuousMap ℕ ℝ) :
    Tendsto x atTop (𝓝 0) := by
  simpa only [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x

private lemma c0_norm_apply_le (x : ZeroAtInftyContinuousMap ℕ ℝ) (n : ℕ) :
    ‖x n‖ ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm n

private lemma c0_norm_le_iff (x : ZeroAtInftyContinuousMap ℕ ℝ) (M : ℝ) :
    ‖x‖ ≤ M ↔ ∀ n, ‖x n‖ ≤ M :=
  BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)

private def c0Single (n : ℕ) (r : ℝ) : ZeroAtInftyContinuousMap ℕ ℝ where
  toFun k := if k = n then r else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_gt_atTop n] with k hk
    exact ite_eq_right hk.ne'

@[simp]
private lemma c0Single_apply (n : ℕ) (r : ℝ) (k : ℕ) :
    c0Single n r k = if k = n then r else 0 :=
  rfl

private lemma c0_finsetSum_apply {ι : Type*} (s : Finset ι)
    (f : ι → ZeroAtInftyContinuousMap ℕ ℝ) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma tendsto_sum_c0Single (x : ZeroAtInftyContinuousMap ℕ ℝ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, x k • c0Single k 1) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (c0_tendsto_zero x) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine lt_of_le_of_lt ((c0_norm_le_iff _ (ε / 2)).mpr fun k => ?_) (half_lt_self hε)
  change ‖x k - (∑ j ∈ Finset.range N, x j • c0Single j 1) k‖ ≤ ε / 2
  rw [c0_finsetSum_apply]
  by_cases hk : k < N
  · have hsum : (∑ j ∈ Finset.range N, (x j • c0Single j 1) k) = x k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hk_mem
        exact False.elim (hk_mem (Finset.mem_range.mpr hk))
    rw [hsum, sub_self, norm_zero]
    positivity
  · have hsum : (∑ j ∈ Finset.range N, (x j • c0Single j 1) k) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : k ≠ j := (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk)).ne'
      simp [hjk]
    rw [hsum, sub_zero]
    simpa [dist_zero_right] using (hN₀ k (hN.trans (not_lt.mp hk))).le

private lemma summable_norm_lp_one (u : lp (fun _ : ℕ => ℝ) 1) :
    Summable (fun n => ‖u n‖) := by
  simpa using (lp.memℓp u).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

private lemma tsum_norm_lp_one (u : lp (fun _ : ℕ => ℝ) 1) :
    (∑' n, ‖u n‖) = ‖u‖ := by
  simpa using (lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) u).symm

private lemma summable_mul_c0 (u : lp (fun _ : ℕ => ℝ) 1)
    (x : ZeroAtInftyContinuousMap ℕ ℝ) :
    Summable (fun n => u n * x n) := by
  refine Summable.of_norm_bounded ((summable_norm_lp_one u).mul_right ‖x‖) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (c0_norm_apply_le x n) (norm_nonneg _)

private lemma norm_tsum_mul_c0_le (u : lp (fun _ : ℕ => ℝ) 1)
    (x : ZeroAtInftyContinuousMap ℕ ℝ) :
    ‖∑' n, u n * x n‖ ≤ ‖u‖ * ‖x‖ := by
  calc
    ‖∑' n, u n * x n‖ ≤ ∑' n, ‖u n * x n‖ :=
      norm_tsum_le_tsum_norm (summable_mul_c0 u x).norm
    _ ≤ ∑' n, (‖u n‖ * ‖x‖) :=
      Summable.tsum_le_tsum
        (fun n => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (c0_norm_apply_le x n) (norm_nonneg _))
        (summable_mul_c0 u x).norm ((summable_norm_lp_one u).mul_right ‖x‖)
    _ = (∑' n, ‖u n‖) * ‖x‖ := tsum_mul_right
    _ = ‖u‖ * ‖x‖ := by rw [tsum_norm_lp_one]

/-! ### Proposition 11.19: `(c₀)* ≃ₗᵢ ℓ¹` -/

private noncomputable def c0DualFromL1 (u : lp (fun _ : ℕ => ℝ) 1) :
    StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n, u n * x n
      map_add' := fun x y => by
        simp_rw [ZeroAtInftyContinuousMap.add_apply, mul_add]
        exact (summable_mul_c0 u x).tsum_add (summable_mul_c0 u y)
      map_smul' := fun c x => by
        simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_assoc, mul_comm (u _) c, mul_assoc]
        exact (summable_mul_c0 u x).tsum_const_smul c }
    ‖u‖ (fun x => norm_tsum_mul_c0_le u x)

@[simp]
private lemma c0DualFromL1_apply (u : lp (fun _ : ℕ => ℝ) 1)
    (x : ZeroAtInftyContinuousMap ℕ ℝ) :
    c0DualFromL1 u x = ∑' n, u n * x n :=
  rfl

private lemma norm_c0DualFromL1_le (u : lp (fun _ : ℕ => ℝ) 1) :
    ‖c0DualFromL1 u‖ ≤ ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (lp.norm_nonneg' u) _

private lemma sum_norm_eval_c0Single_le
    (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) (s : Finset ℕ) :
    ∑ n ∈ s, ‖φ (c0Single n 1)‖ ≤ ‖φ‖ := by
  let sgn : ℕ → ℝ := fun n => if 0 ≤ φ (c0Single n 1) then 1 else -1
  let v : ZeroAtInftyContinuousMap ℕ ℝ := ∑ n ∈ s, sgn n • c0Single n 1
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [c0_norm_le_iff]
    intro k
    change ‖(∑ n ∈ s, sgn n • c0Single n 1) k‖ ≤ 1
    rw [c0_finsetSum_apply]
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single k]
      · dsimp [sgn]
        split_ifs <;> simp
      · intro n _ hnk
        simp [hnk.symm]
      · intro hk_not
        exact False.elim (hk_not hk)
    · have hzero : (∑ n ∈ s, (sgn n • c0Single n 1) k) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hkn : k ≠ n := fun h => hk (h ▸ hn)
        simp [hkn]
      rw [hzero, norm_zero]
      exact zero_le_one
  have hφv : φ v = ∑ n ∈ s, ‖φ (c0Single n 1)‖ := by
    simp only [v, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.norm_eq_abs]
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      ring
  calc
    ∑ n ∈ s, ‖φ (c0Single n 1)‖ = φ v := hφv.symm
    _ ≤ ‖φ v‖ := Real.le_norm_self _
    _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _

private noncomputable def c0DualToL1
    (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) : lp (fun _ : ℕ => ℝ) 1 :=
  ⟨fun n => φ (c0Single n 1), by
    refine memℓp_gen' (C := ‖φ‖) fun s => ?_
    simpa using sum_norm_eval_c0Single_le φ s⟩

@[simp]
private lemma c0DualToL1_apply (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) (n : ℕ) :
    c0DualToL1 φ n = φ (c0Single n 1) :=
  rfl

private lemma norm_c0DualToL1_le (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) :
    ‖c0DualToL1 φ‖ ≤ ‖φ‖ := by
  refine lp.norm_le_of_forall_sum_le (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) (norm_nonneg φ) ?_
  intro s
  simpa using sum_norm_eval_c0Single_le φ s

private lemma c0DualToL1_fromL1 (u : lp (fun _ : ℕ => ℝ) 1) :
    c0DualToL1 (c0DualFromL1 u) = u := by
  ext n
  rw [c0DualToL1_apply, c0DualFromL1_apply, tsum_eq_single n]
  · simp
  · intro k hkn
    simp [hkn]

private lemma c0DualFromL1_toL1 (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) :
    c0DualFromL1 (c0DualToL1 φ) = φ := by
  ext x
  have h1 : Tendsto (fun N => φ (∑ k ∈ Finset.range N, x k • c0Single k 1)) atTop (𝓝 (φ x)) :=
    (φ.continuous.tendsto x).comp (tendsto_sum_c0Single x)
  have h1' : Tendsto (fun N => ∑ k ∈ Finset.range N, c0DualToL1 φ k * x k) atTop (𝓝 (φ x)) := by
    refine h1.congr fun N => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, c0DualToL1_apply, mul_comm]
  have h2 : Tendsto (fun N => ∑ k ∈ Finset.range N, c0DualToL1 φ k * x k) atTop
      (𝓝 (c0DualFromL1 (c0DualToL1 φ) x)) := by
    rw [c0DualFromL1_apply]
    exact (summable_mul_c0 (c0DualToL1 φ) x).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h2 h1'

private noncomputable def c0DualEquiv :
    StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 1 where
  toFun := c0DualToL1
  invFun := c0DualFromL1
  map_add' φ ψ := by ext n; simp
  map_smul' c φ := by ext n; simp
  left_inv := c0DualFromL1_toL1
  right_inv := c0DualToL1_fromL1
  norm_map' φ := by
    refine le_antisymm (norm_c0DualToL1_le φ) ?_
    calc
      ‖φ‖ = ‖c0DualFromL1 (c0DualToL1 φ)‖ := by rw [c0DualFromL1_toL1]
      _ ≤ ‖c0DualToL1 φ‖ := norm_c0DualFromL1_le _

/-- **Brezis, Proposition 11.19.** The strong dual of `c₀` (`ZeroAtInftyContinuousMap ℕ ℝ`) is
linearly isometric to `ℓ¹` (`lp (fun _ : ℕ => ℝ) 1`) via the series pairing
`φ x = ∑' n, T φ n * x n`. -/
theorem c0_dual_is_l1 :
    ∃ T : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 1,
      ∀ (φ : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ))
        (x : ZeroAtInftyContinuousMap ℕ ℝ),
        φ x = ∑' n, T φ n * x n := by
  refine ⟨c0DualEquiv, fun φ x => ?_⟩
  conv_lhs => rw [← c0DualFromL1_toL1 φ]
  rfl

/-! ### Proposition 11.21: `ℓ¹`, `ℓ^∞`, and `c₀` are not reflexive -/

private lemma not_reflexive_c0 :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) := by
  intro hc0
  let Λ : StrongDual ℝ (StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) :=
    (lp.tsumCLM ℝ ℕ ℝ).comp c0DualEquiv.toLinearIsometry.toContinuousLinearMap
  obtain ⟨x, hx⟩ := hc0 Λ
  have hx_one : ∀ n : ℕ, x n = 1 := by
    intro n
    let en : lp (fun _ : ℕ => ℝ) 1 := lp.single (E := fun _ : ℕ => ℝ) 1 n 1
    let φn : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ) := c0DualFromL1 en
    have heval := congrArg (fun F => F φn) hx
    have hlhs : NormedSpace.inclusionInDoubleDual ℝ _ x φn = x n := by
      change c0DualFromL1 en x = x n
      rw [c0DualFromL1_apply, tsum_eq_single n]
      · simp [en]
      · intro k hkn
        rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 n 1 hkn, zero_mul]
    have hrhs : Λ φn = 1 := by
      change ∑' k, c0DualToL1 (c0DualFromL1 en) k = 1
      rw [c0DualToL1_fromL1, tsum_eq_single n]
      · exact lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 n 1
      · intro k hkn
        exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 n 1 hkn
    linarith
  have ht1 : Tendsto (x : ℕ → ℝ) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun n => (hx_one n).symm
  have ht0 : Tendsto (x : ℕ → ℝ) atTop (𝓝 (0 : ℝ)) := c0_tendsto_zero x
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

private lemma reflexive_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro ξ
  let eCLM : E →L[ℝ] F := e.toLinearIsometry.toContinuousLinearMap
  let eSymmCLM : F →L[ℝ] E := e.symm.toLinearIsometry.toContinuousLinearMap
  let pull : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
    LinearMap.mkContinuous
      { toFun := fun ψ => ψ.comp eCLM
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun ψ => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        change ‖ψ (e x)‖ ≤ (1 * ‖ψ‖) * ‖x‖
        rw [one_mul, ← e.norm_map x]
        exact ψ.le_opNorm (e x))
  obtain ⟨y, hy⟩ := hF (ξ.comp pull)
  refine ⟨e.symm y, ?_⟩
  ext φ
  have hpull : pull (φ.comp eSymmCLM) = φ := by
    ext x
    change φ (e.symm (e x)) = φ x
    simp
  have hy_eval :
      (NormedSpace.inclusionInDoubleDual ℝ F y) (φ.comp eSymmCLM) =
        (ξ.comp pull) (φ.comp eSymmCLM) :=
    congrArg (fun G => G (φ.comp eSymmCLM)) hy
  rw [ContinuousLinearMap.comp_apply, hpull] at hy_eval
  exact hy_eval

private noncomputable def c0ToLpInfty :
    ZeroAtInftyContinuousMap ℕ ℝ →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) ∞ where
  toFun x := (lpBCFₗᵢ ℝ ℝ).symm x.toBCF
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl
  norm_map' x := by simp

private lemma not_reflexive_lp_infty :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ => ℝ) ∞)) := by
  intro hinf
  let S : Submodule ℝ (lp (fun _ : ℕ => ℝ) ∞) := LinearMap.range c0ToLpInfty.toLinearMap
  have hS_closed : IsClosed (S : Set (lp (fun _ : ℕ => ℝ) ∞)) := by
    have hcomp : IsComplete (Set.range c0ToLpInfty) :=
      c0ToLpInfty.isometry.isUniformInducing.isComplete_range
    exact hcomp.isClosed
  have hS_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) :=
    AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed hinf S hS_closed
  exact not_reflexive_c0 (reflexive_of_linearIsometryEquiv c0ToLpInfty.equivRange hS_refl)

private lemma not_reflexive_lp_one :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ => ℝ) 1)) := by
  classical
  intro hl1
  let e : ℕ → lp (fun _ : ℕ => ℝ) 1 := fun n => lp.single (E := fun _ : ℕ => ℝ) 1 n 1
  have he_bdd : Bornology.IsBounded (Set.range e) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [e]
  obtain ⟨x, φ, hφ, hweak⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hl1 he_bdd
  let A : Set ℕ := Set.range (fun k : ℕ => φ (2 * k))
  let c : ℕ → ℝ := fun n => if n ∈ A then 1 else 0
  have hc_le : ∀ n, ‖c n‖ ≤ 1 := by
    intro n
    dsimp [c]
    split_ifs <;> simp
  have hc_summable : ∀ u : lp (fun _ : ℕ => ℝ) 1, Summable (fun n => c n * u n) := by
    intro u
    refine Summable.of_norm_bounded (summable_norm_lp_one u) fun n => ?_
    rw [norm_mul]
    calc
      ‖c n‖ * ‖u n‖ ≤ 1 * ‖u n‖ := mul_le_mul_of_nonneg_right (hc_le n) (norm_nonneg _)
      _ = ‖u n‖ := one_mul _
  let f : StrongDual ℝ (lp (fun _ : ℕ => ℝ) 1) :=
    LinearMap.mkContinuous
      { toFun := fun u => ∑' n, c n * u n
        map_add' := fun u v => by
          simp_rw [lp.coeFn_add, Pi.add_apply, mul_add]
          exact (hc_summable u).tsum_add (hc_summable v)
        map_smul' := fun r u => by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          simp_rw [← mul_assoc, mul_comm (c _) r, mul_assoc]
          exact (hc_summable u).tsum_const_smul r }
      1
      (fun u => by
        rw [one_mul, ← tsum_norm_lp_one]
        calc
          ‖∑' n, c n * u n‖ ≤ ∑' n, ‖c n * u n‖ :=
            norm_tsum_le_tsum_norm (hc_summable u).norm
          _ ≤ ∑' n, ‖u n‖ :=
            Summable.tsum_le_tsum
              (fun n => by
                rw [norm_mul]
                simpa using mul_le_mul_of_nonneg_right (hc_le n) (norm_nonneg (u n)))
              (hc_summable u).norm (summable_norm_lp_one u))
  have hf_e : ∀ m : ℕ, f (e m) = c m := by
    intro m
    change (∑' n, c n * e m n) = c m
    rw [tsum_eq_single m]
    · simp [e]
    · intro n hnm
      rw [lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 m 1 hnm, mul_zero]
  have hf_even : ∀ k : ℕ, f (e (φ (2 * k))) = 1 := by
    intro k
    rw [hf_e]
    have hmem : φ (2 * k) ∈ A := ⟨k, rfl⟩
    simp [c, hmem]
  have hf_odd : ∀ k : ℕ, f (e (φ (2 * k + 1))) = 0 := by
    intro k
    rw [hf_e]
    have hnot : φ (2 * k + 1) ∉ A := by
      rintro ⟨j, hj⟩
      have heq : 2 * j = 2 * k + 1 := hφ.injective hj
      omega
    simp [c, hnot]
  have ht_even_atTop : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have ht_odd_atTop : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hlim1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (f x)) := by
    have ht := (hweak f).comp ht_even_atTop
    simpa only [Function.comp_def, hf_even] using ht
  have hlim0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (f x)) := by
    have ht := (hweak f).comp ht_odd_atTop
    simpa only [Function.comp_def, hf_odd] using ht
  have h1 : f x = 1 := tendsto_nhds_unique hlim1 tendsto_const_nhds
  have h0 : f x = 0 := tendsto_nhds_unique hlim0 tendsto_const_nhds
  linarith

/-- **Brezis, Proposition 11.21.** None of the endpoint real sequence spaces `ℓ¹`, `ℓ^∞`, or `c₀`
is reflexive. -/
theorem endpoint_sequence_spaces_not_reflexive :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ => ℝ) 1)) ∧
      ¬ Function.Surjective
          (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ => ℝ) ∞)) ∧
      ¬ Function.Surjective
          (NormedSpace.inclusionInDoubleDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) :=
  ⟨not_reflexive_lp_one, not_reflexive_lp_infty, not_reflexive_c0⟩

end AnalysisBase.Lp
