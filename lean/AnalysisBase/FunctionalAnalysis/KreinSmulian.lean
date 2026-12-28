/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weak–strong continuity of linear operators and the Banach–Dieudonné–Krein–Šmulian theorem

This file proves two results from Chapter 3 of Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*:

* `AnalysisBase.FunctionalAnalysis.weak_strong_continuity_linear` (Theorem 3.10): a linear map
  between real Banach spaces is strongly continuous if and only if it is weakly continuous.
* `AnalysisBase.FunctionalAnalysis.banach_dieudonne_krein_smulian` (Theorem 3.33): a convex subset
  of the dual of a real Banach space is weak-* closed if and only if its intersection with every
  closed ball centered at the origin (for all real radii, or equivalently all natural-number radii)
  is weak-* closed.
-/

open Filter Topology
open scoped BigOperators NNReal ENNReal

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis Theorem 3.10**: A linear operator between real Banach spaces is continuous in the
strong topologies if and only if it is continuous in the weak topologies. -/
theorem weak_strong_continuity_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →ₗ[ℝ] F) :
    Continuous T ↔
      Continuous (fun x : WeakSpace ℝ E => toWeakSpace ℝ F (T ((toWeakSpace ℝ E).symm x))) := by
  constructor
  · intro hT
    let Tclm : E →L[ℝ] F := { T with cont := hT }
    exact (WeakSpace.map Tclm).continuous
  · intro hTw
    refine T.continuous_of_seq_closed_graph fun u x y hu hTu => ?_
    have hu_weak : Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
      ((toWeakSpaceCLM ℝ E).continuous.tendsto x).comp hu
    have hTu_weak₁ :
        Tendsto (fun n => toWeakSpace ℝ F (T (u n))) atTop (𝓝 (toWeakSpace ℝ F (T x))) := by
      simpa [Function.comp_def] using (hTw.tendsto (toWeakSpace ℝ E x)).comp hu_weak
    have hTu_weak₂ :
        Tendsto (fun n => toWeakSpace ℝ F (T (u n))) atTop (𝓝 (toWeakSpace ℝ F y)) :=
      ((toWeakSpaceCLM ℝ F).continuous.tendsto y).comp hTu
    exact (toWeakSpace ℝ F).injective (tendsto_nhds_unique hTu_weak₂ hTu_weak₁)

/-! ### Auxiliary construction in `ℓ^∞(I)` for the Banach–Dieudonné–Krein–Šmulian theorem -/

private abbrev linfty (I : Type*) := lp (fun _ : I => ℝ) ⊤

private noncomputable def linftySingle {I : Type*} [DecidableEq I] (i : I) : linfty I :=
  lp.single (E := fun _ : I => ℝ) ⊤ i (1 : ℝ)

private lemma linftySingle_apply_self {I : Type*} [DecidableEq I] (i : I) :
    linftySingle i i = 1 :=
  lp.single_apply_self (E := fun _ : I => ℝ) ⊤ i (1 : ℝ)

private lemma linftySingle_apply_ne {I : Type*} [DecidableEq I] (i : I) {j : I} (hij : j ≠ i) :
    linftySingle i j = 0 :=
  lp.single_apply_ne (E := fun _ : I => ℝ) ⊤ i (1 : ℝ) hij

private lemma linfty_sum_smul_single_apply {I : Type*} [DecidableEq I] (s : Finset I)
    (c : I → ℝ) (j : I) :
    ((∑ i ∈ s, c i • linftySingle i : linfty I) : I → ℝ) j = if j ∈ s then c j else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hjs : j ∈ s
  · rw [ite_eq_left hjs, Finset.sum_eq_single j]
    · rw [linftySingle_apply_self, mul_one]
    · intro i _ hij
      rw [linftySingle_apply_ne i hij.symm, mul_zero]
    · intro hjns
      exact (hjns hjs).elim
  · rw [ite_eq_right hjs]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : j ≠ i := fun h => hjs (h ▸ hi)
    rw [linftySingle_apply_ne i hij, mul_zero]

private lemma linfty_hasSum_single_of_tendsto_cofinite {I : Type*} [DecidableEq I] (ξ : linfty I)
    (hξ : Tendsto (fun i : I => ξ i) cofinite (𝓝 0)) :
    HasSum (fun i : I => (ξ i) • linftySingle i) ξ := by
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hfin : {i : I | ε / 2 < |ξ i|}.Finite := by
    have hmem : Metric.closedBall (0 : ℝ) (ε / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.closedBall_mem_nhds 0 hε2
    have hev := hξ.eventually hmem
    rw [eventually_cofinite] at hev
    refine hev.subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs, not_le] at hi ⊢
    exact hi
  refine ⟨hfin.toFinset, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(∑ i ∈ s, (ξ i) • linftySingle i) - ξ‖ ≤ ε / 2 := by
    refine lp.norm_le_of_forall_le hε2.le fun j => ?_
    rw [lp.coeFn_sub, Pi.sub_apply, linfty_sum_smul_single_apply]
    by_cases hjs : j ∈ s
    · simp [hjs, hε2.le]
    · have hjnot : j ∉ hfin.toFinset := fun hj => hjs (hs hj)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hjnot
      simpa [hjs] using hjnot
  exact hle.trans_lt (half_lt_self hε)

private lemma linfty_dual_summable {I : Type*} [DecidableEq I]
    (Φ : StrongDual ℝ (linfty I)) :
    Summable (fun i : I => |Φ (linftySingle i)|) := by
  refine summable_of_sum_le (fun i => abs_nonneg _) (c := ‖Φ‖) fun s => ?_
  let sgn : ℝ → ℝ := fun r => if 0 ≤ r then 1 else -1
  let v : linfty I := ∑ i ∈ s, sgn (Φ (linftySingle i)) • linftySingle i
  have hΦv : Φ v = ∑ i ∈ s, |Φ (linftySingle i)| := by
    simp only [v, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [sgn]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  have hv_norm : ‖v‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun j => ?_
    dsimp [v]
    rw [linfty_sum_smul_single_apply]
    split_ifs with hjs
    · dsimp [sgn]
      split_ifs <;> norm_num
    · simp
  calc ∑ i ∈ s, |Φ (linftySingle i)|
      = Φ v := hΦv.symm
    _ ≤ ‖Φ v‖ := le_abs_self _
    _ ≤ ‖Φ‖ * ‖v‖ := Φ.le_opNorm v
    _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg Φ)
    _ = ‖Φ‖ := mul_one _

private lemma exists_vector_of_c0_cover {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : Set (StrongDual ℝ E)} (hC : Convex ℝ C)
    (x : I → E) (M : ℝ) (hx_bdd : ∀ i : I, ‖x i‖ ≤ M)
    (hx_tendsto : Tendsto x cofinite (𝓝 0))
    (hcover : ∀ f ∈ C, ∃ i : I, 1 < f (x i)) :
    ∃ z : E, ∀ f ∈ C, 1 ≤ f z := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · exact ⟨0, by simp⟩
  have hf_mem_lp : ∀ f : StrongDual ℝ E, Memℓp (fun i : I => f (x i)) ⊤ := by
    intro f
    refine memℓp_infty ⟨‖f‖ * M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (f.le_opNorm (x i)).trans (mul_le_mul_of_nonneg_left (hx_bdd i) (norm_nonneg f))
  let T : StrongDual ℝ E →ₗ[ℝ] linfty I :=
    { toFun := fun f => ⟨fun i : I => f (x i), hf_mem_lp f⟩
      map_add' := fun f g => by ext i; rfl
      map_smul' := fun c f => by ext i; rfl }
  have hTf_tendsto : ∀ f : StrongDual ℝ E, Tendsto (fun i : I => (T f) i) cofinite (𝓝 0) := by
    intro f
    simpa [T, Function.comp_def] using (f.continuous.tendsto 0).comp hx_tendsto
  have hdisj : Disjoint (Metric.ball (0 : linfty I) 1) (T '' C) := by
    rw [Set.disjoint_left]
    rintro _ hball ⟨f, hfC, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hball
    obtain ⟨i, hi⟩ := hcover f hfC
    have hi_le : |f (x i)| ≤ ‖T f‖ := by
      simpa [T] using lp.norm_apply_le_norm ENNReal.top_ne_zero (T f) i
    have : (1 : ℝ) < ‖T f‖ := hi.trans_le ((le_abs_self _).trans hi_le)
    linarith
  obtain ⟨Φ, α, hΦ_ball, hΦ_C⟩ :=
    geometric_hahn_banach_open (convex_ball (0 : linfty I) 1) Metric.isOpen_ball
      (hC.linear_image T) hdisj
  have hα_pos : 0 < α := by
    simpa using hΦ_ball 0 (Metric.mem_ball_self zero_lt_one)
  let θ : I → ℝ := fun i => Φ (linftySingle i)
  have hθ_sum : Summable (fun i : I => |θ i|) := linfty_dual_summable Φ
  have hθx_sum : Summable (fun i : I => θ i • x i) := by
    refine Summable.of_norm_bounded (hθ_sum.mul_right M) fun i => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hx_bdd i) (abs_nonneg (θ i))
  let z : E := ∑' i : I, θ i • x i
  have hfz : ∀ f : StrongDual ℝ E, f z = Φ (T f) := by
    intro f
    have h1 : HasSum (fun i : I => θ i * f (x i)) (f z) := by
      simpa [z, smul_eq_mul] using hθx_sum.hasSum.mapL f
    have h2 : HasSum (fun i : I => f (x i) * θ i) (Φ (T f)) := by
      simpa [θ, T, smul_eq_mul] using
        (linfty_hasSum_single_of_tendsto_cofinite (T f) (hTf_tendsto f)).mapL Φ
    have h2' : HasSum (fun i : I => θ i * f (x i)) (Φ (T f)) := by
      simpa [mul_comm] using h2
    exact h1.unique h2'
  refine ⟨α⁻¹ • z, fun f hfC => ?_⟩
  rw [map_smul, smul_eq_mul, hfz f]
  have hα_le : α ≤ Φ (T f) := hΦ_C (T f) ⟨f, hfC, rfl⟩
  rw [inv_mul_eq_div, one_le_div hα_pos]
  exact hα_le

/-! ### Finite-subfamily induction step for bounded slices -/

private lemma norm_le_of_forall_closedBall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) {r : ℝ} (hr : 0 < r)
    (hf : ∀ x : E, ‖x‖ ≤ r⁻¹ → f x ≤ 1) : ‖f‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound f hr.le fun x => ?_
  rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
  · simp [norm_eq_zero.mp hx0]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let c : ℝ := (r * ‖x‖)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (mul_pos hr hx_pos)
    have hcx_norm : ‖c • x‖ ≤ r⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp [c]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    have h1 : f (c • x) ≤ 1 := hf (c • x) hcx_norm
    have h2 : f (-(c • x)) ≤ 1 := by
      refine hf (-(c • x)) ?_
      simpa using hcx_norm
    rw [map_smul, smul_eq_mul] at h1
    rw [map_neg, map_smul, smul_eq_mul] at h2
    have habs : c * |f x| ≤ 1 := by
      rw [← abs_of_pos hc_pos, ← abs_mul, abs_le]
      exact ⟨by linarith, h1⟩
    have := (le_inv_mul_iff₀ hc_pos).mpr habs
    simpa [c, mul_one] using this

private lemma exists_finset_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {C : Set (StrongDual ℝ E)}
    (r₁ r₂ : ℝ) (hr₁ : 0 < r₁)
    (hC₂ : IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 r₂)))
    (S : Finset E)
    (hS : ∀ f ∈ C ∩ Metric.closedBall 0 r₁, ∃ x ∈ S, 1 < f x) :
    ∃ A : Finset E, (∀ x ∈ A, ‖x‖ ≤ r₁⁻¹) ∧
      ∀ f ∈ C ∩ Metric.closedBall 0 r₂, ∃ x ∈ S ∪ A, 1 < f x := by
  let K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 r₂)
  have hK_compact : IsCompact K := by
    refine (WeakDual.isCompact_closedBall 0 r₂).of_isClosed_subset hC₂ ?_
    intro w hw
    exact hw.2
  let B : Set E := (S : Set E) ∪ Metric.closedBall 0 r₁⁻¹
  let F : B → Set (WeakDual ℝ E) := fun x => {w : WeakDual ℝ E | w x.1 ≤ 1}
  have hF_closed : ∀ x : B, IsClosed (F x) := fun x =>
    isClosed_le (WeakDual.eval_continuous x.1) continuous_const
  have h_disj : Disjoint K (⋂ x : B, F x) := by
    rw [Set.disjoint_left]
    rintro w hwK hwF
    rw [Set.mem_iInter] at hwF
    let f : StrongDual ℝ E := WeakDual.toStrongDual w
    have hfC : f ∈ C := hwK.1
    have hf_norm : ‖f‖ ≤ r₁ := by
      refine norm_le_of_forall_closedBall_le f hr₁ fun x hx => ?_
      have hxB : x ∈ B := Or.inr (by simpa [Metric.mem_closedBall] using hx)
      exact hwF ⟨x, hxB⟩
    have hf_mem₁ : f ∈ C ∩ Metric.closedBall 0 r₁ :=
      ⟨hfC, by simpa [Metric.mem_closedBall] using hf_norm⟩
    obtain ⟨x, hxS, hfx⟩ := hS f hf_mem₁
    have hxB : x ∈ B := Or.inl hxS
    have hfx_le : f x ≤ 1 := hwF ⟨x, hxB⟩
    linarith
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subfamily_closed F hF_closed h_disj
  let A : Finset E := (t.image Subtype.val).filter (fun x => ‖x‖ ≤ r₁⁻¹)
  refine ⟨A, fun x hx => (Finset.mem_filter.mp hx).2, fun f hf => ?_⟩
  have hwK : StrongDual.toWeakDual f ∈ K := hf
  have hnotI : StrongDual.toWeakDual f ∉ ⋂ x ∈ t, F x :=
    Set.disjoint_left.mp ht hwK
  rw [Set.mem_iInter₂] at hnotI
  push Not at hnotI
  obtain ⟨x, hxt, hfx⟩ := hnotI
  simp only [F, Set.mem_ofPred_eq, StrongDual.toWeakDual_apply, not_le] at hfx
  refine ⟨x.1, ?_, hfx⟩
  rw [Finset.mem_union]
  rcases x.2 with hxS | hxB
  · exact Or.inl hxS
  · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxt, ?_⟩)
    simpa [Metric.mem_closedBall] using hxB

private lemma exists_separating_of_zero_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {C : Set (StrongDual ℝ E)} (hC : Convex ℝ C)
    (h0 : (0 : StrongDual ℝ E) ∉ C)
    (hclosed : ∀ r : ℝ, IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 r))) :
    ∃ z : E, ∀ f ∈ C, 1 ≤ f z := by
  classical
  have hC1_norm_closed : IsClosed (C ∩ Metric.closedBall 0 1) :=
    (hclosed 1).preimage NormedSpace.Dual.toWeakDual_continuous
  have h0_notMem1 : (0 : StrongDual ℝ E) ∉ C ∩ Metric.closedBall 0 1 := fun h => h0 h.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC1_norm_closed.isOpen_compl 0 h0_notMem1
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hCδ_empty : ∀ f ∈ C ∩ Metric.closedBall 0 δ, False := by
    rintro f ⟨hfC, hfδ⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hfδ
    have hf1 : f ∈ C ∩ Metric.closedBall 0 1 := by
      refine ⟨hfC, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hfδ.trans (min_le_right _ _)
    have hf_ball : f ∈ Metric.ball (0 : StrongDual ℝ E) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hfδ.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    exact hball hf_ball hf1
  let r : ℕ → ℝ := fun k => δ + k
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k => add_pos_of_pos_of_nonneg hδ_pos (Nat.cast_nonneg k)
  let stepPack : ∀ k : ℕ,
      {S : Finset E // ∀ f ∈ C ∩ Metric.closedBall 0 (r k), ∃ x ∈ S, 1 < f x} :=
    fun k => Nat.recOn k ⟨∅, fun f hf => (hCδ_empty f (by simpa [r] using hf)).elim⟩
      (fun j Sj =>
        let hstep := exists_finset_step (r j) (r (j + 1)) (hr_pos j) (hclosed (r (j + 1)))
          Sj.1 Sj.2
        ⟨Sj.1 ∪ Classical.choose hstep, (Classical.choose_spec hstep).2⟩)
  let S : ℕ → Finset E := fun k => (stepPack k).1
  let A : ℕ → Finset E := fun k =>
    Classical.choose (exists_finset_step (r k) (r (k + 1)) (hr_pos k) (hclosed (r (k + 1)))
      (stepPack k).1 (stepPack k).2)
  have hS_cover : ∀ k : ℕ, ∀ f ∈ C ∩ Metric.closedBall 0 (r k), ∃ x ∈ S k, 1 < f x :=
    fun k => (stepPack k).2
  have hA_norm : ∀ (k : ℕ) (x : E), x ∈ A k → ‖x‖ ≤ (r k)⁻¹ := fun k =>
    (Classical.choose_spec (exists_finset_step (r k) (r (k + 1)) (hr_pos k) (hclosed (r (k + 1)))
      (stepPack k).1 (stepPack k).2)).1
  have hS_mem : ∀ (k : ℕ) (x : E), x ∈ S k → ∃ j < k, x ∈ A j := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp [S, stepPack] at hx
    | succ k ih =>
      intro x hx
      change x ∈ S k ∪ A k at hx
      rcases Finset.mem_union.mp hx with hxS | hxA
      · obtain ⟨j, hjk, hxj⟩ := ih x hxS
        exact ⟨j, Nat.lt_succ_of_lt hjk, hxj⟩
      · exact ⟨k, Nat.lt_succ_self k, hxA⟩
  let I := Σ k : ℕ, ↥(A k)
  let x : I → E := fun i => i.2.1
  have hx_bdd : ∀ i : I, ‖x i‖ ≤ δ⁻¹ := by
    rintro ⟨k, y, hy⟩
    refine (hA_norm k y hy).trans ?_
    exact inv_anti₀ hδ_pos (by simp [r, Nat.cast_nonneg])
  have hx_tendsto : Tendsto x cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    rw [eventually_cofinite]
    obtain ⟨K, hK⟩ := exists_nat_gt η⁻¹
    have hsub : {i : I | ¬ dist (x i) 0 < η} ⊆ ⋃ k ∈ Set.Iio K, Sigma.mk k '' Set.univ := by
      rintro ⟨k, y, hy⟩ hi
      simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hi
      simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨k, ?_, ⟨y, hy⟩, rfl⟩
      by_contra hKk
      rw [not_lt] at hKk
      have hrk_gt : η⁻¹ < r k := by
        calc η⁻¹ < K := hK
          _ ≤ k := Nat.cast_le.mpr hKk
          _ < δ + k := lt_add_of_pos_left _ hδ_pos
      have hrk_inv : (r k)⁻¹ < η := (inv_lt_comm₀ hη (hr_pos k)).mp hrk_gt
      have hnorm : ‖y‖ < η := (hA_norm k y hy).trans_lt hrk_inv
      exact not_lt_of_ge hi hnorm
    exact ((Set.finite_Iio K).biUnion fun k _ => (Set.toFinite Set.univ).image (Sigma.mk k)).subset
      hsub
  have hcover : ∀ f ∈ C, ∃ i : I, 1 < f (x i) := by
    intro f hfC
    obtain ⟨k, hk⟩ := exists_nat_ge ‖f‖
    have hf_mem : f ∈ C ∩ Metric.closedBall 0 (r k) := by
      refine ⟨hfC, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hk.trans (by simp [r, hδ_pos.le])
    obtain ⟨y, hyS, hfy⟩ := hS_cover k f hf_mem
    obtain ⟨j, _, hyA⟩ := hS_mem k y hyS
    exact ⟨⟨j, y, hyA⟩, hfy⟩
  exact exists_vector_of_c0_cover hC x δ⁻¹ hx_bdd hx_tendsto hcover

/-- **Brezis Theorem 3.33 (Banach–Dieudonné–Krein–Šmulian)**: Let `E` be a real Banach space and
let `C` be a convex subset of the dual space `StrongDual ℝ E`. Then `C` is closed in the weak-*
topology `σ(E⋆, E)` if and only if `C ∩ B(0, r)` is weak-* closed for every radius `r : ℝ`, and
if and only if `C ∩ B(0, n)` is weak-* closed for every natural number `n : ℕ`. -/
theorem banach_dieudonne_krein_smulian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C : Set (StrongDual ℝ E)} (hC : Convex ℝ C) :
    (IsClosed (WeakDual.toStrongDual ⁻¹' C) ↔
      ∀ r : ℝ, IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 r))) ∧
    (IsClosed (WeakDual.toStrongDual ⁻¹' C) ↔
      ∀ n : ℕ, IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 n))) := by
  have h_closed_of_nat :
      (∀ n : ℕ, IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 n))) →
        IsClosed (WeakDual.toStrongDual ⁻¹' C) := by
    intro hnat
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro w₀ hw₀
    let f₀ : StrongDual ℝ E := WeakDual.toStrongDual w₀
    have hf₀ : f₀ ∉ C := hw₀
    let C' : Set (StrongDual ℝ E) := (fun g => f₀ + g) ⁻¹' C
    have hC'_conv : Convex ℝ C' := hC.translate_preimage_right f₀
    have h0_notMem : (0 : StrongDual ℝ E) ∉ C' := by
      simp [C', hf₀]
    have hC'_closed :
        ∀ r : ℝ, IsClosed (WeakDual.toStrongDual ⁻¹' (C' ∩ Metric.closedBall 0 r)) := by
      intro r
      obtain ⟨n, hn⟩ := exists_nat_ge (r + ‖f₀‖)
      have hset :
          WeakDual.toStrongDual ⁻¹' (C' ∩ Metric.closedBall 0 r) =
            ((fun w : WeakDual ℝ E => w₀ + w) ⁻¹'
              (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 n))) ∩
              (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r) := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, C', Metric.mem_closedBall, dist_zero_right,
          map_add, f₀]
        constructor
        · rintro ⟨hwC, hwr⟩
          refine ⟨⟨hwC, ?_⟩, hwr⟩
          calc ‖WeakDual.toStrongDual w₀ + WeakDual.toStrongDual w‖
              ≤ ‖WeakDual.toStrongDual w₀‖ + ‖WeakDual.toStrongDual w‖ := norm_add_le _ _
            _ ≤ r + ‖WeakDual.toStrongDual w₀‖ := by linarith
            _ ≤ n := hn
        · rintro ⟨⟨hwC, _⟩, hwr⟩
          exact ⟨hwC, hwr⟩
      rw [hset]
      exact ((hnat n).preimage (continuous_const.add continuous_id)).inter
        (WeakDual.isClosed_closedBall 0 r)
    obtain ⟨z, hz⟩ := exists_separating_of_zero_notMem hC'_conv h0_notMem hC'_closed
    refine ⟨{w : WeakDual ℝ E | w z < f₀ z + 1}, ?_,
      isOpen_lt (WeakDual.eval_continuous z) continuous_const, ?_⟩
    · intro w hw hwC
      simp only [Set.mem_ofPred_eq] at hw
      have hmem : WeakDual.toStrongDual w - f₀ ∈ C' := by
        change f₀ + (WeakDual.toStrongDual w - f₀) ∈ C
        rw [add_sub_cancel]
        exact hwC
      have h1 := hz (WeakDual.toStrongDual w - f₀) hmem
      simp only [sub_apply, WeakDual.toStrongDual_apply] at h1
      linarith
    · simp only [Set.mem_ofPred_eq, f₀, WeakDual.toStrongDual_apply]
      linarith
  have h_all_of_closed :
      IsClosed (WeakDual.toStrongDual ⁻¹' C) →
        ∀ r : ℝ, IsClosed (WeakDual.toStrongDual ⁻¹' (C ∩ Metric.closedBall 0 r)) := by
    intro hclosed r
    rw [Set.preimage_inter]
    exact hclosed.inter (WeakDual.isClosed_closedBall 0 r)
  refine ⟨⟨h_all_of_closed, fun hall => h_closed_of_nat (fun n => hall n)⟩,
    ⟨fun hclosed n => h_all_of_closed hclosed n, h_closed_of_nat⟩⟩

end AnalysisBase.FunctionalAnalysis
