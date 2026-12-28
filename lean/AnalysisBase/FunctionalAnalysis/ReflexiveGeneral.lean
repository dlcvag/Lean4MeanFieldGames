/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.Reflexive

/-!
# The Milman–Pettis theorem and sequential Eberlein–Šmulian without separability

This module proves two fundamental reflexivity and weak-compactness theorems for general (not
necessarily separable) real Banach and normed spaces:

* `AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace` (**Milman–Pettis**): every
  uniformly convex real Banach space is reflexive (`Function.Surjective
  (NormedSpace.inclusionInDoubleDual ℝ X)`). The proof establishes finite-dimensional weak-*
  density of the closed unit ball (Helly's lemma / finite Goldstine) via geometric Hahn–Banach on
  finite coordinate projections, constructs a norm-attaining sequence of dual functionals and an
  approximating sequence in the unit ball of `X`, proves that uniform convexity forces this
  sequence to be Cauchy, and identifies the limit across all dual functionals by strict/uniform
  convexity.
* `AnalysisBase.FunctionalAnalysis.separableSpace_of_separableSpace_strongDual`: if the strong dual
  `StrongDual ℝ E` of a real normed space is separable, then `E` itself is separable (Brezis,
  Theorem 3.26).
* `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive` (**sequential
  Eberlein–Šmulian**): in any reflexive real normed space, every bounded sequence has a weakly
  convergent subsequence, proved by passing to the closed linear span of the sequence and reducing
  to `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto`.
-/

open Filter Topology
open scoped BigOperators

namespace AnalysisBase.FunctionalAnalysis

/-- Finite-set Goldstine (Helly's lemma): for any element `ξ` of the closed unit ball of the bidual
`StrongDual ℝ (StrongDual ℝ X)`, any finite family `F : Finset (StrongDual ℝ X)` of continuous
linear functionals, and any `η > 0`, there exists `x : X` with `‖x‖ ≤ 1` such that
`|f x - ξ f| < η` for all `f ∈ F`. -/
lemma finset_goldstine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ξ : StrongDual ℝ (StrongDual ℝ X)) (hξ : ‖ξ‖ ≤ 1)
    (F : Finset (StrongDual ℝ X)) {η : ℝ} (hη : 0 < η) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ ∀ f ∈ F, |f x - ξ f| < η := by
  classical
  let T : X → (F → ℝ) := fun x f => f.1 x
  let B : Set X := Metric.closedBall 0 1
  let K : Set (F → ℝ) := closure (T '' B)
  have hB_conv : Convex ℝ B := convex_closedBall 0 1
  have hT_lin : IsLinearMap ℝ T :=
    { map_add := fun x y => by ext f; exact map_add f.1 x y
      map_smul := fun c x => by ext f; exact map_smul f.1 c x }
  have hK_conv : Convex ℝ K := (hB_conv.is_linear_image hT_lin).closure
  have hK_closed : IsClosed K := isClosed_closure
  let y₀ : F → ℝ := fun f => ξ f.1
  have hy₀ : y₀ ∈ K := by
    by_contra hy₀K
    obtain ⟨Λ, u, hΛK, hΛy₀⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hy₀K
    have h0_mem : (0 : F → ℝ) ∈ K :=
      subset_closure ⟨0, Metric.mem_closedBall_self zero_le_one, by ext f; simp [T]⟩
    have hu_pos : 0 < u := by simpa using hΛK 0 h0_mem
    let c : F → ℝ := fun f => Λ (Pi.single f 1)
    have hΛ_eq : ∀ z : F → ℝ, Λ z = ∑ f : F, c f * z f := by
      intro z
      conv_lhs => rw [← Finset.univ_sum_single z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hsingle : Pi.single f (z f) = z f • Pi.single f (1 : ℝ) := by
        ext g
        by_cases hfg : g = f
        · subst hfg; simp
        · simp [hfg]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]
    let g : StrongDual ℝ X := ∑ f : F, c f • f.1
    have hΛT : ∀ x : X, Λ (T x) = g x := by
      intro x
      rw [hΛ_eq (T x)]
      simp [g, T, smul_eq_mul]
    have hΛy₀_eq : Λ y₀ = ξ g := by
      rw [hΛ_eq y₀]
      simp [g, y₀, map_sum, map_smul, smul_eq_mul]
    have hg_le : ‖g‖ ≤ u := by
      refine g.opNorm_le_bound hu_pos.le fun x => ?_
      by_cases hx0 : ‖x‖ = 0
      · rw [hx0, norm_eq_zero.mp hx0, map_zero, norm_zero, mul_zero]
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have hpos_mem : ‖x‖⁻¹ • x ∈ B := by
          simp [B, Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx0]
        have hneg_mem : -(‖x‖⁻¹ • x) ∈ B := by
          simp [B, Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx0]
        have h1 : g (‖x‖⁻¹ • x) < u := by
          rw [← hΛT]
          exact hΛK _ (subset_closure ⟨_, hpos_mem, rfl⟩)
        have h2 : g (-(‖x‖⁻¹ • x)) < u := by
          rw [← hΛT]
          exact hΛK _ (subset_closure ⟨_, hneg_mem, rfl⟩)
        rw [map_neg] at h2
        have habs : |g (‖x‖⁻¹ • x)| ≤ u := abs_le.mpr ⟨by linarith, h1.le⟩
        rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at habs
        rw [Real.norm_eq_abs, mul_comm u ‖x‖]
        exact (inv_mul_le_iff₀ hx_pos).mp habs
    have hξg : ξ g ≤ u := by
      calc
        ξ g ≤ |ξ g| := le_abs_self _
        _ = ‖ξ g‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ξ‖ * ‖g‖ := ξ.le_opNorm g
        _ ≤ 1 * u := mul_le_mul hξ hg_le (norm_nonneg g) zero_le_one
        _ = u := one_mul u
    linarith [hΛy₀, hΛy₀_eq, hξg]
  rcases Metric.mem_closure_iff.mp hy₀ η hη with ⟨z, ⟨x, hxB, rfl⟩, hdist⟩
  refine ⟨x, ?_, fun f hf => ?_⟩
  · simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
  · have hlt := (dist_pi_lt_iff hη).mp hdist ⟨f, hf⟩
    simpa [T, y₀, Real.dist_eq, abs_sub_comm] using hlt

/-- For any unit-norm element `ξ` of the bidual and any `n : ℕ`, there exists `f : StrongDual ℝ X`
with `‖f‖ ≤ 1` and `1 - 1 / (n + 1) < ξ f`. -/
private lemma exists_norm_le_one_and_one_sub_inv_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ξ : StrongDual ℝ (StrongDual ℝ X)) (hξ : ‖ξ‖ = 1) (n : ℕ) :
    ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ 1 - 1 / (n + 1 : ℝ) < ξ f := by
  have hn_pos : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  have hlt : 1 - 1 / (n + 1 : ℝ) < ‖ξ‖ := by
    rw [hξ]
    linarith [one_div_pos.mpr hn_pos]
  have hnonneg : 0 ≤ 1 - 1 / (n + 1 : ℝ) := by
    have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    linarith
  have hnot : ¬ ∀ f : StrongDual ℝ X, ‖ξ f‖ ≤ (1 - 1 / (n + 1 : ℝ)) * ‖f‖ := by
    intro hle
    have hbound := ξ.opNorm_le_bound hnonneg hle
    linarith
  rw [not_forall] at hnot
  obtain ⟨f₀, hf₀⟩ := hnot
  have hf₀' : (1 - 1 / (n + 1 : ℝ)) * ‖f₀‖ < ‖ξ f₀‖ := not_le.mp hf₀
  have hf₀_ne : ‖f₀‖ ≠ 0 := by
    intro h0
    rw [norm_eq_zero] at h0
    subst h0
    simp at hf₀'
  have hf₀_pos : 0 < ‖f₀‖ := lt_of_le_of_ne (norm_nonneg f₀) (Ne.symm hf₀_ne)
  let f₁ : StrongDual ℝ X := ‖f₀‖⁻¹ • f₀
  have hf₁_norm : ‖f₁‖ ≤ 1 := by
    simp [f₁, norm_smul, inv_mul_cancel₀ hf₀_ne]
  have hf₁_eval : 1 - 1 / (n + 1 : ℝ) < |ξ f₁| := by
    have : ‖ξ f₁‖ = ‖f₀‖⁻¹ * ‖ξ f₀‖ := by
      simp [f₁, map_smul]
    rw [← Real.norm_eq_abs, this]
    exact (lt_inv_mul_iff₀' hf₀_pos).mpr hf₀'
  by_cases hsign : 0 ≤ ξ f₁
  · refine ⟨f₁, hf₁_norm, ?_⟩
    rwa [abs_of_nonneg hsign] at hf₁_eval
  · refine ⟨-f₁, by simpa using hf₁_norm, ?_⟩
    rw [map_neg]
    rwa [abs_of_neg (not_le.mp hsign)] at hf₁_eval

/-- If `|a n - L| < 1 / (n + 1)` eventually, then `a n → L`. -/
lemma tendsto_of_eventually_abs_sub_lt_one_div {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, |a n - L| < 1 / (n + 1 : ℝ)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [eventually_atTop] at ha
  rcases ha with ⟨N₁, hN₁⟩
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn1 : N₁ ≤ n := le_of_max_le_left hn
  have hn2 : N₂ ≤ n := le_of_max_le_right hn
  have hpos : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  have h1 : 1 / (n + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ hpos, mul_comm]
    refine (div_lt_iff₀ hε).mp (hN₂.trans ?_)
    exact_mod_cast Nat.lt_succ_of_le hn2
  exact (hN₁ n hn1).trans h1

/-- Given a norm-attaining sequence `f : ℕ → StrongDual ℝ X` for `ξ` and an arbitrary functional
`g : StrongDual ℝ X`, finite Goldstine and uniform convexity produce a norm limit `x : X` in the
closed unit ball where `g` and every `f k` agree with `ξ`. -/
private lemma exists_norm_le_one_eval_eq_of_norm_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [UniformConvexSpace X]
    (ξ : StrongDual ℝ (StrongDual ℝ X))
    (f : ℕ → StrongDual ℝ X) (hf_norm : ∀ k, ‖f k‖ ≤ 1)
    (hf_eval : ∀ k : ℕ, 1 - 1 / (k + 1 : ℝ) < ξ (f k))
    (hx_ex : ∀ (F : Finset (StrongDual ℝ X)) (n : ℕ),
      ∃ x : X, ‖x‖ ≤ 1 ∧ ∀ h ∈ F, |h x - ξ h| < 1 / (n + 1 : ℝ))
    (g : StrongDual ℝ X) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ g x = ξ g ∧ ∀ k, f k x = ξ (f k) := by
  classical
  let F : ℕ → Finset (StrongDual ℝ X) :=
    fun n => insert g ((Finset.range (n + 1)).image f)
  choose x hx_norm hx_eval using fun n => hx_ex (F n) n
  have hfk_mem : ∀ {k n : ℕ}, k ≤ n → f k ∈ F n := by
    intro k n hkn
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), rfl⟩)
  have hfk_lower : ∀ {k n : ℕ}, k ≤ n → 1 - 2 / (k + 1 : ℝ) < f k (x n) := by
    intro k n hkn
    have h1 : |f k (x n) - ξ (f k)| < 1 / (n + 1 : ℝ) := hx_eval n (f k) (hfk_mem hkn)
    have h2 : 1 / (n + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos k)
        (by exact_mod_cast Nat.add_le_add_right hkn 1)
    have h3 : ξ (f k) - 1 / (n + 1 : ℝ) < f k (x n) := by linarith [(abs_lt.mp h1).1]
    have h4 := hf_eval k
    have h5 : (1 - 1 / (k + 1 : ℝ)) - 1 / (k + 1 : ℝ) = 1 - 2 / (k + 1 : ℝ) := by ring
    linarith
  have hsum_lower : ∀ {k m n : ℕ}, k ≤ m → k ≤ n → 2 - 4 / (k + 1 : ℝ) < ‖x m + x n‖ := by
    intro k m n hkm hkn
    have hm := hfk_lower hkm
    have hn := hfk_lower hkn
    have hring : (1 - 2 / (k + 1 : ℝ)) + (1 - 2 / (k + 1 : ℝ)) = 2 - 4 / (k + 1 : ℝ) := by ring
    have h1 : 2 - 4 / (k + 1 : ℝ) < f k (x m + x n) := by
      rw [map_add]
      linarith
    have h2 : f k (x m + x n) ≤ ‖x m + x n‖ := by
      calc
        f k (x m + x n) ≤ ‖f k (x m + x n)‖ := Real.le_norm_self _
        _ ≤ ‖f k‖ * ‖x m + x n‖ := (f k).le_opNorm (x m + x n)
        _ ≤ 1 * ‖x m + x n‖ := mul_le_mul_of_nonneg_right (hf_norm k) (norm_nonneg _)
        _ = ‖x m + x n‖ := one_mul _
    exact h1.trans_le h2
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_forall_closed_ball_dist_add_le_two_sub X hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
    have hN_delta : 4 / (N + 1 : ℝ) < δ := by
      have hpos : (0 : ℝ) < N + 1 := Nat.cast_add_one_pos N
      rw [div_lt_iff₀ hpos, mul_comm]
      refine (div_lt_iff₀ hδ_pos).mp (hN.trans ?_)
      exact_mod_cast Nat.lt_succ_self N
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    by_contra hge
    have hle : ‖x m + x n‖ ≤ 2 - δ :=
      hδ (hx_norm m) (hx_norm n) (not_lt.mp hge)
    have hgt : 2 - 4 / (N + 1 : ℝ) < ‖x m + x n‖ := hsum_lower hm hn
    linarith
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx₀_norm : ‖x₀‖ ≤ 1 :=
    le_of_tendsto ((continuous_norm.tendsto x₀).comp hx₀) (Eventually.of_forall hx_norm)
  have hg_eq : g x₀ = ξ g := by
    have h_lim1 : Tendsto (fun n => g (x n)) atTop (𝓝 (g x₀)) :=
      (g.continuous.tendsto x₀).comp hx₀
    have h_lim2 : Tendsto (fun n => g (x n)) atTop (𝓝 (ξ g)) := by
      refine tendsto_of_eventually_abs_sub_lt_one_div (Eventually.of_forall fun n => ?_)
      exact hx_eval n g (Finset.mem_insert_self g _)
    exact tendsto_nhds_unique h_lim1 h_lim2
  have hfk_eq : ∀ k, f k x₀ = ξ (f k) := by
    intro k
    have h_lim1 : Tendsto (fun n => f k (x n)) atTop (𝓝 (f k x₀)) :=
      ((f k).continuous.tendsto x₀).comp hx₀
    have h_lim2 : Tendsto (fun n => f k (x n)) atTop (𝓝 (ξ (f k))) := by
      refine tendsto_of_eventually_abs_sub_lt_one_div ?_
      rw [eventually_atTop]
      exact ⟨k, fun n hkn => hx_eval n (f k) (hfk_mem hkn)⟩
    exact tendsto_nhds_unique h_lim1 h_lim2
  exact ⟨x₀, hx₀_norm, hg_eq, hfk_eq⟩

/-- **Milman–Pettis.** A uniformly convex Banach space is reflexive. -/
theorem reflexive_of_uniformConvexSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  intro Φ
  by_cases hΦ : Φ = 0
  · exact ⟨0, by simp [hΦ]⟩
  · have hΦ0 : ‖Φ‖ ≠ 0 := norm_ne_zero_iff.mpr hΦ
    let ξ : StrongDual ℝ (StrongDual ℝ X) := ‖Φ‖⁻¹ • Φ
    have hξ_norm : ‖ξ‖ = 1 := by
      simp [ξ, norm_smul, inv_mul_cancel₀ hΦ0]
    choose f hf_norm hf_eval using fun n => exists_norm_le_one_and_one_sub_inv_lt ξ hξ_norm n
    have hx_ex : ∀ (F : Finset (StrongDual ℝ X)) (n : ℕ),
        ∃ x : X, ‖x‖ ≤ 1 ∧ ∀ h ∈ F, |h x - ξ h| < 1 / (n + 1 : ℝ) :=
      fun F n => finset_goldstine ξ hξ_norm.le F (one_div_pos.mpr (Nat.cast_add_one_pos n))
    obtain ⟨x₀, hx₀_norm, -, hfk_x₀⟩ :=
      exists_norm_le_one_eval_eq_of_norm_eq_one ξ f hf_norm hf_eval hx_ex 0
    have hx₀_all : ∀ g : StrongDual ℝ X, g x₀ = ξ g := by
      intro g
      obtain ⟨xg, hxg_norm, hg_xg, hfk_xg⟩ :=
        exists_norm_le_one_eval_eq_of_norm_eq_one ξ f hf_norm hf_eval hx_ex g
      have h_eq : x₀ = xg := by
        by_contra hne
        have hpos_diff : 0 < ‖x₀ - xg‖ := norm_sub_pos_iff.mpr hne
        obtain ⟨δ, hδ_pos, hδ⟩ := exists_forall_closed_ball_dist_add_le_two_sub X hpos_diff
        have hle : ‖x₀ + xg‖ ≤ 2 - δ := hδ hx₀_norm hxg_norm le_rfl
        obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
        have hk_delta : 2 / (k + 1 : ℝ) < δ := by
          have hk_pos : (0 : ℝ) < k + 1 := Nat.cast_add_one_pos k
          rw [div_lt_iff₀ hk_pos, mul_comm]
          refine (div_lt_iff₀ hδ_pos).mp (hk.trans ?_)
          exact_mod_cast Nat.lt_succ_self k
        have hfk_sum : 2 - 2 / (k + 1 : ℝ) < f k (x₀ + xg) := by
          have h1 := hf_eval k
          have hring : 2 * (1 - 1 / (k + 1 : ℝ)) = 2 - 2 / (k + 1 : ℝ) := by ring
          rw [map_add, hfk_x₀ k, hfk_xg k]
          linarith
        have hfk_bound : f k (x₀ + xg) ≤ ‖x₀ + xg‖ := by
          calc
            f k (x₀ + xg) ≤ ‖f k (x₀ + xg)‖ := Real.le_norm_self _
            _ ≤ ‖f k‖ * ‖x₀ + xg‖ := (f k).le_opNorm (x₀ + xg)
            _ ≤ 1 * ‖x₀ + xg‖ := mul_le_mul_of_nonneg_right (hf_norm k) (norm_nonneg _)
            _ = ‖x₀ + xg‖ := one_mul _
        linarith
      rw [h_eq, hg_xg]
    refine ⟨‖Φ‖ • x₀, ?_⟩
    apply ContinuousLinearMap.ext
    intro g
    change g (‖Φ‖ • x₀) = Φ g
    rw [map_smul, smul_eq_mul, hx₀_all g]
    simp [ξ, smul_eq_mul, mul_inv_cancel_left₀ hΦ0]

private lemma exists_norm_le_one_half_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ (1 / 2 : ℝ) * ‖f‖ ≤ ‖f x‖ := by
  by_cases hf : ‖f‖ = 0
  · refine ⟨0, by simp, by simp [hf]⟩
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    have hnot : ¬ ∀ y : E, ‖f y‖ ≤ (1 / 2 * ‖f‖) * ‖y‖ := by
      intro hle
      have hbound := f.opNorm_le_bound (by positivity) hle
      linarith
    rw [not_forall] at hnot
    obtain ⟨y, hy⟩ := hnot
    have hy' : (1 / 2 * ‖f‖) * ‖y‖ < ‖f y‖ := not_le.mp hy
    have hy_ne : ‖y‖ ≠ 0 := by
      intro hy0
      rw [norm_eq_zero] at hy0
      subst hy0
      simp at hy'
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy_ne)
    refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hy_ne]
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact (le_inv_mul_iff₀' hy_pos).mpr hy'.le

/-- If the strong dual `StrongDual ℝ E` of a real normed space is separable, then `E` is separable
(Brezis, Theorem 3.26). -/
theorem separableSpace_of_separableSpace_strongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace E := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  choose x hx_norm hx_eval using fun n => exists_norm_le_one_half_norm_le (d n)
  let K : Submodule ℝ E := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hK_sep : TopologicalSpace.IsSeparable (K : Set E) :=
    ((Set.countable_range x).isSeparable.span (R := ℝ)).closure
  have hK_top : (K : Set E) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    by_contra hyK
    obtain ⟨f, u, hfK, hfy⟩ := geometric_hahn_banach_closed_point K.convex
      (Submodule.isClosed_topologicalClosure _) hyK
    have hu_pos : 0 < u := by simpa using hfK 0 K.zero_mem
    have hf_zero : ∀ z ∈ K, f z = 0 := by
      intro z hz
      by_contra hfz
      have hmem : (u / f z) • z ∈ K := K.smul_mem (u / f z) hz
      have hlt := hfK _ hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hfz] at hlt
      exact lt_irrefl u hlt
    have hfx_zero : ∀ n, f (x n) = 0 := fun n =>
      hf_zero (x n) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have hf_pos : 0 < ‖f‖ := by
      rw [norm_pos_iff]
      intro hf0
      simp only [hf0, zero_apply] at hfy
      linarith
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hd f) (‖f‖ / 4) (by positivity)
    rw [dist_eq_norm] at hn
    have h1 : (1 / 2 : ℝ) * ‖d n‖ ≤ ‖f - d n‖ := by
      calc
        (1 / 2 : ℝ) * ‖d n‖ ≤ ‖d n (x n)‖ := hx_eval n
        _ = ‖(d n - f) (x n)‖ := by simp [hfx_zero n]
        _ ≤ ‖d n - f‖ * ‖x n‖ := (d n - f).le_opNorm (x n)
        _ ≤ ‖d n - f‖ * 1 := mul_le_mul_of_nonneg_left (hx_norm n) (norm_nonneg _)
        _ = ‖f - d n‖ := by rw [mul_one, norm_sub_rev]
    have h2 : ‖f‖ ≤ ‖d n‖ + ‖f - d n‖ := norm_le_insert' f (d n)
    linarith
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hK_top]
  exact hK_sep

/-- **Eberlein–Šmulian, sequential form.** In a reflexive space, every bounded sequence has a weakly
convergent subsequence. No separability is assumed. -/
theorem exists_subseq_weakly_tendsto_of_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  let M : Submodule ℝ X := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have hM_closed : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
  have hM_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ M) :=
    reflexive_of_isClosed hX M hM_closed
  have : TopologicalSpace.SeparableSpace M :=
    ((Set.countable_range u).isSeparable.span (R := ℝ)).closure.separableSpace
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ M)) :=
    hM_refl.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual ℝ M).continuous
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ M) :=
    separableSpace_of_separableSpace_strongDual (E := StrongDual ℝ M)
  let uM : ℕ → M := fun n =>
    ⟨u n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  have huM : Bornology.IsBounded (Set.range uM) := by
    rw [Metric.isBounded_range_iff] at hu ⊢
    rcases hu with ⟨C, hC⟩
    exact ⟨C, fun m n => hC m n⟩
  obtain ⟨xM, φ, hφ, hxM⟩ := exists_subseq_weakly_tendsto hM_refl huM
  refine ⟨xM, φ, hφ, fun f => ?_⟩
  simpa using hxM (f.comp M.subtypeL)

theorem weak_subsequence_diagonal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (v : ℕ → ℕ → X)
    (hv : ∀ k (σ : ℕ → ℕ), StrictMono σ →
      ∃ (y : X) (τ : ℕ → ℕ), StrictMono τ ∧
        ∀ f : StrongDual ℝ X,
          Tendsto (fun n => f (v k (σ (τ n)))) atTop (𝓝 (f y))) :
    ∃ (φ : ℕ → ℕ) (y : ℕ → X), StrictMono φ ∧
      ∀ k (f : StrongDual ℝ X),
        Tendsto (fun n => f (v k (φ n))) atTop (𝓝 (f (y k))) := by
  classical
  let S := {σ : ℕ → ℕ // StrictMono σ}
  have hchoose (k : ℕ) (s : S) := hv k s.val s.property
  choose y τ hτ hy using hchoose
  let stage : ℕ → S := fun n => Nat.rec ⟨id, strictMono_id⟩
    (fun k s => ⟨s.val ∘ τ k s, s.property.comp (hτ k s)⟩) n
  have hstage (k n : ℕ) :
      (stage (k + 1)).val n = (stage k).val (τ k (stage k) n) := rfl
  have hfactor (k j : ℕ) (hkj : k ≤ j) :
      ∀ n, ∃ i, n ≤ i ∧ (stage j).val n = (stage k).val i := by
    induction j, hkj using Nat.le_induction with
    | base => exact fun n => ⟨n, le_rfl, rfl⟩
    | succ j hkj ih =>
      intro n
      obtain ⟨i, hi, heq⟩ := ih (τ j (stage j) n)
      exact ⟨i, (hτ j (stage j)).id_le n |>.trans hi, (hstage j n).trans heq⟩
  let φ : ℕ → ℕ := fun n => (stage n).val n
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (stage n).val n < (stage (n + 1)).val (n + 1)
    rw [hstage]
    exact (stage n).property
      ((Nat.lt_succ_self n).trans_le ((hτ n (stage n)).id_le _))
  refine ⟨φ, fun k => y k (stage k), hφ, ?_⟩
  intro k f
  have hex (n : ℕ) : ∃ i, n ≤ i ∧
      (stage (n + (k + 1))).val (n + (k + 1)) = (stage (k + 1)).val i := by
    obtain ⟨i, hi, heq⟩ := hfactor (k + 1) (n + (k + 1)) (by omega) (n + (k + 1))
    exact ⟨i, (by omega), heq⟩
  choose θ hθ hθeq using hex
  have hθt : Tendsto θ atTop atTop := tendsto_atTop_mono hθ tendsto_id
  have ht := (hy k (stage k) f).comp hθt
  have ht' : Tendsto (fun n => f (v k (φ (n + (k + 1))))) atTop
      (𝓝 (f (y k (stage k)))) := by
    simpa only [Function.comp_def, ← hstage, ← hθeq, φ] using ht
  exact (tendsto_add_atTop_iff_nat (k + 1)).mp ht'

theorem exists_weak_subsequence_of_approximations {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : ℕ → X) (v : ℕ → ℕ → X) (δ : ℕ → ℝ)
    (hδnonneg : ∀ k, 0 ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ k n, ‖u n - v k n‖ ≤ δ k)
    (hv : ∀ k (σ : ℕ → ℕ), StrictMono σ →
      ∃ (y : X) (τ : ℕ → ℕ), StrictMono τ ∧
        ∀ f : StrongDual ℝ X,
          Tendsto (fun n => f (v k (σ (τ n)))) atTop (𝓝 (f y))) :
    ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  obtain ⟨φ, y, hφ, hy⟩ := weak_subsequence_diagonal v hv
  have hnorm (k l : ℕ) : ‖y k - y l‖ ≤ δ k + δ l := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) _ (add_nonneg (hδnonneg k) (hδnonneg l))
    intro f
    have ht := ((hy k f).sub (hy l f)).norm
    rw [← map_sub] at ht
    apply le_of_tendsto ht
    filter_upwards [] with n
    calc
      ‖f (v k (φ n)) - f (v l (φ n))‖ = ‖f (v k (φ n) - v l (φ n))‖ := by rw [map_sub]
      _ ≤ ‖f‖ * ‖v k (φ n) - v l (φ n)‖ := f.le_opNorm _
      _ ≤ ‖f‖ * (δ k + δ l) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc
          ‖v k (φ n) - v l (φ n)‖ ≤
              ‖v k (φ n) - u (φ n)‖ + ‖u (φ n) - v l (φ n)‖ := by
                simpa only [dist_eq_norm] using
                  dist_triangle (v k (φ n)) (u (φ n)) (v l (φ n))
          _ ≤ δ k + δ l := by rw [norm_sub_rev]; exact add_le_add (herr k _) (herr l _)
      _ = (δ k + δ l) * ‖f‖ := mul_comm _ _
  have hcy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hnorm m n).trans_lt (by linarith [hN m hm, hN n hn])
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcy
  refine ⟨x, φ, hφ, ?_⟩
  intro f
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he : Tendsto (fun k => ‖f‖ * δ k + dist (f (y k)) (f x)) atTop (𝓝 0) := by
    have h1 := hδ.const_mul ‖f‖
    have h2 := (f.continuous.tendsto x |>.comp hx).dist (tendsto_const_nhds (x := f x))
    simpa using h1.add h2
  obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hy k f) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  calc
    dist (f (u (φ n))) (f x) ≤
        dist (f (u (φ n))) (f (v k (φ n))) +
          dist (f (v k (φ n))) (f (y k)) + dist (f (y k)) (f x) :=
      (dist_triangle (f (u (φ n))) (f (y k)) (f x)).trans
        (add_le_add (dist_triangle (f (u (φ n))) (f (v k (φ n))) (f (y k))) le_rfl)
    _ ≤ ‖f‖ * δ k + dist (f (v k (φ n))) (f (y k)) +
        dist (f (y k)) (f x) := by
      gcongr
      rw [dist_eq_norm, ← map_sub]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (herr k _) (norm_nonneg _))
    _ < ε := by linarith [hN n hn]

end AnalysisBase.FunctionalAnalysis
