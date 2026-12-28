/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.Uzawa
import AnalysisBase.Convex.MinimaxCoercive
import AnalysisBase.Convex.SaddlePoints
import AnalysisBase.Convex.EkelandTemamBasics
import AnalysisBase.FunctionalAnalysis.HilbertProjection

/-!
# Saddle Point Existence and Unconditional Convergence of Uzawa's Algorithm

This module completes the formalization of Chapter VII, Section 1.1 of Ekeland and Témam,
*Convex Analysis and Variational Problems* (1999, pp. 186–189):

1. **Lemma VII.1.2 (p. 188):** under hypotheses `(1.1)`, `(1.2)`, and `(1.4)`–`(1.9)` (with the
   corrected Lipschitz exponent `‖u - v‖` in `(1.9)`), the Lagrangian `L(u, p) = J u + ⟪p, Φ u⟫`
   possesses at least one saddle point `(u_bar, p_bar)` on `A × B`, its first component `u_bar` is
   uniquely determined, and `u_bar` solves the primal minimax problem
   `inf_{u ∈ A} sup_{p ∈ B} L(u, p)`.
2. **Proposition VII.1.1 (p. 189), unconditional:** combining Lemma VII.1.2 with
   `AnalysisBase.Convex.uzawa_tendsto` removes the saddle-point hypothesis and yields strong
   convergence `u n → u_bar` to the unique saddle-point primal component / solution of `(1.3)`.
3. **Construction of iterates:** under the same hypotheses, for any starting point `p₀ ∈ B`, the
   minimization subproblem `(1.20)` and metric projection `(1.21)` are solvable at every step,
   producing Uzawa iterates `(u, p)` that converge strongly to `u_bar`.

## Main results

* `AnalysisBase.Convex.uzawa_exists_saddlePoint`: Lemma VII.1.2 (p. 188).
* `AnalysisBase.Convex.uzawa_tendsto_unconditional`: unconditional Proposition VII.1.1 (p. 189).
* `AnalysisBase.Convex.exists_uzawa_iterates_tendsto`: existence and strong convergence of Uzawa's
  iterates from any `p₀ ∈ B` (p. 189).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-! ### Private helper lemmas -/

/-- Coercivity of `u ↦ J u + ⟪p, Φ u⟫` on `A` from the quadratic lower bound `(1.10)` and the
Lipschitz bound `(1.9)` (Ekeland–Témam, inequalities `(1.12)`–`(1.13)`, p. 188). -/
private theorem coercive_lagrangian_slice {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {A : Set V} {J : V → ℝ} {J' : V → StrongDual ℝ V} {Φ : V → Z}
    {α c : ℝ} (hα : 0 < α)
    (hquad : ∀ u ∈ A, ∀ v ∈ A, J v + J' v (u - v) + (α / 2) * ‖u - v‖ ^ 2 ≤ J u)
    (hΦ_lip : ∀ u ∈ A, ∀ v ∈ A, ‖Φ u - Φ v‖ ≤ c * ‖u - v‖)
    (p : Z) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < J u + ⟪p, Φ u⟫ := by
  intro M
  rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, fun _ hu => False.elim hu⟩
  · set K : ℝ := ‖J' u₀‖ + |c| * ‖p‖
    set C₀ : ℝ := J u₀ - ‖p‖ * ‖Φ u₀‖ - K ^ 2 / (2 * α)
    set s : ℝ := Real.sqrt ((2 / α) * (max (M - C₀) 0 + 1))
    set D : ℝ := K / α + s
    refine ⟨‖u₀‖ + max D 0, fun u hu hR => ?_⟩
    have hd_gt : max D 0 < ‖u - u₀‖ := by
      have htri : ‖u‖ - ‖u₀‖ ≤ ‖u - u₀‖ := norm_sub_norm_le u u₀
      linarith
    have hd_D : D < ‖u - u₀‖ := lt_of_le_of_lt (le_max_left D 0) hd_gt
    have hquad_u := hquad u hu u₀ hu₀
    have hdual_ge : -(‖J' u₀‖ * ‖u - u₀‖) ≤ J' u₀ (u - u₀) := by
      have habs : |J' u₀ (u - u₀)| ≤ ‖J' u₀‖ * ‖u - u₀‖ := by
        simpa [Real.norm_eq_abs] using (J' u₀).le_opNorm (u - u₀)
      linarith [(abs_le.mp habs).1]
    have hΦ_bound : ‖Φ u‖ ≤ ‖Φ u₀‖ + |c| * ‖u - u₀‖ := by
      have hlip := hΦ_lip u hu u₀ hu₀
      have hle_abs : c * ‖u - u₀‖ ≤ |c| * ‖u - u₀‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
      calc ‖Φ u‖ = ‖Φ u₀ + (Φ u - Φ u₀)‖ := by abel_nf
        _ ≤ ‖Φ u₀‖ + ‖Φ u - Φ u₀‖ := norm_add_le _ _
        _ ≤ ‖Φ u₀‖ + c * ‖u - u₀‖ := by linarith
        _ ≤ ‖Φ u₀‖ + |c| * ‖u - u₀‖ := by linarith
    have hinner_ge : -(‖p‖ * ‖Φ u₀‖) - (|c| * ‖p‖) * ‖u - u₀‖ ≤ ⟪p, Φ u⟫ := by
      have hcs : |⟪p, Φ u⟫| ≤ ‖p‖ * ‖Φ u‖ := abs_real_inner_le_norm p (Φ u)
      have hmul : ‖p‖ * ‖Φ u‖ ≤ ‖p‖ * (‖Φ u₀‖ + |c| * ‖u - u₀‖) :=
        mul_le_mul_of_nonneg_left hΦ_bound (norm_nonneg p)
      linarith [(abs_le.mp hcs).1]
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hshift_gt : s < ‖u - u₀‖ - K / α := by
      dsimp [D] at hd_D
      linarith
    have hshift_sq : s ^ 2 < (‖u - u₀‖ - K / α) ^ 2 := by
      refine sq_lt_sq.mpr ?_
      rwa [abs_of_nonneg hs_nonneg, abs_of_pos (lt_of_le_of_lt hs_nonneg hshift_gt)]
    have hs_sq : (α / 2) * s ^ 2 = max (M - C₀) 0 + 1 := by
      have harg_nonneg : 0 ≤ (2 / α) * (max (M - C₀) 0 + 1) :=
        mul_nonneg (div_nonneg zero_le_two hα.le) (by positivity)
      dsimp [s]
      rw [Real.sq_sqrt harg_nonneg]
      field_simp [hα.ne']
    have halg :
        J u₀ - ‖p‖ * ‖Φ u₀‖ - K * ‖u - u₀‖ + (α / 2) * ‖u - u₀‖ ^ 2 =
          C₀ + (α / 2) * (‖u - u₀‖ - K / α) ^ 2 := by
      dsimp [C₀]
      field_simp [hα.ne']
      ring
    have hM_le : M ≤ C₀ + max (M - C₀) 0 := by
      have := le_max_left (M - C₀) 0
      linarith
    have hgt_sq : (α / 2) * s ^ 2 < (α / 2) * (‖u - u₀‖ - K / α) ^ 2 :=
      mul_lt_mul_of_pos_left hshift_sq (half_pos hα)
    have hK_eq : ‖J' u₀‖ * ‖u - u₀‖ + (|c| * ‖p‖) * ‖u - u₀‖ = K * ‖u - u₀‖ := by
      dsimp [K]
      ring
    linarith

/-- Existence of a minimizer on a nonempty closed convex subset `A` of a real Hilbert space for
any convex, lower semicontinuous, coercive real-valued function `f`. -/
private theorem exists_min_on_hilbert {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : Set V} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    {f : V → ℝ} (hf_conv : ConvexOn ℝ A f) (hf_lsc : LowerSemicontinuousOn f A)
    (hf_coer : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < f u) :
    ∃ u₀ ∈ A, ∀ v ∈ A, f u₀ ≤ f v := by
  classical
  let Fh : V → EReal := fun x => if x ∈ A then (f x : EReal) else ⊤
  have hout : ∀ x, x ∉ A → Fh x = ⊤ := fun x hx => by simp [Fh, hx]
  have hbot : ∀ x, Fh x ≠ ⊥ := fun x => by
    by_cases hx : x ∈ A <;> simp [Fh, hx]
  have hproper : IsProper Fh := by
    obtain ⟨x₀, hx₀⟩ := hA_ne
    exact ⟨hbot, ⟨x₀, by simp [Fh, hx₀]⟩⟩
  have hdom : {x | Fh x < ⊤} = A := by
    ext x
    by_cases hx : x ∈ A <;> simp [Fh, hx, EReal.coe_lt_top]
  have hconv : ConvexOn ℝ {x | Fh x < ⊤} (fun x => (Fh x).toReal) := by
    rw [hdom]
    refine ⟨hf_conv.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ A := hf_conv.1 hx hy ha hb hab
    simpa [Fh, hx, hy, hxy] using hf_conv.2 hx hy ha hb hab
  have hlsc : LowerSemicontinuous Fh := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro t
    induction t using EReal.rec with
    | top =>
      have hset : Fh ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
      rw [hset]
      exact isClosed_univ
    | bot =>
      have hset : Fh ⁻¹' Set.Iic ⊥ = ∅ := by ext x; simp [hbot x]
      rw [hset]
      exact isClosed_empty
    | coe r =>
      have hset : Fh ⁻¹' Set.Iic (r : EReal) = A ∩ f ⁻¹' Set.Iic r := by
        ext x
        by_cases hx : x ∈ A <;> simp [Fh, hx]
      rw [hset]
      obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf_lsc r
      rw [hv_eq]
      exact hA_closed.inter hv_closed
  have hcoer : Bornology.IsBounded A ∨
      ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → (M : EReal) < Fh u := by
    refine Or.inr fun M => ?_
    obtain ⟨R, hR⟩ := hf_coer M
    refine ⟨R, fun u hu huR => ?_⟩
    simpa [Fh, hu] using EReal.coe_lt_coe_iff.mpr (hR u hu huR)
  have hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) :=
    (AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive (H := V)).2
  obtain ⟨u₀, hu₀, hmin⟩ :=
    exists_minimizer_of_reflexive hV Fh hout hproper hconv hlsc hcoer
  refine ⟨u₀, hu₀, fun v hv => ?_⟩
  have h := hmin v hv
  simpa [Fh, hu₀, hv] using h

/-- Existence of a metric projection onto a nonempty closed convex subset `B` of a real Hilbert
space. -/
private theorem exists_proj_on_hilbert {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {B : Set Z} (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (z : Z) :
    ∃ p ∈ B, ∀ q ∈ B, ‖z - p‖ ≤ ‖z - q‖ := by
  have hB_complete : IsComplete B := hB_closed.isComplete
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hB_ne hB_complete hB_conv z
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [hmin]
  exact ciInf_le (f := fun w : B => ‖z - w‖)
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq⟩

/-! ### Main results -/

/-- **Lemma VII.1.2** (`Uzawa-Saddle-Point-Existence-Uniqueness`, Ekeland and Témam 1999,
Chapter VII, Section 1.1, p. 188): let `V` and `Z` be real Hilbert spaces, let `A ⊆ V` and `B ⊆ Z`
be nonempty closed convex subsets with `B` bounded `(1.1)`, `(1.2)`, `(1.5)`, let `J : V → ℝ` be
Gâteaux differentiable on `A` with `α`-strongly monotone derivative `(1.6)`–`(1.7)`, and let
`Φ : V → Z` satisfy convexity and lower semicontinuity of `v ↦ ⟪p, Φ v⟫` on `A` for all `p ∈ B`
`(1.8)` and be `c`-Lipschitz on `A` `(1.9)` (correcting the printed exponent `‖u - v‖_V^2` on
p. 187 to `‖u - v‖`, as used in `(1.12)`). Then `L(u, p) = J u + ⟪p, Φ u⟫` admits at least one
saddle point `(u_bar, p_bar)` on `A × B`, its first component `u_bar` is uniquely determined, and
`u_bar` solves the primal minimax problem `(1.3)` `inf_{u ∈ A} sup_{p ∈ B} L(u, p)`. -/
theorem uzawa_exists_saddlePoint {V Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {A : Set V} {B : Set Z}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hB_bdd : Bornology.IsBounded B)
    {J : V → ℝ} {J' : V → StrongDual ℝ V} {Φ : V → Z}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α c : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v))
    (hΦ_conv : ∀ p ∈ B, ConvexOn ℝ A (fun v => ⟪p, Φ v⟫))
    (hΦ_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun v => ⟪p, Φ v⟫) A)
    (hΦ_lip : ∀ u ∈ A, ∀ v ∈ A, ‖Φ u - Φ v‖ ≤ c * ‖u - v‖) :
    ∃ u_bar ∈ A, ∃ p_bar ∈ B,
      IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u_bar p_bar ∧
      (∀ u ∈ A, (∃ p ∈ B, IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u p) → u = u_bar) ∧
      (⨆ p ∈ B, ((J u_bar + ⟪p, Φ u_bar⟫ : ℝ) : EReal)) =
        ⨅ u ∈ A, ⨆ p ∈ B, ((J u + ⟪p, Φ u⟫ : ℝ) : EReal) := by
  obtain ⟨hJ_strict, hJ_lsc, hJ_quad, -⟩ :=
    strictConvexOn_lsc_coercive_of_strongly_monotone_deriv hA_conv hJ_deriv hα hJ_mono
  let L : V → Z → ℝ := fun u p => J u + ⟪p, Φ u⟫
  have hL_strict : ∀ p ∈ B, StrictConvexOn ℝ A (fun u => L u p) :=
    fun p hp => hJ_strict.add_convexOn (hΦ_conv p hp)
  have hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p) :=
    fun p hp => (hL_strict p hp).convexOn
  have hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A :=
    fun p hp => hJ_lsc.add (hΦ_lsc p hp)
  have hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p) := by
    intro u _
    refine ⟨hB_conv, fun p hp q hq a b _ _ hab => ?_⟩
    dsimp [L]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hconst : a * J u + b * J u = J u := by
      calc a * J u + b * J u = (a + b) * J u := (add_mul a b (J u)).symm
        _ = 1 * J u := by rw [hab]
        _ = J u := one_mul _
    linarith
  have hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B := by
    intro u _
    have hcont : Continuous (fun p : Z => L u p) :=
      continuous_const.add (continuous_id.inner continuous_const)
    exact hcont.continuousOn.upperSemicontinuousOn
  obtain ⟨p₀, hp₀⟩ := id hB_ne
  have hcoer_u : Bornology.IsBounded A ∨
      ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀ :=
    Or.inr ⟨p₀, hp₀, coercive_lagrangian_slice hα hJ_quad hΦ_lip p₀⟩
  have hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) :=
    (AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive (H := V)).2
  have hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) :=
    (AnalysisBase.FunctionalAnalysis.hilbert_uniformConvexSpace_and_reflexive (H := Z)).2
  obtain ⟨u_bar, hu_bar, p_bar, hp_bar, hsaddle, hval₁, -⟩ :=
    exists_isSaddlePointOn_of_weak_coercive hV hZ L hA_ne hA_closed hA_conv
      hB_ne hB_closed hB_conv hL_conv hL_lsc hL_conc hL_usc hcoer_u (Or.inl hB_bdd)
  have hsub := subsingleton_saddlePointFst_of_strictConvexOn L hL_strict
  have huniq : ∀ u ∈ A, (∃ p ∈ B, IsSaddlePointOn A B L u p) → u = u_bar := by
    intro u hu hp
    exact hsub ⟨hu, hp⟩ ⟨hu_bar, p_bar, hp_bar, hsaddle⟩
  have hsup_eq : (⨆ p ∈ B, (L u_bar p : EReal)) = (L u_bar p_bar : EReal) := by
    refine le_antisymm ?_ (le_iSup₂ (f := fun p _ => (L u_bar p : EReal)) p_bar hp_bar)
    exact iSup₂_le fun p hp => EReal.coe_le_coe_iff.mpr (hsaddle u_bar hu_bar p hp)
  exact ⟨u_bar, hu_bar, p_bar, hp_bar, hsaddle, huniq, hsup_eq.trans hval₁⟩

/-- **Proposition VII.1.1, unconditional** (`Uzawa-Algorithm-Convergence-Unconditional`, Ekeland and
Témam 1999, Chapter VII, Section 1.1, p. 189): under hypotheses `(1.1)`, `(1.2)`, and
`(1.4)`–`(1.9)` (with the corrected Lipschitz exponent `‖u - v‖` in `(1.9)` and step-size bound
`c ^ 2 * ρ_max < 2 * α` in `(1.23)`), any Uzawa iterate sequences `u : ℕ → V` in `A` and
`p : ℕ → Z` in `B` satisfying `(1.19)`–`(1.21)` satisfy `u n → u_bar` strongly in `V`, where
`u_bar` is the unique first component of a saddle point of `L(u, p) = J u + ⟪p, Φ u⟫` on `A × B`
and solves `(1.3)` `inf_{u ∈ A} sup_{p ∈ B} L(u, p)`. Compared with
`AnalysisBase.Convex.uzawa_tendsto`, this removes the saddle-point hypothesis via Lemma VII.1.2. -/
theorem uzawa_tendsto_unconditional {V Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {A : Set V} {B : Set Z}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hB_bdd : Bornology.IsBounded B)
    {J : V → ℝ} {J' : V → StrongDual ℝ V} {Φ : V → Z}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α c : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v))
    (hΦ_conv : ∀ p ∈ B, ConvexOn ℝ A (fun v => ⟪p, Φ v⟫))
    (hΦ_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun v => ⟪p, Φ v⟫) A)
    (hΦ_lip : ∀ u ∈ A, ∀ v ∈ A, ‖Φ u - Φ v‖ ≤ c * ‖u - v‖)
    {u : ℕ → V} {p : ℕ → Z} {ρ : ℕ → ℝ} {ρ_min ρ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hρ_bounds : ∀ n, ρ_min ≤ ρ n ∧ ρ n ≤ ρ_max)
    (hρ_max : c ^ 2 * ρ_max < 2 * α)
    (hu_mem : ∀ n, u n ∈ A)
    (hu_min : ∀ n, ∀ v ∈ A, J (u n) + ⟪p n, Φ (u n)⟫ ≤ J v + ⟪p n, Φ v⟫)
    (hp_mem : ∀ n, p n ∈ B)
    (hp_proj : ∀ n, ∀ q ∈ B,
      ‖(p n + ρ n • Φ (u n)) - p (n + 1)‖ ≤ ‖(p n + ρ n • Φ (u n)) - q‖) :
    ∃ u_bar ∈ A,
      (∃ p_bar ∈ B, IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u_bar p_bar) ∧
      (∀ u' ∈ A, (∃ p' ∈ B, IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u' p') →
        u' = u_bar) ∧
      (⨆ p ∈ B, ((J u_bar + ⟪p, Φ u_bar⟫ : ℝ) : EReal)) =
        (⨅ u ∈ A, ⨆ p ∈ B, ((J u + ⟪p, Φ u⟫ : ℝ) : EReal)) ∧
      Tendsto u atTop (𝓝 u_bar) := by
  obtain ⟨u_bar, hu_bar, p_bar, hp_bar, hsaddle, huniq, hopt⟩ :=
    uzawa_exists_saddlePoint hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hB_bdd
      hJ_deriv hα hJ_mono hΦ_conv hΦ_lsc hΦ_lip
  have htend : Tendsto u atTop (𝓝 u_bar) :=
    uzawa_tendsto hA_conv hB_conv hJ_deriv hα hJ_mono hΦ_conv hΦ_lip
      hu_bar hp_bar hsaddle hρ_min hρ_bounds hρ_max hu_mem hu_min hp_mem hp_proj
  exact ⟨u_bar, hu_bar, ⟨p_bar, hp_bar, hsaddle⟩, huniq, hopt, htend⟩

/-- **Proposition VII.1.1, iterate construction and convergence**
(`Uzawa-Algorithm-Iterates-Existence-Convergence`, Ekeland and Témam 1999, Chapter VII,
Section 1.1, p. 189): under hypotheses `(1.1)`, `(1.2)`, and `(1.4)`–`(1.9)` (with the corrected
Lipschitz exponent `‖u - v‖` in `(1.9)` and step-size bound `c ^ 2 * ρ_max < 2 * α` in `(1.23)`),
for any initial dual point `p₀ ∈ B`, there exist sequences `u : ℕ → V` in `A` and `p : ℕ → Z` in
`B` with `p 0 = p₀` satisfying Uzawa's algorithm `(1.19)`–`(1.21)`, and `u n → u_bar` strongly in
`V`, where `u_bar` is the unique first component of a saddle point of `L(u, p) = J u + ⟪p, Φ u⟫`
on `A × B` and solves `(1.3)` `inf_{u ∈ A} sup_{p ∈ B} L(u, p)`. -/
theorem exists_uzawa_iterates_tendsto {V Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {A : Set V} {B : Set Z}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hB_bdd : Bornology.IsBounded B)
    {J : V → ℝ} {J' : V → StrongDual ℝ V} {Φ : V → Z}
    (hJ_deriv : ∀ u ∈ A, ∀ w, HasDerivAt (fun t : ℝ => J (u + t • w)) (J' u w) 0)
    {α c : ℝ} (hα : 0 < α)
    (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v))
    (hΦ_conv : ∀ p ∈ B, ConvexOn ℝ A (fun v => ⟪p, Φ v⟫))
    (hΦ_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun v => ⟪p, Φ v⟫) A)
    (hΦ_lip : ∀ u ∈ A, ∀ v ∈ A, ‖Φ u - Φ v‖ ≤ c * ‖u - v‖)
    {p₀ : Z} (hp₀ : p₀ ∈ B)
    {ρ : ℕ → ℝ} {ρ_min ρ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hρ_bounds : ∀ n, ρ_min ≤ ρ n ∧ ρ n ≤ ρ_max)
    (hρ_max : c ^ 2 * ρ_max < 2 * α) :
    ∃ (u : ℕ → V) (p : ℕ → Z) (u_bar : V),
      p 0 = p₀ ∧
      (∀ n, u n ∈ A) ∧
      (∀ n, ∀ v ∈ A, J (u n) + ⟪p n, Φ (u n)⟫ ≤ J v + ⟪p n, Φ v⟫) ∧
      (∀ n, p n ∈ B) ∧
      (∀ n, ∀ q ∈ B,
        ‖(p n + ρ n • Φ (u n)) - p (n + 1)‖ ≤ ‖(p n + ρ n • Φ (u n)) - q‖) ∧
      u_bar ∈ A ∧
      (∃ p_bar ∈ B, IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u_bar p_bar) ∧
      (∀ u' ∈ A, (∃ p' ∈ B, IsSaddlePointOn A B (fun u p => J u + ⟪p, Φ u⟫) u' p') →
        u' = u_bar) ∧
      (⨆ p ∈ B, ((J u_bar + ⟪p, Φ u_bar⟫ : ℝ) : EReal)) =
        (⨅ u ∈ A, ⨆ p ∈ B, ((J u + ⟪p, Φ u⟫ : ℝ) : EReal)) ∧
      Tendsto u atTop (𝓝 u_bar) := by
  classical
  obtain ⟨hJ_strict, hJ_lsc, hJ_quad, -⟩ :=
    strictConvexOn_lsc_coercive_of_strongly_monotone_deriv hA_conv hJ_deriv hα hJ_mono
  have hex_min : ∀ p : B, ∃ u : A, ∀ v ∈ A, J u.1 + ⟪p.1, Φ u.1⟫ ≤ J v + ⟪p.1, Φ v⟫ := by
    intro p
    obtain ⟨u, hu, hmin⟩ := exists_min_on_hilbert hA_ne hA_closed
      (hJ_strict.convexOn.add (hΦ_conv p.1 p.2))
      (hJ_lsc.add (hΦ_lsc p.1 p.2))
      (coercive_lagrangian_slice hα hJ_quad hΦ_lip p.1)
    exact ⟨⟨u, hu⟩, hmin⟩
  have hex_proj : ∀ z : Z, ∃ q : B, ∀ w ∈ B, ‖z - q.1‖ ≤ ‖z - w‖ := by
    intro z
    obtain ⟨q, hq, hmin⟩ := exists_proj_on_hilbert hB_ne hB_closed hB_conv z
    exact ⟨⟨q, hq⟩, hmin⟩
  let uOf : B → A := fun p => Classical.choose (hex_min p)
  have huOf_min : ∀ p : B, ∀ v ∈ A, J (uOf p).1 + ⟪p.1, Φ (uOf p).1⟫ ≤ J v + ⟪p.1, Φ v⟫ :=
    fun p => Classical.choose_spec (hex_min p)
  let projB : Z → B := fun z => Classical.choose (hex_proj z)
  have hprojB_min : ∀ z : Z, ∀ w ∈ B, ‖z - (projB z).1‖ ≤ ‖z - w‖ :=
    fun z => Classical.choose_spec (hex_proj z)
  let pSub : ℕ → B := fun n =>
    Nat.rec ⟨p₀, hp₀⟩ (fun k pk => projB (pk.1 + ρ k • Φ (uOf pk).1)) n
  let p : ℕ → Z := fun n => (pSub n).1
  let u : ℕ → V := fun n => (uOf (pSub n)).1
  have hp0 : p 0 = p₀ := rfl
  have hu_mem : ∀ n, u n ∈ A := fun n => (uOf (pSub n)).2
  have hu_min : ∀ n, ∀ v ∈ A, J (u n) + ⟪p n, Φ (u n)⟫ ≤ J v + ⟪p n, Φ v⟫ :=
    fun n => huOf_min (pSub n)
  have hp_mem : ∀ n, p n ∈ B := fun n => (pSub n).2
  have hp_proj : ∀ n, ∀ q ∈ B,
      ‖(p n + ρ n • Φ (u n)) - p (n + 1)‖ ≤ ‖(p n + ρ n • Φ (u n)) - q‖ :=
    fun n => hprojB_min (p n + ρ n • Φ (u n))
  obtain ⟨u_bar, hu_bar, hsaddle, huniq, hopt, htend⟩ :=
    uzawa_tendsto_unconditional hA_ne hA_closed hA_conv hB_ne hB_closed hB_conv hB_bdd
      hJ_deriv hα hJ_mono hΦ_conv hΦ_lsc hΦ_lip hρ_min hρ_bounds hρ_max
      hu_mem hu_min hp_mem hp_proj
  exact ⟨u, p, u_bar, hp0, hu_mem, hu_min, hp_mem, hp_proj, hu_bar, hsaddle, huniq, hopt, htend⟩

end AnalysisBase.Convex
