/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # A family in general position for Strauss's inequality

Let `N ≥ 1`. The vectors `straussVec N k = (1, k, k², …, k^{N-1})`, for `k < 2N - 1`, lie on the
moment curve, so any `N` of them are linearly independent (a Vandermonde determinant).

We prove:

* `straussVec_linearIndependent`: any `N` distinct members are linearly independent;
* `exists_covering_const`: there is `c > 0` such that every `x` has `N` indices `k` with
  `c ‖x‖ ≤ |⟪x, straussVec N k⟫|`;
* `norm_rpow_le_sum_prod`: for `N ≥ 2`, `‖x‖^{N/(N-1)}` is bounded by a constant times the sum,
  over `N`-subsets `B`, of `∏_{k ∈ B} |⟪x, straussVec N k⟫|^{1/(N-1)}`, together with its
  `ℝ≥0∞` form `ofReal_norm_rpow_le_sum_prod`.
-/

set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace ENNReal

namespace AnalysisBase.BoundedVariation.StraussBasis

/-- The `k`th direction: the point `k` of the moment curve `(1, k, …, k^{N-1})` in `ℝ^N`. -/
noncomputable def straussVec (N : ℕ) (k : Fin (2 * N - 1)) : E N :=
  WithLp.toLp 2 (fun i : Fin N => ((k : ℕ) : ℝ) ^ (i : ℕ))

/-- Any `N` distinct members of the family `straussVec N` are linearly independent. -/
theorem straussVec_linearIndependent (N : ℕ) (B : Finset (Fin (2 * N - 1))) (hB : B.card = N) :
    LinearIndependent ℝ (fun k : B => straussVec N k) := by
  let e : B ≃ Fin N := B.equivFinOfCardEq hB
  let v : Fin N → ℝ := fun j => (((e.symm j).1 : ℕ) : ℝ)
  have hv : Function.Injective v := by
    intro a b hab
    have h1 : ((e.symm a).1 : ℕ) = ((e.symm b).1 : ℕ) := Nat.cast_injective hab
    have h2 : (e.symm a : B) = e.symm b := Subtype.ext (Fin.ext h1)
    exact e.symm.injective h2
  have hdet : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hv
  have h1 := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let L : (Fin N → ℝ) →ₗ[ℝ] E N := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
  have hL : LinearMap.ker L = ⊥ := LinearEquiv.ker _
  have h2 := h1.map' L hL
  have h3 := h2.comp e (e.injective)
  convert h3 using 1
  funext k
  ext i
  simp [L, straussVec, v, Matrix.vandermonde]

/-- A vector orthogonal to `N` distinct members of the family is zero. -/
theorem eq_zero_of_inner_eq_zero (N : ℕ) (B : Finset (Fin (2 * N - 1))) (hB : B.card = N)
    (x : E N) (hx : ∀ k ∈ B, ⟪x, straussVec N k⟫ = 0) : x = 0 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    ext i
    exact i.elim0
  have hli := straussVec_linearIndependent N B hB
  have : Nonempty B := (Finset.card_pos.1 (by omega)).to_subtype
  have hcard : Fintype.card B = Module.finrank ℝ (E N) := by
    simp [hB]
  have hspan := hli.span_eq_top_of_card_eq_finrank hcard
  have hle : Submodule.span ℝ (Set.range fun k : B => straussVec N k) ≤ (ℝ ∙ x)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [real_inner_comm]
    exact hx k k.2
  rw [hspan] at hle
  have hx' : x ∈ (ℝ ∙ x)ᗮ := hle Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx'
  exact inner_self_eq_zero.1 hx'

/-- A nonzero vector has nonzero inner product with at least `N` members of the family, which
form an `N`-subset. -/
theorem exists_nonzero_subset (N : ℕ) (x : E N) (hx : x ≠ 0) :
    ∃ B : Finset (Fin (2 * N - 1)), B.card = N ∧ ∀ k ∈ B, 0 < |⟪x, straussVec N k⟫| := by
  classical
  let Z : Finset (Fin (2 * N - 1)) := univ.filter fun k => ⟪x, straussVec N k⟫ = 0
  have hZ : Z.card < N := by
    by_contra hZ
    obtain ⟨B, hBZ, hB⟩ := Finset.exists_subset_card_eq (not_lt.1 hZ)
    exact hx (eq_zero_of_inner_eq_zero N B hB x fun k hk => (Finset.mem_filter.1 (hBZ hk)).2)
  have hP : N ≤ (univ.filter fun k => ¬ ⟪x, straussVec N k⟫ = 0).card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * N - 1))))
      (fun k => ⟪x, straussVec N k⟫ = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change Z.card + _ = _ at this
    omega
  obtain ⟨B, hBP, hB⟩ := Finset.exists_subset_card_eq hP
  exact ⟨B, hB, fun k hk => abs_pos.2 (Finset.mem_filter.1 (hBP hk)).2⟩

/-- The `N`-subsets of the index set, as a type. -/
abbrev Subsets (N : ℕ) := {B : Finset (Fin (2 * N - 1)) // B.card = N}

private theorem subsets_card_pos {N : ℕ} (hN : 1 ≤ N) (B : Subsets N) : B.1.Nonempty :=
  Finset.card_pos.1 (by have := B.2; omega)

private theorem subsets_nonempty {N : ℕ} (hN : 1 ≤ N) : Nonempty (Subsets N) := by
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin (2 * N - 1))))
    (n := N) (by simp; omega)
  exact ⟨⟨B, hB⟩⟩

/-- The auxiliary function: the best, over `N`-subsets, of the worst inner product in the
subset. -/
noncomputable def gfun {N : ℕ} (hN : 1 ≤ N) (x : E N) : ℝ :=
  haveI := subsets_nonempty hN
  (univ : Finset (Subsets N)).sup' Finset.univ_nonempty fun B =>
    B.1.inf' (subsets_card_pos hN B) fun k => |⟪x, straussVec N k⟫|

private theorem gfun_continuous {N : ℕ} (hN : 1 ≤ N) : Continuous (gfun hN) := by
  have := subsets_nonempty hN
  unfold gfun
  refine Continuous.finset_sup'_apply _ fun B _ => ?_
  refine Continuous.finset_inf'_apply _ fun k _ => ?_
  fun_prop

/-- **Covering constant.** There is `c > 0` such that for every `x` there are `N` distinct
indices `k` with `c ‖x‖ ≤ |⟪x, straussVec N k⟫|`. -/
theorem exists_covering_const (N : ℕ) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E N, ∃ B : Finset (Fin (2 * N - 1)), B.card = N ∧
      ∀ k ∈ B, c * ‖x‖ ≤ |⟪x, straussVec N k⟫| := by
  have := subsets_nonempty hN
  have hne : (Metric.sphere (0 : E N) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hN⟩ 1, by simp⟩
  obtain ⟨y0, hy0, hmin⟩ := (isCompact_sphere (0 : E N) 1).exists_isMinOn hne
    (gfun_continuous hN).continuousOn
  have hy0ne : y0 ≠ 0 := by
    intro h
    rw [h] at hy0
    simp at hy0
  obtain ⟨B0, hB0, hpos⟩ := exists_nonzero_subset N y0 hy0ne
  have hg0 : 0 < gfun hN y0 := by
    unfold gfun
    refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨B0, hB0⟩ : Subsets N)))
    exact (Finset.lt_inf'_iff _).2 hpos
  refine ⟨gfun hN y0, hg0, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    exact ⟨B0, hB0, fun k _ => by simp⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set y : E N := (‖x‖⁻¹) • x with hy
  have hyn : y ∈ Metric.sphere (0 : E N) 1 := by
    simp [hy, norm_smul, hxn.ne']
  have hgy : gfun hN y0 ≤ gfun hN y := hmin hyn
  unfold gfun at hgy
  obtain ⟨B, -, hB⟩ := Finset.le_sup'_iff _ |>.1 hgy
  refine ⟨B.1, B.2, fun k hk => ?_⟩
  have h1 : gfun hN y0 ≤ |⟪y, straussVec N k⟫| :=
    (Finset.le_inf'_iff (subsets_card_pos hN B) (fun k => |⟪y, straussVec N k⟫|)).1 hB k hk
  have h2 : |⟪y, straussVec N k⟫| = ‖x‖⁻¹ * |⟪x, straussVec N k⟫| := by
    simp [hy, inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 hxn)]
  rw [h2] at h1
  have := (le_inv_mul_iff₀ hxn).1 h1
  linarith [mul_comm (gfun hN y0) ‖x‖]

/-- **The consequence used for Strauss's inequality.** For `N ≥ 2`, with `q = 1/(N-1)`,
`‖x‖^{N/(N-1)} ≤ C ∑_{|B| = N} ∏_{k ∈ B} |⟪x, w k⟫|^{q}`. -/
theorem norm_rpow_le_sum_prod (N : ℕ) (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E N,
      ‖x‖ ^ ((N : ℝ) / ((N : ℝ) - 1)) ≤
        C * ∑ B ∈ (Finset.univ : Finset (Fin (2 * N - 1))).powersetCard N,
          ∏ k ∈ B, |⟪x, straussVec N k⟫| ^ (1 / ((N : ℝ) - 1)) := by
  obtain ⟨c, hc, hcov⟩ := exists_covering_const N (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set q : ℝ := 1 / ((N : ℝ) - 1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hexp : (N : ℝ) / ((N : ℝ) - 1) = q * N := by rw [hq]; ring
  refine ⟨(c ^ (q * N))⁻¹, by positivity, fun x => ?_⟩
  obtain ⟨B, hB, hBk⟩ := hcov x
  have hmem : B ∈ (Finset.univ : Finset (Fin (2 * N - 1))).powersetCard N :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hB⟩
  have hterm : (c * ‖x‖) ^ (q * N) ≤ ∏ k ∈ B, |⟪x, straussVec N k⟫| ^ q := by
    calc (c * ‖x‖) ^ (q * N) = ∏ k ∈ B, (c * ‖x‖) ^ q := by
          rw [Finset.prod_const, hB, Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ ∏ k ∈ B, |⟪x, straussVec N k⟫| ^ q :=
          by
            gcongr with k hk
            exact hBk k hk
  have hsum : ∏ k ∈ B, |⟪x, straussVec N k⟫| ^ q ≤
      ∑ B ∈ (Finset.univ : Finset (Fin (2 * N - 1))).powersetCard N,
        ∏ k ∈ B, |⟪x, straussVec N k⟫| ^ q :=
    Finset.single_le_sum (f := fun B => ∏ k ∈ B, |⟪x, straussVec N k⟫| ^ q)
      (fun B _ => Finset.prod_nonneg fun k _ => by positivity) hmem
  rw [Real.mul_rpow hc.le (norm_nonneg _)] at hterm
  have hcpos : 0 < c ^ (q * N) := by positivity
  rw [hexp]
  calc ‖x‖ ^ (q * N) = (c ^ (q * N))⁻¹ * (c ^ (q * N) * ‖x‖ ^ (q * N)) := by
        field_simp
    _ ≤ (c ^ (q * N))⁻¹ * _ := by gcongr; exact hterm.trans hsum

/-- The `ℝ≥0∞` form of `norm_rpow_le_sum_prod`. -/
theorem ofReal_norm_rpow_le_sum_prod (N : ℕ) (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E N,
      ENNReal.ofReal (‖x‖ ^ ((N : ℝ) / ((N : ℝ) - 1))) ≤
        ENNReal.ofReal C * ∑ B ∈ (Finset.univ : Finset (Fin (2 * N - 1))).powersetCard N,
          ∏ k ∈ B, ENNReal.ofReal |⟪x, straussVec N k⟫| ^ (1 / ((N : ℝ) - 1)) := by
  obtain ⟨C, hC, h⟩ := norm_rpow_le_sum_prod N hN
  refine ⟨C, hC, fun x => ?_⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hq0 : 0 ≤ 1 / ((N : ℝ) - 1) := by positivity
  refine (ENNReal.ofReal_le_ofReal (h x)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg (abs_nonneg _) _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  · intro B _
    exact Finset.prod_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _

end AnalysisBase.BoundedVariation.StraussBasis
