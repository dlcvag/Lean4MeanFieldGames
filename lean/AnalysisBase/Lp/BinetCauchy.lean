/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Binet–Cauchy formula

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.7 (p. 112). For `n ≤ m` and a linear `L : ℝⁿ → ℝᵐ` with matrix `A` (`m × n`),
`det (L* ∘ L) = ∑_{λ ∈ Λ(m,n)} (det (P_λ ∘ L))²`, where `Λ(m, n)` is the set of strictly
increasing maps `λ : {1, …, n} → {1, …, m}` and `P_λ x = (x_{λ 1}, …, x_{λ n})`. Since the matrix
of `P_λ ∘ L` is the `n × n` submatrix of `A` with rows `λ 1, …, λ n`, the statement is

  `det (Aᵀ A) = ∑_{λ strictly increasing} (det (A.submatrix λ id))²`.

(The book's `[[L]]²` equals `det (L* ∘ L)` by Theorem 3.6, `Lp/JacobianAdjoint.lean`.) The
hypothesis `n ≤ m` is not needed: for `n > m` there is no strictly increasing `λ` and
`det (Aᵀ A) = 0`.

Mathlib has no Cauchy–Binet formula, so it is proved here in general:
for `A : n × m` and `B : m × n`,
`det (A B) = ∑_λ det (A.submatrix id λ) * det (B.submatrix λ id)`.
Both determinants are expanded over the injective maps `p : {1,…,n} → {1,…,m}`, which factor
uniquely as `λ ∘ τ` with `λ` strictly increasing and `τ` a permutation (`Tuple.sort`).
-/

namespace AnalysisBase.Lp

open Matrix Finset Equiv

variable {n m : ℕ}

/-- Step 1 of Cauchy–Binet: `det (A B) = ∑_p det (A.submatrix id p) * ∏ᵢ B (p i) i`. -/
private lemma det_mul_eq_sum_fun (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).det = ∑ p : Fin n → Fin m, (A.submatrix id p).det * ∏ i, B (p i) i := by
  have h1 : (A * B).det = ∑ p : Fin n → Fin m, ∑ σ : Perm (Fin n),
      (Perm.sign σ : ℝ) * ∏ i, A (σ i) (p i) * B (p i) i := by
    simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, prod_mul_distrib]
  ring

/-- The map `(e, τ) ↦ e ∘ τ` from strictly increasing maps and permutations onto injective maps
is a bijection. -/
private lemma sum_injective_eq_sum_strictMono (g : (Fin n → Fin m) → ℝ) :
    ∑ p ∈ (univ : Finset (Fin n → Fin m)).filter Function.Injective, g p =
      ∑ e ∈ (univ : Finset (Fin n → Fin m)).filter StrictMono, ∑ τ : Perm (Fin n), g (e ∘ τ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => x.1 ∘ x.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨e, τ⟩ hx
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx ⊢
    exact hx.injective.comp τ.injective
  · rintro ⟨e, τ⟩ hx ⟨e', τ'⟩ hx' h
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx hx' h
    have hr : Set.range e = Set.range e' := by
      have : Set.range (e ∘ τ) = Set.range (e' ∘ τ') := by rw [h]
      rwa [Set.range_comp, Set.range_comp, τ.surjective.range_eq, τ'.surjective.range_eq,
        Set.image_univ, Set.image_univ] at this
    have he : e = e' := Set.range_injOn_strictMono_of_wellFoundedLT hx hx' hr
    subst he
    have : τ = τ' := Equiv.ext fun i => hx.injective (congrFun h i)
    rw [this]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    refine ⟨⟨p ∘ Tuple.sort p, (Tuple.sort p)⁻¹⟩, ?_, ?_⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
      exact (Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Tuple.sort p).injective)
    · funext i
      simp

/-- **Cauchy–Binet formula.** For `A : n × m` and `B : m × n` real matrices,
`det (A B) = ∑_λ det (A.submatrix id λ) * det (B.submatrix λ id)`, the sum over strictly
increasing `λ : Fin n → Fin m`. -/
theorem det_mul_eq_sum_strictMono (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).det = ∑ e ∈ (univ : Finset (Fin n → Fin m)).filter StrictMono,
      (A.submatrix id e).det * (B.submatrix e id).det := by
  rw [det_mul_eq_sum_fun]
  have hsub : ∑ p ∈ (univ : Finset (Fin n → Fin m)).filter Function.Injective,
      (A.submatrix id p).det * ∏ i, B (p i) i =
      ∑ p : Fin n → Fin m, (A.submatrix id p).det * ∏ i, B (p i) i := by
    refine Finset.sum_subset (filter_subset _ _) fun p _ hp => ?_
    have hni : ¬ Function.Injective p := by simpa using hp
    obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
      rw [Function.Injective] at hni
      push Not at hni
      exact hni
    rw [det_zero_of_column_eq hij (fun k => by simp [hpij]), zero_mul]
  rw [← hsub, sum_injective_eq_sum_strictMono]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [det_apply' (B.submatrix e id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have : (A.submatrix id (e ∘ τ)).det = Perm.sign τ * (A.submatrix id e).det :=
    det_permute' τ (A.submatrix id e)
  rw [this]
  simp only [submatrix_apply, id, Function.comp]
  ring

/-- **Binet–Cauchy formula** (Evans–Gariepy, Theorem 3.7, p. 112). For an `m × n` real matrix `A`
(the matrix of a linear map `L : ℝⁿ → ℝᵐ`),
`det (Aᵀ A) = ∑_λ (det (A.submatrix λ id))²`, the sum over strictly increasing
`λ : Fin n → Fin m` (the book's `Λ(m, n)`); `A.submatrix λ id` is the matrix of `P_λ ∘ L`.
For `n ≤ m` the sum is over the `n`-element subsets of the rows. -/
theorem det_transpose_mul_self_eq_sum_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).det = ∑ e ∈ (univ : Finset (Fin n → Fin m)).filter StrictMono,
      (A.submatrix e id).det ^ 2 := by
  rw [det_mul_eq_sum_strictMono]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : Aᵀ.submatrix id e = (A.submatrix e id)ᵀ := by
    ext i j; simp
  rw [this, det_transpose, sq]

end AnalysisBase.Lp
