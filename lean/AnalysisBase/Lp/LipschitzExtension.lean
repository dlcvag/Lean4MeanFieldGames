/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Extension of Lipschitz mappings into Euclidean space

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.1 (p. 102): a Lipschitz map `f : A → ℝ^m` on `A ⊆ ℝ^n` has a Lipschitz extension
`f̄ : ℝ^n → ℝ^m` with `Lip(f̄) ≤ √m · Lip(f)`.

The book's `Lip(f)` is the least Lipschitz constant. Here the statement is given for any
Lipschitz constant `K` of `f` on `A` (that is, `LipschitzOnWith K f A`), which gives the book's
statement by taking `K = Lip(f)`. The domain is an arbitrary pseudometric space (the book's
`ℝ^n` is the special case `EuclideanSpace ℝ (Fin n)`, recorded as
`AnalysisBase.Lp.exists_lipschitzWith_extension_euclideanSpace`), and the codomain carries the
Euclidean norm, `EuclideanSpace ℝ (Fin m)`.

The proof is the book's: extend each coordinate by McShane (`LipschitzOnWith.extend_real`) and
compare the Euclidean distance with the coordinate distances.
-/

namespace AnalysisBase.Lp

open scoped NNReal

/-- **Extension of Lipschitz mappings** (Evans–Gariepy, Theorem 3.1, p. 102). If `f : α → ℝ^m`
(Euclidean norm) is `K`-Lipschitz on `A`, there is a `√m · K`-Lipschitz map on all of `α`
agreeing with `f` on `A`. -/
theorem exists_lipschitzWith_extension {α : Type*} [PseudoMetricSpace α] {m : ℕ}
    {f : α → EuclideanSpace ℝ (Fin m)} {A : Set α} {K : ℝ≥0}
    (hf : LipschitzOnWith K f A) :
    ∃ g : α → EuclideanSpace ℝ (Fin m),
      LipschitzWith (NNReal.sqrt m * K) g ∧ Set.EqOn g f A := by
  have hcomp : ∀ i : Fin m, ∃ g : α → ℝ, LipschitzWith K g ∧ Set.EqOn (fun x => f x i) g A := by
    intro i
    refine LipschitzOnWith.extend_real (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    have := hf.dist_le_mul x hx y hy
    calc dist (f x i) (f y i) ≤ dist (f x) (f y) := by
          simpa using PiLp.dist_apply_le (f x) (f y) i
      _ ≤ _ := this
  choose g hg using hcomp
  refine ⟨fun x => WithLp.toLp 2 (fun i => g i x), ?_, fun x hx => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hsq : dist (WithLp.toLp 2 (fun i => g i x) : EuclideanSpace ℝ (Fin m))
        (WithLp.toLp 2 (fun i => g i y)) ^ 2 ≤ ((NNReal.sqrt m * K : ℝ≥0) * dist x y) ^ 2 := by
      rw [EuclideanSpace.dist_eq]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      calc ∑ i, dist (g i x) (g i y) ^ 2 ≤ ∑ _i : Fin m, (K * dist x y) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact pow_le_pow_left₀ dist_nonneg ((hg i).1.dist_le_mul x y) 2
        _ = ((NNReal.sqrt m * K : ℝ≥0) * dist x y) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            ring
    exact le_of_sq_le_sq (by simpa using hsq) (by positivity)
  · ext i
    exact ((hg i).2 hx).symm

/-- Theorem 3.1 of Evans–Gariepy (p. 102) for the book's domain `ℝ^n`: a `K`-Lipschitz map
`A → ℝ^m`, `A ⊆ ℝ^n`, extends to a `√m · K`-Lipschitz map `ℝ^n → ℝ^m` (Euclidean norms). -/
theorem exists_lipschitzWith_extension_euclideanSpace {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin n))}
    {K : ℝ≥0} (hf : LipschitzOnWith K f A) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      LipschitzWith (NNReal.sqrt m * K) g ∧ Set.EqOn g f A :=
  exists_lipschitzWith_extension hf

end AnalysisBase.Lp
