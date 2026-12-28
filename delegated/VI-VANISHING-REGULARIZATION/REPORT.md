# Report: `VI-VANISHING-REGULARIZATION`

## What Was Stated and Proved

In `lean/AnalysisBase/Monotone/VanishingRegularization.lean` (namespace `AnalysisBase.Monotone`),
with matching proposals in `docs/proposals/VI-VANISHING-REGULARIZATION.md`, we stated and proved
seven results (with zero `sorry`s and no new definitions):

1. `weak_vi_of_strong_vi` (**Item 1 — Strong implies weak**):
   If `IsMonotoneOperator K A` and `u ∈ K` satisfies `∀ v ∈ K, 0 ≤ A u (v - u)`, then
   `∀ v ∈ K, 0 ≤ A v (v - u)`.
2. `IsMonotoneOperator.add_smul`:
   If `IsMonotoneOperator K A`, `IsMonotoneOperator K B`, and `0 ≤ c`, then
   `IsMonotoneOperator K (A + c • B)`.
3. `weak_vi_of_regularized_weak_vi` (**Item 2 & Item 5 — Limit of weak inequalities on an arbitrary test set `D`**):
   If `Tendsto ε atTop (𝓝 0)`, `u n` converges weakly to `u₀` (`∀ f : StrongDual ℝ X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀))`), and `∀ n, ∀ v ∈ D, 0 ≤ (A + ε n • B) v (v - u n)`, then `∀ v ∈ D, 0 ≤ A v (v - u₀)`. Neither monotonicity of `A, B` nor membership `u n ∈ D` is required.
4. `weak_vi_on_testSet_of_regularized_weak_vi` (**Item 5 — Two-set version with solution set `K` and test set `D`**):
   If `K` is closed and convex, `u n ∈ K` for all `n`, `u n` converges weakly to `u₀`, `ε n → 0`,
   and each `u n` satisfies the regularized weak variational inequality for `A + ε n • B` against
   tests in a set `D` (which need not equal `K`), then `u₀ ∈ K ∧ ∀ v ∈ D, 0 ≤ A v (v - u₀)`.
5. `weak_vi_of_regularized_strong_vi` (**Item 3 — Limit of strong inequalities**):
   If `IsMonotoneOperator K A`, `IsMonotoneOperator K B`, `0 ≤ ε n`, `ε n → 0`, `u n ∈ K` solves
   the strong variational inequality on `K` for `A + ε n • B`, and `u n` converges weakly to `u₀`,
   then `u₀` solves the weak variational inequality on `K` for `A`. Proved by combining
   `IsMonotoneOperator.add_smul`, `weak_vi_of_strong_vi`, and `weak_vi_of_regularized_weak_vi`.
6. `exists_weak_vi_of_regularized_strong_vi` (**Item 4a — Existence of weak VI solution from an a priori bound**):
   In a reflexive real normed space (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`),
   if `K` is closed and convex, `A` and `B` are monotone on `K`, `0 < ε n`, `ε n → 0`, each
   `u n ∈ K` solves the strong variational inequality on `K` for `A + ε n • B`, and `‖u n‖ ≤ C` for
   all `n`, then there exist `u₀ ∈ K` and a strictly increasing `φ : ℕ → ℕ` such that `u (φ n)`
   converges weakly to `u₀` and `u₀` solves the weak variational inequality on `K` for `A`.
7. `exists_strong_vi_of_regularized_strong_vi` (**Item 4b — Existence of strong VI solution from an a priori bound**):
   Under the hypotheses of `exists_weak_vi_of_regularized_strong_vi`, if `IsHemicontinuousOperator K A`
   also holds, then the weak limit `u₀ ∈ K` solves the strong variational inequality on `K` for `A`
   (by `strong_vi_of_weak_vi`).

## What Mathlib or the Library Already Had

- **Minty's lemma (`strong_vi_of_weak_vi`):** Already in
  `lean/AnalysisBase/Monotone/VariationalInequality.lean` (lines 427–456). Used directly in
  `exists_strong_vi_of_regularized_strong_vi`.
- **Sequential Eberlein–Šmulian (`exists_subseq_weakly_tendsto_of_reflexive`):** Already in
  `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean` (lines 381–405), requiring only
  `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)` and boundedness of `Set.range u`
  (without any separability hypothesis).
- **Mazur's lemma, tail form (`exists_tendsto_convexHull_tail_of_weakly_tendsto`):** Already in
  `lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean` (lines 23–47). Used to prove that the weak
  limit of a sequence in a closed convex set `K` belongs to `K`.
- **Strong implies weak VI:** `VariationalInequality.lean` used an inline 4-line monotonicity step
  inside the private lemma `samplePayoff_nonneg_at_barycenter` (lines 154–160), and the paper
  module for `FerreiraGomesUcer2025` had a domain-specific version, but the general abstract theorem
  `weak_vi_of_strong_vi` for `IsMonotoneOperator K A` was not yet in `AnalysisBase.Monotone`.

## What We Are Unsure Of

- In `weak_vi_of_regularized_weak_vi`, for fixed `v ∈ D`, `B v` is a single continuous linear
  functional (`StrongDual ℝ X`), so `B v (v - u n)` already converges to `B v (v - u₀)` directly
  from weak convergence `hweak (B v)`, and `ε n * B v (v - u n) → 0 * B v (v - u₀) = 0` by
  `Tendsto.mul` without even needing Banach–Steinhaus (`isBounded_range_of_weakly_tendsto`, which
  additionally requires `[CompleteSpace X]` in Mathlib). This allows `weak_vi_of_regularized_weak_vi`
  and `weak_vi_of_regularized_strong_vi` to hold on any `[NormedAddCommGroup X] [NormedSpace ℝ X]`
  without assuming `[CompleteSpace X]`.
