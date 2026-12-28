# Report: `WEAK-LIMIT-TOOLS`

## What Was Stated and Proved

We stated and proved all requested results (with zero `sorry`s and no new definitions) across
`lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` and `lean/AnalysisBase/Lp/NonnegCone.lean`,
with matching proposals in `docs/proposals/WEAK-LIMIT-TOOLS.md`:

### In `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean` (`namespace AnalysisBase.FunctionalAnalysis`)
1. `weakly_tendsto_prod_iff` (**Item 1**):
   A sequence `u : ℕ → X × Y` in a binary product of real normed spaces converges weakly to `z` if
   and only if `(u n).1` converges weakly to `z.1` and `(u n).2` converges weakly to `z.2`.
2. `weakly_tendsto_pi_iff` (**Item 2**):
   A sequence `u : ℕ → ∀ i : ι, X i` (`[Fintype ι]`) in a finite product of real normed spaces
   converges weakly to `z` if and only if each coordinate `u n i` converges weakly to `z i`.
3. `exists_subseq_weakly_tendsto_prod` (**Item 3**):
   Every bounded sequence `u : ℕ → X × Y` in a product of two reflexive real normed spaces has a
   subsequence `φ` (`StrictMono φ`) along which both `(u (φ n)).1` and `(u (φ n)).2` converge
   weakly.
4. `mem_of_weakly_tendsto` (**Item 4**):
   Every norm-closed convex subset `K` of a real normed space is weakly sequentially closed: if
   `u n ∈ K` for all `n` and `u n` converges weakly to `x`, then `x ∈ K`.

### In `lean/AnalysisBase/Lp/NonnegCone.lean` (`namespace AnalysisBase.Lp`)
5. `convex_nonnegCone`, `isClosed_nonnegCone`, and `ae_nonneg_of_weakly_tendsto` (**Item 5**):
   For any measure space `(α, μ)` and `1 ≤ p`, `{f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)}` is convex
   and norm-closed, hence weakly sequentially closed by `mem_of_weakly_tendsto`.
6. `tendsto_integral_mul_of_weakly_tendsto` (**Item 6**):
   For Hölder conjugate exponents `[ENNReal.HolderConjugate p q]`, if `f n` converges weakly to `f₀`
   in `Lp ℝ p μ` and `g : Lp ℝ q μ`, then `∫ x, f n x * g x ∂μ → ∫ x, f₀ x * g x ∂μ`.
7. `tendsto_integral_mul_of_weakly_tendsto_of_tendsto` (**Item 7**):
   If moreover `g n → g₀` in `Lp ℝ q μ` norm, then `∫ x, f n x * g n x ∂μ → ∫ x, f₀ x * g₀ x ∂μ`
   (proved via `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakly_tendsto_of_tendsto`).

## What Mathlib or the Library Already Had

- **Mazur's lemma, tail form (`exists_tendsto_convexHull_tail_of_weakly_tendsto`):** Already in
  `lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean`. Used to derive `mem_of_weakly_tendsto`
  in 5 lines.
- **Reflexivity of products (`reflexive_prod`) and sequential Eberlein–Šmulian without separability (`exists_subseq_weakly_tendsto_of_reflexive`):**
  Already in `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean` and `ReflexiveGeneral.lean`.
  Combined with `weakly_tendsto_prod_iff` to prove `exists_subseq_weakly_tendsto_prod` without
  assuming separability.
- **Weak–strong pairing (`tendsto_apply_of_weakly_tendsto_of_tendsto`):** Already in
  `lean/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean`.
- **Order-closed topology on `Lp` (`Lp.coeFn_nonneg` and `OrderClosedTopology (Lp E p μ)`):**
  Already in Mathlib (`Mathlib.MeasureTheory.Function.LpOrder`), identifying
  `{f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)}` with `Set.Ici (0 : Lp ℝ p μ)` so `isClosed_nonnegCone`
  follows from `isClosed_Ici`.
- **Continuous bilinear `Lp` pairing (`ContinuousLinearMap.lpPairing` and `lpPairing_eq_integral`):**
  Already in Mathlib (`Mathlib.MeasureTheory.Function.Holder`). Applied to
  `B := (ContinuousLinearMap.mul ℝ ℝ).flip`, which induces a continuous linear map
  `Lp ℝ q μ →L[ℝ] StrongDual ℝ (Lp ℝ p μ)` for all `[ENNReal.HolderConjugate p q]` on an arbitrary
  measure space `(α, μ)`.

## What We Are Unsure Of

- Because `ContinuousLinearMap.lpPairing` in Mathlib is defined for any
  `[ENNReal.HolderConjugate p q]` on an arbitrary measure space `(α, μ)` (including `p = 1, q = ∞`
  as well as `1 < p < ∞`), we stated `tendsto_integral_mul_of_weakly_tendsto` and
  `tendsto_integral_mul_of_weakly_tendsto_of_tendsto` with `[ENNReal.HolderConjugate p q]` directly
  rather than adding extra `1 < p` and `p ≠ ∞` hypotheses that the proof does not use.
