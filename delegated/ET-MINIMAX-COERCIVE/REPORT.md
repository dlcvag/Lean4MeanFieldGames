# Report: `ET-MINIMAX-COERCIVE`

## Summary

All three target results from Ekeland and Témam, *Convex Analysis and Variational Problems* (1999),
Chapter VI, Section 2 (printed pp. 173–177, PDF pp. 188–192; PDF offset `+15`) have been stated and
proved without `sorry` or extra axioms in `lean/AnalysisBase/Convex/MinimaxCoercive.lean`
(`namespace AnalysisBase.Convex`), with matching signatures and mathematical discussion in
`docs/proposals/ET-MINIMAX-COERCIVE.md`.

## Results stated and proved

1. **`AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive`**
   (proposed note `Saddle-Point-Coercive-Reflexive`, Proposition VI.2.2, printed p. 173 / PDF
   p. 188): existence of a saddle point `(u_bar, p_bar) ∈ A × B` and the minimax equality
   `(L u_bar p_bar : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal)`
   for a real-valued convex–concave, lower–upper semicontinuous `L` on nonempty closed convex
   subsets `A ⊆ V` and `B ⊆ Z` of reflexive real normed spaces under pointwise coercivity in each
   variable (`∃ p₀ ∈ B, L(u, p₀) → +∞` and `∃ u₀ ∈ A, L(u₀, p) → -∞`).
2. **`AnalysisBase.Convex.minimax_min_sup_of_coercive_left`**
   (proposed note `Minimax-One-Sided-Coercive`, Proposition VI.2.3, printed p. 175 / PDF p. 190):
   existence of `u_bar ∈ A` attaining `⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)` together with
   `(⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal)` when `A` is bounded or
   `u ↦ L(u, p₀)` is coercive for some `p₀ ∈ B`.
3. **`AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive`**
   (proposed note `Saddle-Point-Weak-Coercive-Reflexive`, Proposition VI.2.4, printed pp. 176–177 /
   PDF pp. 191–192): existence of a saddle point `(u_bar, p_bar) ∈ A × B` and the minimax equality
   `(L u_bar p_bar : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal)`
   when `A` is bounded or `u ↦ L(u, p₀)` is coercive for some `p₀ ∈ B`, and `B` is bounded or
   `⨅ u ∈ A, (L u p : EReal) → -∞` as `‖p‖ → ∞` (`p ∈ B`).

## What Mathlib and the library already had

- **Mathlib (`Mathlib.Order.SaddlePoint`, `Mathlib.Topology.Sion`):**
  `IsSaddlePointOn`, `isSaddlePointOn_value`, `iSup₂_iInf₂_le_iInf₂_iSup₂`, and
  `Sion.exists_isSaddlePointOn` (saddle-point existence on compact convex subsets of real
  topological vector spaces), plus Mazur's weak-closure theorem `Convex.toWeakSpace_closure`.
- **`lean/AnalysisBase/Convex/`:**
  - `isSaddlePointOn_iff_primal_dual_optimal`, `von_neumann_minimax`, and `sion_minimax`
    (`Minimax.lean`, covering Proposition VI.1.2 and the compact case Proposition VI.2.1);
  - `exists_minimizer_of_reflexive` (`EkelandTemamBasics.lean`, Proposition II.1.2);
  - `exists_affine_minorant` (`Biconjugation.lean`, Hahn–Banach affine minorant for proper convex
    lower semicontinuous `EReal` functions).
- **`lean/AnalysisBase/FunctionalAnalysis/`:**
  - `closed_convex_bounded_weakly_compact` (`Kakutani.lean`);
  - `exists_subseq_weakly_tendsto_of_reflexive` (`ReflexiveGeneral.lean`, sequential
    Eberlein–Šmulian without separability);
  - `exists_tendsto_convexHull_tail_of_weakly_tendsto` (`WeakClosure.lean`, tail Mazur lemma).

None of Propositions VI.2.2, VI.2.3, or VI.2.4 (unbounded coercive minimax theorems in reflexive
spaces) was previously in Mathlib or the library.

## What was left out

Nothing was left out: all three propositions requested in `TASK.md` are stated and proved.

## New definitions requiring approval

**None.** No new public definitions (`def`, `structure`, `class`, or `abbrev`) were introduced.

## Notes and potential subtleties

- **Quadratic regularization in Proposition VI.2.3:** All three statements in Ekeland and Témam are
  true as written. In the book's proof of Proposition VI.2.3 (printed p. 175), `L` is perturbed
  linearly by `L_ε(u, p) = L(u, p) - ε ‖p‖`, which need not tend to `-∞` as `‖p‖ → ∞` when
  `p ↦ L(u₀, p)` grows linearly with slope `≥ ε`. Replacing `-ε ‖p‖` by `- (1 / (n + 1)) ‖p‖²` and
  bounding `p ↦ L(u₀, p)` above by a continuous affine functional via `exists_affine_minorant` makes
  the proof unconditional for every `n`.
- **Extended-real suprema and infima:** Partial suprema and infima are written in `EReal` (matching
  `sion_minimax` in `Minimax.lean`) rather than `ℝ` so unbounded suprema/infima are `⊤`/`⊥` instead
  of junk `0`.
