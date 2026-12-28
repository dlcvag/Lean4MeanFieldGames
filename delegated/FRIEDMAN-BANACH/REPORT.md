# Report: `FRIEDMAN-BANACH`

## Summary

All six target results from Avner Friedman, *Foundations of Modern Analysis* (`Friedman1982.pdf`, Dover, 1982, Chapter 4) were read directly in the book and checked against `lean/AnalysisBase/FunctionalAnalysis/` and Mathlib:

- **4 results dropped as already proved in `lean/AnalysisBase/FunctionalAnalysis/`** under Brezis's numbering (`Theorem 4.5.2`, `Corollary 4.6.3`, `Corollary 4.8.7`, `Theorem 4.10.1`).
- **2 results stated, proved, and proposed** in `lean/AnalysisBase/FunctionalAnalysis/BanachComplements.lean` and `docs/proposals/FRIEDMAN-BANACH.md` (`Theorem 4.8.3`, `Theorem 4.10.3`).
- **0 results left unproved.**
- **0 new definitions introduced.**

---

## Stated and Proved (`lean/AnalysisBase/FunctionalAnalysis/BanachComplements.lean`)

1. **Friedman, Theorem 4.8.3 (printed p. 152)** — `AnalysisBase.FunctionalAnalysis.exists_dual_apply_eq_one_norm_eq_inv_infDist` (proposed note `Hahn-Banach-Distance-To-Subspace`):
   - For any normed space `E` over `𝕜` (`[RCLike 𝕜]`), any linear subspace `Y : Submodule 𝕜 E` (not assumed closed, and `E` not assumed complete), and any `x₀ : E` with `0 < Metric.infDist x₀ (Y : Set E)`, there exists `f : StrongDual 𝕜 E` satisfying `f x₀ = 1`, `‖f‖ = 1 / Metric.infDist x₀ (Y : Set E)`, and `∀ y ∈ Y, f y = 0`.
   - Proved by applying Mathlib's `exists_dual_vector` to `Submodule.Quotient.mk x₀` in the seminormed quotient `E ⧸ Y` (`QuotientAddGroup.norm_mk`), pulling back along `Y.mkQL`, rescaling by `(Metric.infDist x₀ (Y : Set E) : 𝕜)⁻¹`, and verifying the exact operator norm `1 / d` via `Submodule.Quotient.norm_mk_le` and `Metric.infDist_lt_iff`.
2. **Friedman, Theorem 4.10.3 (printed p. 159)** — `AnalysisBase.FunctionalAnalysis.isBounded_of_forall_dual_isBounded` (proposed note `Weakly-Bounded-Normed-Space`):
   - For any normed space `E` over `𝕜` (`[RCLike 𝕜]`, **without** `[CompleteSpace E]`) and any subset `B : Set E`, if `Bornology.IsBounded (f '' B)` for every `f : StrongDual 𝕜 E`, then `Bornology.IsBounded B`.
   - Unlike `AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual` in `OpenMappingCorollaries.lean` (which requires `[CompleteSpace E]`) and `AnalysisBase.FunctionalAnalysis.isBounded_range_of_weakly_tendsto` in `WeakConvergence.lean` (which applies only to weakly convergent sequences), this holds for arbitrary subsets of general (possibly incomplete) normed spaces by applying `banach_steinhaus` on the complete dual space `StrongDual 𝕜 E` to the canonical evaluation images under `NormedSpace.inclusionInDoubleDualLi 𝕜`.

---

## Already in the Library or Mathlib (Dropped)

1. **Friedman, Theorem 4.5.2 (printed p. 140)** (*Banach–Steinhaus strong limit of bounded linear operators*):
   - Already in `lean/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean` as `AnalysisBase.FunctionalAnalysis.exists_continuousLinearMap_of_tendsto_pointwise` (Brezis, Corollary 2.3, p. 33; proposed note `Pointwise-Limit-Of-Continuous-Linear-Maps` in `docs/proposals/FA-OPEN-MAPPING.md`), which proves uniform boundedness, existence of the continuous linear limit operator into a normed codomain, and the `liminf` operator-norm bound.
2. **Friedman, Corollary 4.6.3 (printed p. 143)** (*Equivalence of comparable complete norms on a vector space*):
   - Already in `lean/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean` as `AnalysisBase.FunctionalAnalysis.comparable_complete_norms_equivalent` (Brezis, Corollary 2.8, p. 35; proposed note `Comparable-Complete-Norms-Equivalent` in `docs/proposals/FA-OPEN-MAPPING.md`; also covers complex vector spaces directly via restriction of scalars to `ℝ`).
3. **Friedman, Corollary 4.8.7 (printed p. 153)** (*Nonzero continuous linear functional vanishing on a non-dense subspace*):
   - Already in `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean` as `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot` and `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_forall_dual_eq_zero` (Brezis, Corollary 1.8, p. 8; proposed note `Dense-Subspace-Iff-Annihilator-Trivial` in `docs/proposals/FA-ANNIHILATORS.md`), giving the full biconditional `Dense (F : Set E) ↔ ∀ f : StrongDual ℝ E, (∀ x ∈ F, f x = 0) → f = 0`.
4. **Friedman, Theorem 4.10.1 (printed p. 159)** (*If `X*` is separable, then `X` is separable*):
   - Already in `lean/AnalysisBase/FunctionalAnalysis/Separability.lean` as `AnalysisBase.FunctionalAnalysis.separableSpace_of_strongDual_separableSpace` and in `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean` as `AnalysisBase.FunctionalAnalysis.separableSpace_of_separableSpace_strongDual` (Brezis, Theorem 3.26, p. 73; proposed note `Separable-Dual-Implies-Separable` in `docs/proposals/FA-SEPARABILITY.md`).

---

## Left Unproved

None.

---

## New Definitions Requiring Owner Approval

None. All statements use existing Mathlib definitions (`RCLike`, `NormedAddCommGroup`, `NormedSpace`, `Submodule`, `StrongDual`, `Metric.infDist`, `Bornology.IsBounded`, `Set.image`).

---

## Uncertainties / Notes for Review

- **Scalar field (`RCLike 𝕜` vs `ℝ`):** Both theorems in `BanachComplements.lean` are stated over `{𝕜 : Type*} [RCLike 𝕜]` to match Friedman's Chapter 4 standing scalar field $\mathscr{F} \in \{\mathbb{R}, \mathbb{C}\}$ (matching `OrthogonalProjections.lean`, `FourierBestApproximation.lean`, and `HilbertBasisCountable.lean`). The four dropped results in `OpenMappingCorollaries.lean`, `Annihilators.lean`, and `Separability.lean` are stated over `ℝ` (following Brezis Chapters 1–6 and Section 14 of `plan.md`, "Real scalars come first. Other scalars wait for a use"). If complex-scalar counterparts of 4.5.2, 4.8.7, or 4.10.1 are ever needed by a paper, they can be generalized in place in those modules.
- **Verification:** `lake build AnalysisBase.FunctionalAnalysis.BanachComplements check_axioms`, `lake exe check_axioms AnalysisBase.FunctionalAnalysis.BanachComplements` (`OK (2 declarations)`), and `python3 tools/mfg.py check` all pass cleanly.
