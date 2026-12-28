# Report: `UPSTREAM-CANDIDATES`

## What I Did

1. **Verified branch and isolated clone:** Confirmed `git branch --show-current` printed `work/UPSTREAM-CANDIDATES` in `~/WorkLocal/lean4mfg/delegated/UPSTREAM-CANDIDATES`.
2. **Audited all proved `lean/AnalysisBase/` modules across `main` and unlanded `mfg.py watch` branches:**
   - Inspected `python3 tools/mfg.py watch` (both in the worker clone at `7abfea2` and against current `main` in the main repository, distinguishing `[main-base]`, `[main]` landed since `7abfea2`, and `[unlanded: work/<ID>]` branches).
   - Extracted public declarations, line counts, and imports across over 140 `lean/AnalysisBase/` modules, separating general mathematics from `Spec/`-coupled torus, cylinder, $BV$, and MFG-growth modules.
3. **Checked pinned Mathlib (`v4.35.0`), upstream Mathlib `master` (`mathlib4_docs` / GitHub), and `TauCeti`:**
   - Verified exact nearby Mathlib files and declarations in `.lake/packages/mathlib/Mathlib` and checked upstream `leanprover-community/mathlib4` via web search.
   - Filtered out results already present in Mathlib (`Prokhorov.lean`, `Topology/Sion.lean`, `Egorov.lean`, `UniformIntegrable.lean`'s Vitali theorem, `Analysis/Calculus/Rademacher.lean`'s `LipschitzWith.ae_differentiableAt`, `LaxMilgram.lean`, etc.) and flagged parallel developments in `TauCeti` (`MinkowskiIntegral`, `Lp/Duality`, `Lp/Convolution`, `Convex/FenchelMoreau`, `Marcinkiewicz`, `RieszThorin`) so upstreaming PRs can be coordinated without duplicating effort.
4. **Wrote `docs/UPSTREAM_CANDIDATES.md`:** Ranked 24 candidate groups into 3 priority tiers, giving for each its exact declaration names, source file(s) and branch status, nearby Mathlib declarations, required Mathlib-style adaptations, and PR size estimates, followed by an appendix of excluded modules.

## What Surprised Me

- **Explicit `#1 TODO` match in `Mathlib/Analysis/Convex/Uniform.lean`:** Line 24 of `Mathlib/Analysis/Convex/Uniform.lean` explicitly lists `* Milman-Pettis` as its top `TODO`, which `AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace` (`ReflexiveGeneral.lean`, already on `main`) proves cleanly in ~200 lines! Combined with `Lp/Clarkson.lean` and `Lp/ClarksonSecond.lean` (`uniformConvexSpace_lp`), it also yields `Lp` reflexivity on arbitrary (even non-`σ`-finite) measure spaces.
- **"One-step-short" bridges in Mathlib:** Several Mathlib modules stop literally one lemma before a major theorem that `lean/AnalysisBase/` completes — e.g., `Mathlib/Analysis/Convolution.lean` proves `eLpNorm_convolution_integrand_le` right before Young's convolution inequality (`Lp/Young.lean`), and `Mathlib/Analysis/InnerProductSpace/Spectrum.lean` proves `orthogonalComplement_iSup_eigenspaces_eq_bot` and finite-dimensional `eigenvectorBasis` right before the infinite-dimensional `HilbertBasis` diagonalization (`SpectralCompact.lean`).
- **Hidden pure-Mathlib gem inside `BoundedVariation/`:** `BoundedVariation/SignedDisintegration.lean` (174 lines on `main`) has zero `Spec` imports and proves a completely general disintegration theorem for `SignedMeasure (T × X)` on `[StandardBorelSpace T]`.

## What I'm Unsure Of

1. **Active unmerged PRs on `mathlib4` / `Carleson`:** For harmonic-analysis candidates in Tier 3 (`Marcinkiewicz.lean`, `RieszThorin.lean`, and any `MaximalFunction.lean` corollary), the `Carleson` project and `TauCeti` actively upstream to `mathlib4`; checking open `awaiting-review` PRs on `leanprover-community/mathlib4` right before opening a PR is advisable.
2. **Design conventions for reflexivity and Fenchel conjugation:** Before upstreaming Rank #1 (`ReflexiveGeneral.lean`) or Rank #23 (`Biconjugation.lean` / `FenchelRockafellar.lean`), Mathlib reviewers on Zulip will likely want to agree on whether reflexivity should be a `Prop` typeclass `[IsReflexive 𝕜 E]` (vs `Function.Surjective (inclusionInDoubleDual 𝕜 E)`) and on the canonical signature of the Legendre–Fenchel conjugate.
