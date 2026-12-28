# Report: `TRAN-FRECHET-DIFFERENTIALS`

## Summary

Stated Definition 1.7 (`chapter1-HJ.tex`, lines 392–399) and proved Proposition 1.10(a)–(c) (`chapter1-HJ.tex`, lines 491–507) from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, together with the equivalence between the `ε`-predicate definitions and the book's `Filter.limsup` / `Filter.liminf` formulation in `EReal`.

## Files Created

- `lean/AnalysisBase/Convex/FrechetDifferentials.lean` (namespace `AnalysisBase.Convex`)
- `docs/proposals/TRAN-FRECHET-DIFFERENTIALS.md`
- `delegated/TRAN-FRECHET-DIFFERENTIALS/REPORT.md`

## What Was Stated and Proved

1. **Definition 1.7** (`chapter1-HJ.tex`, lines 392–399):
   - Reused `AnalysisBase.Convex.IsSupergradient` (`lean/AnalysisBase/Convex/SemiconcaveSupergradients.lean`, line 43) for membership in `D⁺u(x)`.
   - Added `AnalysisBase.Convex.IsSubgradient` (mirror predicate for `D⁻u(x)`), `AnalysisBase.Convex.frechetSuperdiff` (`D⁺u(x)`), and `AnalysisBase.Convex.frechetSubdiff` (`D⁻u(x)`), clearly distinguished in name and docstrings from `AnalysisBase.Convex.subdifferential` (the global convex-analysis subdifferential in `Spec/Convex/Basic.lean`, line 30).
2. **Proposition 1.10(a)** (`chapter1-HJ.tex`, lines 491–495):
   - `isSupergradient_iff_neg_isSubgradient_neg`
   - `frechetSuperdiff_eq_neg_frechetSubdiff_neg`: `frechetSuperdiff u x = -frechetSubdiff (fun y => -u y) x`.
3. **Proposition 1.10(b)** (`chapter1-HJ.tex`, lines 491–496):
   - `convex_frechetSuperdiff`: `Convex ℝ (frechetSuperdiff u x)`.
   - `convex_frechetSubdiff`: `Convex ℝ (frechetSubdiff u x)`.
4. **Proposition 1.10(c)** (`chapter1-HJ.tex`, lines 497–498, with `[CompleteSpace E]`):
   - `frechetSuperdiff_eq_singleton_of_hasGradientAt` (building on `eq_of_isSupergradient_of_hasGradientAt`)
   - `frechetSubdiff_eq_singleton_of_hasGradientAt`
   - `frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt`
   - `frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient`
5. **Equivalence with the `EReal` `limsup`/`liminf` definition**:
   - `isSupergradient_iff_limsup_ereal_le_zero`
   - `isSubgradient_iff_zero_le_liminf_ereal`

## What Mathlib or the Library Already Had

- `AnalysisBase.Convex.IsSupergradient` and `AnalysisBase.Convex.eq_of_isSupergradient_of_hasGradientAt` in `lean/AnalysisBase/Convex/SemiconcaveSupergradients.lean` (lines 43 and 150) were reused directly.
- `AnalysisBase.Convex.subdifferential` (`Spec/Convex/Basic.lean`, line 30) is the global convex subdifferential, a different notion.
- Mathlib has `HasGradientAt`, `gradient`, `EReal.limsup_neg`, `Filter.limsup_le_of_le`, and `Filter.eventually_lt_of_limsup_lt`, but no Fréchet sub- or superdifferential definitions or Proposition 1.10.

## Deviation from the Book's Proof

- **Proposition 1.10(c)** (`chapter1-HJ.tex`, lines 514–537): Tran's proof passes through Theorem 1.8 (`thm:subdifferential-equiv`, lines 403–407, touching `C¹` test functions `φ, ψ`), which assumes `f` is continuous and is in a separate packet. Instead, following `TASK.md` (which points to `eq_of_isSupergradient_of_hasGradientAt`), we proved both directions directly from the `ε`-definitions of `IsSupergradient` and `IsSubgradient`: if `p ∈ D⁺u(x)` and `q ∈ D⁻u(x)`, subtracting the two `ε/2`-inequalities yields `⟪q - p, h⟫ ≤ ε ‖h‖` near `0` for all `ε > 0`, forcing `q = p`, and then the two `ε`-inequalities give `HasGradientAt u p x` directly. This requires no continuity assumption on `u`, matching the statement of Proposition 1.10(c).

## Misprints Found

- Note on `chapter1-HJ.tex`, lines 491–538: Proposition 1.10(c) does not assume continuity of `f` (only part (d) assumes `f ∈ C(Ω)`), while the book's proof of (c) invokes Theorem 1.8 which assumes continuity. The statement of (c) is true as written without continuity, and our direct proof proves it without continuity. No misprint was found in the statement of Definition 1.7 or Proposition 1.10(a)–(c).

## New Definitions (Needing Owner Approval)

- `AnalysisBase.Convex.IsSubgradient` in `lean/AnalysisBase/Convex/FrechetDifferentials.lean`
- `AnalysisBase.Convex.frechetSuperdiff` in `lean/AnalysisBase/Convex/FrechetDifferentials.lean`
- `AnalysisBase.Convex.frechetSubdiff` in `lean/AnalysisBase/Convex/FrechetDifferentials.lean`

## What Is Left

Nothing for this packet (Proposition 1.10(d) is a separate packet as instructed).

## Verification

- `lake build AnalysisBase.Convex.FrechetDifferentials check_axioms`: passed with no errors or warnings (other than the standard `import Mathlib` module-system notice).
- `lake exe check_axioms AnalysisBase.Convex.FrechetDifferentials`: `check_axioms: OK (35 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (16853 declarations in 693 modules)`, `check_axioms: OK (13252 declarations)`, both PDFs built, `coherence: 686 notes, 0 problems`).

## Uncertainties

None.
