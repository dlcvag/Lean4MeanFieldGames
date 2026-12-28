# Brezis (2011): where each numbered result stands

Date: 13 November 2026. Companion file: `paper_registry/inventory/Brezis2011-map.csv` (one row for each of the 250 results in `Brezis2011-classified.csv`).

The state of a result is one of: `on-main` (a library declaration on `main` proves it, possibly in a restricted form that the `remark` column says), `unlanded` (proved in a finished packet clone that has not been merged), `mathlib` (Mathlib has the result as the book states it), `mathlib-partial` (Mathlib has a special case or a close variant), `missing`, `out-of-scope`. No row is `out-of-scope`.

The branch `feat/brezis-easy` was merged into `main` (commit `011a383`) while this file was being compiled, so its 17 results, packet `BREZIS-EASY`, are counted as `on-main`. The other packets were still unmerged when I last looked.

## (a) Counts by chapter

| Ch. | Title | on-main | unlanded | mathlib | mathlib-partial | missing | out-of-scope | total |
|---|---|---|---|---|---|---|---|---|
| 1 | The Hahn-Banach Theorems. Introduction to the Theory of Conjugate Convex Functions | 6 | 2 | 5 | 0 | 0 | 0 | 13 |
| 2 | The Uniform Boundedness Principle and the Closed Graph Theorem | 0 | 14 | 6 | 0 | 1 | 0 | 21 |
| 3 | Weak Topologies. Reflexive Spaces. Separable Spaces. Uniform Convexity | 11 | 12 | 8 | 0 | 2 | 0 | 33 |
| 4 | L^p Spaces | 13 | 11 | 9 | 0 | 0 | 0 | 33 |
| 5 | Hilbert Spaces | 3 | 3 | 7 | 0 | 4 | 0 | 17 |
| 6 | Compact Operators. Spectral Decomposition of Self-Adjoint Compact Operators | 2 | 6 | 4 | 0 | 1 | 0 | 13 |
| 7 | The Hille-Yosida Theorem | 1 | 0 | 0 | 0 | 9 | 0 | 10 |
| 8 | Sobolev Spaces and the Variational Formulation of Boundary Value Problems in One Dimension | 0 | 16 | 0 | 1 | 5 | 0 | 22 |
| 9 | Sobolev Spaces and the Variational Formulation of Elliptic Boundary Value Problems in N Dimensions | 0 | 0 | 0 | 7 | 30 | 0 | 37 |
| 10 | Evolution Problems: The Heat Equation and the Wave Equation | 0 | 0 | 0 | 0 | 14 | 0 | 14 |
| 11 | Miscellaneous Complements | 8 | 15 | 11 | 1 | 2 | 0 | 37 |
| | **Total** | **44** | **79** | **50** | **9** | **68** | **0** | **250** |

## (b) Chapter by chapter

**Chapter 1, The Hahn-Banach Theorems. Introduction to the Theory of Conjugate Convex Functions.** Done: the analytic and geometric Hahn-Banach forms and Krein-Milman are in Mathlib (1.1, 1.2, 1.6, 1.7, 1.13). On `main`: Corollaries 1.3 and 1.4 and Proposition 1.5 (BREZIS-EASY), the affine minorant (Proposition 1.10), Fenchel-Moreau (1.11) and Fenchel-Rockafellar (1.12). The density and annihilator results 1.8 and 1.9 are proved in FA-ANNIHILATORS, not merged. Nothing is missing.

**Chapter 2, The Uniform Boundedness Principle and the Closed Graph Theorem.** Done: Baire, Banach-Steinhaus, open mapping, closed graph and the left-inverse criterion 2.13 are in Mathlib. Proved in unmerged clones: Corollaries 2.3 to 2.5, 2.8, 2.11, Theorems 2.10 and 2.12 and the annihilator results 2.14 to 2.16 (FA-OPEN-MAPPING, FA-ANNIHILATORS, FA-MAZUR-COMPLEMENTS, FA-CLOSED-RANGE). Corollary 2.18 and Theorems 2.19 to 2.21 are proved only for bounded operators; the book treats unbounded, densely defined ones. Missing: Proposition 2.17, the adjoint of an unbounded operator.

**Chapter 3, Weak Topologies. Reflexive Spaces. Separable Spaces. Uniform Convexity.** On `main`: the weak and weak-* neighbourhood bases, weak convergence facts (3.5, 3.13), Mazur-type results (3.8, 3.9, the second only in sequential form), the sequential Eberlein-Smulian statement (3.18), closed subspaces of reflexive spaces (3.20), separable dual implies separable space (3.26), Milman-Pettis (3.31) and Radon-Riesz (3.32). Mathlib has Mazur (3.7), Banach-Alaoglu (3.16) and others. Twelve results are in unmerged clones (FA-WEAK-TOPOLOGY, FA-KAKUTANI, FA-KREIN-SMULIAN, FA-SEPARABILITY). Missing: the full Eberlein-Smulian theorem (3.19) and the adjoint of an unbounded operator (3.24).

**Chapter 4, L^p Spaces.** Mostly covered. On `main`: Holder, the dominated subsequence, reflexivity and duality of L^p on sigma-finite spaces, Young, the whole-space Kolmogorov-Riesz corollary, Egorov, a sequential Dunford-Pettis, the Riesz representation on C(K), and convolution smoothness (4.20). Mathlib has the Fubini, completeness, density and separability results. Unmerged: Beppo Levi and dominated convergence (4.1, 4.2), the convolution and support results 4.16 to 4.18, mollification 4.21 to 4.23, the local Kolmogorov-Riesz theorem and convolution compactness (4.26, 4.28), and the real, finite-measure Riesz-Thorin (4.32). Nothing is missing.

**Chapter 5, Hilbert Spaces.** On `main`: Stampacchia (5.6), countable Hilbert bases (5.11) and a Minty-Browder surjectivity theorem (5.16). Mathlib has the projection theorem, Riesz-Frechet, Banach fixed point, Hilbert sums and bases, and the von Neumann-Jordan theorem. Unmerged (HILBERT-PROJECTION): 5.1, 5.3, 5.8. Missing: the Kakutani, de Figueiredo-Karlovitz and Lindenstrauss-Tzafriri characterisations (5.13 to 5.15) and Carleson (5.17).

**Chapter 6, Compact Operators. Spectral Decomposition of Self-Adjoint Compact Operators.** On `main`: 6.2 and 6.5. Mathlib has closedness of compact operators, composition, the spectrum bounds and the self-adjoint spectral facts (6.1, 6.3, 6.7, 6.10). Unmerged: Schauder (6.4), the Fredholm alternative (6.6), the spectrum of a compact operator (6.8), spectral bounds for self-adjoint operators (6.9), the eigenbasis (6.11) and the Hilbert-Schmidt operator (6.12, one direction only), from FA-COMPACT-OPERATORS and FA-SPECTRAL-COMPACT. Missing: Krein-Rutman (6.13).

**Chapter 7, The Hille-Yosida Theorem.** Only the global Cauchy-Lipschitz-Picard theorem (7.3) is on `main` (BREZIS-EASY; ODE-PICARD is a second proof, unmerged). The rest of the chapter, maximal monotone operators, Yosida approximation and the Hille-Yosida theorem with its consequences (7.1, 7.2, 7.4 to 7.10), is missing and needs semigroup theory.

**Chapter 8, Sobolev Spaces and the Variational Formulation of Boundary Value Problems in One Dimension.** No result of the chapter is on `main` as stated for an interval. Sixteen are proved in unmerged clones, mostly for a bounded interval: continuous representatives, duality and translation characterisations, extension and density, embedding and compactness, Poincare, product and chain rules, zero boundary values, and the Dirichlet problem with its maximum principle (8.2 to 8.13, 8.15, 8.16, 8.19, 8.20). Missing: completeness, reflexivity and separability of W^{1,p}(I) (8.1), the negative-order dual (8.14), the general Sturm-Liouville and Neumann problems (8.17, 8.18, 8.21). The spectral decomposition (8.22) has only abstract pieces in Mathlib.

**Chapter 9, Sobolev Spaces and the Variational Formulation of Elliptic Boundary Value Problems in N Dimensions.** Nothing is proved as stated for a general open set. Torus and cylinder versions of the Sobolev-space structure, difference quotients, product and chain rules, Rellich and Poincare are on `main`, and C^1 versions of the Sobolev and Morrey inequalities, box reflections, traces and Poincare. Mathlib has the C^1 Gagliardo-Nirenberg-Sobolev estimate and the abstract Lax-Milgram and Fredholm results (seven mathlib-partial rows). A sibling project has some results (9.2, 9.4, 9.5, 9.7, 9.8, 9.14, 9.18, 9.19, 9.34) that are not in this library. The 30 missing rows include all regularity, maximum principle and Hopf results.

**Chapter 10, Evolution Problems: The Heat Equation and the Wave Equation.** Nothing. All 14 results (heat and wave equations, Lions theorems, parabolic regularity) are missing and need an evolution-equation framework.

**Chapter 11, Miscellaneous Complements.** On `main`: complex Hilbert projection and Lax-Milgram (11.26, 11.29), polynomial spectral mapping (11.32), the numerical range (11.33, without Toeplitz-Hausdorff convexity), compact normal operators (11.36), isometries (11.37), and l^p reflexivity and duality (11.15, 11.18, in the L^p form for the counting measure). Mathlib has the finite-dimensional facts, quotient completeness, the complex Hahn-Banach and spectrum results. Unmerged: finite codimension (11.3, 11.4, 11.6, 11.7), quotients (11.9 to 11.12), annihilator dimensions (11.13, 11.14), sequence spaces (11.16, 11.17, 11.19 to 11.21). Missing: complex Fenchel-Moreau (11.25) and complex Stampacchia (11.28).

## (c) Missing and mathlib-partial results

There are 77 such results (68 missing, 9 mathlib-partial). The `easy` column of the CSV marks each `yes`, `maybe` or `no`; my judgements are rough, and I did not try any proof.

### A short argument or a small extension of existing work (`yes` or `maybe`)

These follow from results already on `main`, in a clone, or in Mathlib, or are an interval or torus case of something that exists; `maybe` means I could not rule out a long argument.

Proposition 8.1 (p. 203), Proposition 8.17 (p. 225), Proposition 8.18 (p. 226), Proposition 8.21 (p. 230), Theorem 8.22 (p. 231), Proposition 9.1 (p. 264), Theorem 9.2 (p. 265), Proposition 9.3 (p. 267), Proposition 9.4 (p. 269), Proposition 9.5 (p. 270), Corollary 9.8 (p. 277), Theorem 9.9 (p. 278), Corollary 9.10 (p. 281), Theorem 9.12 (p. 282), Proposition 9.18 (p. 289), Corollary 9.19 (p. 290), Proposition 11.25 (p. 363), Proposition 11.28 (p. 365), Proposition 11.34 (p. 369) [yes].

### New theory

- **Unbounded operators and semigroups:** Proposition 2.17 (p. 45), Theorem 3.24 (p. 72), Proposition 7.1 (p. 181), Proposition 7.2 (p. 182), Theorem 7.4 (p. 185), Theorem 7.5 (p. 191), Proposition 7.6 (p. 193), Theorem 7.7 (p. 194), Theorem 7.8 (p. 197), Theorem 7.9 (p. 197), Theorem 7.10 (p. 198).
- **Deep Banach-space or harmonic-analysis results:** Theorem 3.19 (p. 70), Theorem 5.13 (p. 144), Theorem 5.14 (p. 144), Theorem 5.15 (p. 145), Theorem 5.17 (p. 146), Theorem 6.13 (p. 170).
- **General-domain Sobolev spaces (traces, extension, embeddings, negative spaces):** Proposition 8.14 (p. 219), Proposition 9.6 (p. 270), Theorem 9.7 (p. 272), Corollary 9.11 (p. 281), Corollary 9.13 (p. 283), Corollary 9.14 (p. 284), Corollary 9.15 (p. 285), Theorem 9.16 (p. 285), Theorem 9.17 (p. 288), Proposition 9.20 (p. 291).
- **Elliptic PDE on domains (Lax-Milgram realisations, regularity, maximum principles, Hopf):** Theorem 9.21 (p. 292), Proposition 9.22 (p. 293), Theorem 9.23 (p. 295), Proposition 9.24 (p. 297), Theorem 9.25 (p. 298), Theorem 9.26 (p. 299), Theorem 9.27 (p. 307), Corollary 9.28 (p. 308), Proposition 9.29 (p. 309), Proposition 9.30 (p. 310), Theorem 9.31 (p. 311), Theorem 9.32 (p. 316), Theorem 9.33 (p. 317), Theorem 9.34 (p. 318), Theorem 9.35 (p. 319), Theorem 9.36 (p. 320), Corollary 9.37 (p. 320).
- **Parabolic and hyperbolic PDE:** Theorem 10.1 (p. 326), Theorem 10.2 (p. 328), Theorem 10.3 (p. 333), Theorem 10.6 (p. 334), Theorem 10.7 (p. 336), Theorem 10.8 (p. 336), Theorem 10.9 (p. 341), Theorem 10.10 (p. 342), Theorem 10.11 (p. 342), Theorem 10.12 (p. 342), Theorem 10.13 (p. 343), Theorem 10.14 (p. 345), Corollary 10.4 (p. 333), Corollary 10.5 (p. 334).

## (d) Corrections to the inventory

I found no `where` entry naming a Mathlib declaration that does not exist: every name I looked up is in the Mathlib sources, although some are protected theorems or instances that my first name search missed (`spectrum.isCompact`, `spectrum.nonempty`, `TopologicalSpace.SecondCountableTopology.to_separableSpace`, `InnerProductSpaceable.to_uniformConvexSpace`, `LinearEquiv.continuous_symm`). Entries that name a declaration which exists but does not state the result:

- Theorem 4.25: `ArzelaAscoli.isCompact_closure_of_isClosedEmbedding` (Mathlib/Topology/UniformSpace/Ascoli.lean:474) is the general `UniformOnFun` form, not the statement for C(K) with the sup norm. The branch report names `BoundedContinuousFunction.arzela_ascoli₂` instead, which I did not open. The book form is now on `main` (BREZIS-EASY).
- Theorems 3.17 and 3.23: `NormedSpace.isCompact_closure_of_isBounded` (Mathlib/Analysis/Normed/Module/DoubleDual.lean:145) needs the extra hypothesis that the closure in the bidual lies in the range of the canonical embedding. It is a building block, not Kakutani or Corollary 3.23.
- Proposition 8.4: `LipschitzWith.memLp_lineDeriv` and `LipschitzWith.integral_lineDeriv_mul_eq` are about globally Lipschitz functions on R^n (Rademacher), not about W^{1,infinity}(I) being the Lipschitz functions. Theorem 8.2: `intervalIntegral.integral_eq_sub_of_hasDerivAt` is the classical fundamental theorem of calculus and does not give the continuous representative of a Sobolev function.
- Theorem 3.18: `WeakDual.isSeqCompact_closedBall` needs a separable E; the book assumes reflexivity. The library now has the reflexive statement (`exists_subseq_weakly_tendsto_of_reflexive`).
- Theorems 3.28 and 3.29: Mathlib (`WeakDual.metrizable_of_isCompact`) has only the implication from separability to metrisability; the equivalence is in FA-SEPARABILITY (unmerged).
- Theorem 6.5: the better name is `FiniteDimensional.of_isCompact_closedBall₀` (Mathlib/Analysis/Normed/Module/FiniteDimension.lean:468), which states the book result; the listed `FiniteDimensional.of_isCompactOperator_id` exists too.
- Theorem 4.13: `MeasureTheory.Lp.SecondCountableTopology` needs `IsSeparable mu` and a separable codomain, which is not the book's hypothesis of a countably generated sigma-algebra.
- Theorem 4.31: `RealRMK.integral_rieszMeasure` is the positive-functional case only; the signed theorem on a compact metric space is on `main` (`signed_riesz_representation`).
- Theorem 5.16: the inventory said the whole-space surjectivity was not available; `AnalysisBase.Monotone.browder_minty_surjective` (lean/AnalysisBase/Monotone/BrowderMinty.lean:33) is now on `main`.
- Many inventory statuses are out of date because of the packets and the merge; the CSV supersedes them. Several inventory rows listed as `sibling` (Theorems 3.22, 4.22) are proved here in packets FA-KAKUTANI and LP-MOLLIFICATION.
- A correction to the book, not to the inventory: Proposition 11.32, equation (21), fails for a constant polynomial when the operator has no eigenvalue (BREZIS-EASY report, right shift on l^2). The Lean statement requires a polynomial of positive degree.

## How this was made

This file and the CSV were compiled by an agent from the inventory, the vault notes and Lean files on `main`, the `REPORT.md`, `packet.toml` and Lean files of the 34 packet clones, the `feat/brezis-easy` worktree (merged into `main` during the run), and the Mathlib sources. Nothing was compiled and no Lake or Lean command was run. `unlanded` rows rely on each packet's own report and on the Brezis labels in its docstrings; I checked that the named declarations exist in the clone, not that they build. Packets citing other books (LP-BITING-YOUNG, LP-LUSIN, LP-MARCINKIEWICZ, LP-MAXIMAL-FUNCTION, LP-ESSENTIAL-ENVELOPE, LIPSCHITZ-WEAK-DERIVATIVES, MEASURES-PROKHOROV) contribute no row. For `mathlib` rows I confirmed that the declaration exists and opened the statement for about fifteen of them; for the others the evidence column gives only the location of the name, and for `missing` rows the evidence is the inventory's own search. Statements on `main` were read from docstrings and notes, not re-derived. The `easy` judgements are guesses.
