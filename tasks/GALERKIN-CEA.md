# First task for Part IC: Galerkin approximation and Céa's theorem

The task record is `tasks/GALERKIN-CEA.toml`. This task is for a person, not a delegated agent packet.

## Why this first

It needs no mesh and no Sobolev space, so it tests the whole route (setup, a branch, the gates, a pull request) on short proofs. Everything later in the part uses it: an error estimate for a finite element method is Céa's theorem followed by an interpolation estimate.

## Source

Brenner and Scott, *The Mathematical Theory of Finite Element Methods*, third edition, Sections 2.5 to 2.8 (printed pages 56 to 65; the printed page is the PDF page minus 14). The labels below for Sections 2.7 and 2.8 were checked against the book on 21 November 2026. Section 2.5 was not read for this draft: take its labels from the book.

## Lax–Milgram is already proved: don't prove it again

The library and Mathlib already have the Lax–Milgram theorem (Brenner and Scott, Theorem 2.7.7, p. 62) in several forms. Use them, and don't restate or re-prove it:

| Form | Lean | Note |
|---|---|---|
| The equivalence `H ≃L[ℝ] H` of a coercive form | `IsCoercive.continuousLinearEquivOfBilin` (Mathlib, `Mathlib.Analysis.InnerProductSpace.LaxMilgram`) | |
| A closed convex set `K`, real coercive form, not symmetric; Lax–Milgram is `K = H` | `AnalysisBase.Monotone.existsUnique_stampacchia` (`lean/AnalysisBase/Monotone/Stampacchia.lean`) | `Stampacchia` |
| Symmetric form, solution equal to the energy minimizer (Brezis, Corollary 5.8) | `AnalysisBase.FunctionalAnalysis.lax_milgram_energy_minimizer` (`lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean`) | `Lax-Milgram-Energy-Minimizer` |
| Sesquilinear form over `ℝ` or `ℂ` with an explicit constant `c * ‖x‖ ^ 2 ≤ ‖B x x‖` (Friedman, Theorem 6.2.7) | `AnalysisBase.FunctionalAnalysis.existsUnique_sesquilinear_lax_milgram` (`lean/AnalysisBase/FunctionalAnalysis/SeparableHilbert.lean`) | `Sesquilinear-Lax-Milgram` |
| Complex Hilbert space (Brezis, Proposition 11.29) | `AnalysisBase.FunctionalAnalysis.bijective_of_norm_inner_ge` (`lean/AnalysisBase/FunctionalAnalysis/ComplexHilbert.lean`) | `Lax-Milgram-Complex-Coercive-Modulus` |

The projection onto a closed convex set is in `lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean`.

## Results, in order

1. **The a priori bound, Remark 2.7.11, p. 62.** With the coercivity constant explicit: if `α > 0` and `α * ‖v‖ ^ 2 ≤ a v v` for all `v`, and `a u v = F v` for all `v`, then `‖u‖ ≤ ‖F‖ / α`. This is the one piece of Section 2.7 the library lacks, because `IsCoercive` hides `α` in an existential.
2. **The Galerkin problem, Corollaries 2.7.12 and 2.7.13, p. 63.** For a closed subspace `V_h`, there is a unique `u_h ∈ V_h` with `a u_h v = F v` for all `v ∈ V_h`, and `‖u_h‖ ≤ ‖F‖ / α`. Remark 2.7.14 matters for the statement: `V_h` is any closed subspace, not a finite-dimensional one. Derive existence from the results above (for instance `existsUnique_stampacchia` with `K = V_h`, or Lax–Milgram on `V_h` as a Hilbert space), not by a new proof.
3. **Galerkin orthogonality, (2.8.3), p. 64.** `a (u - u_h) v = 0` for all `v` in `V_h`.
4. **Theorem 2.8.1 (Céa), p. 64.** `‖u - u_h‖ ≤ (C / α) * ‖u - v‖` for every `v` in `V_h`, and so with the infimum over `V_h` (`Metric.infDist`).
5. **The symmetric case, Section 2.5 and Remark 2.8.5.** For symmetric `a`, the Galerkin solution is the best approximation of `u` in the energy norm `v ↦ √(a v v)`, and the constant improves to `√(C / α)`.

Results 3 to 5 are the new content of the task. Nothing like them is in the library yet.

## Where it goes

- `lean/NumericsBase/Galerkin/Galerkin.lean`: results 1 and 2.
- `lean/NumericsBase/Galerkin/Cea.lean`: results 3 to 5.
- `docs/proposals/GALERKIN-CEA.md`: for each result, a note name, a readable statement, the book's label and page, and the exact Lean signature.

## Setting

A real Hilbert space `V` (`[NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]`), a continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`, and `F : StrongDual ℝ V`. Take `V_h : Submodule ℝ V` with `IsClosed (V_h : Set V)`. Make the constants explicit rather than using `IsCoercive`: assume `0 < α` with `α * ‖v‖ ^ 2 ≤ a v v` for all `v`, and `|a u v| ≤ C * ‖u‖ * ‖v‖` for all `u` and `v`. Where a library result asks for `IsCoercive a`, it follows from the explicit `α`.

Search Mathlib and `lean/` again before each result: the table above was written from a search, not a full reading.

## Done means

- Both modules build, `lake exe check_axioms` passes on each, and `python3 tools/mfg.py check` passes.
- No `sorry`, no new axioms, no metaprogramming.
- Each theorem's docstring gives the book's label and printed page, and says how the Lean differs from the book's wording.
- A pull request from a branch such as `lourenco/galerkin-cea`, listing any new definitions.

## What comes next

The same two theorems for monotone operators (the Galerkin method for a variational inequality, from the results in `lean/AnalysisBase/Monotone/`), and then the first complete error estimate: Céa's theorem with the P1 interpolation results already in `lean/NumericsBase/FiniteElements/`.
