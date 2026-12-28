# Fidelity comparison: Preannihilator-Dimension-Codimension

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: nothing relevant; the Statement and the Lean are unchanged and the Fidelity section does not mention the convention. The earlier objection still stands.

## Source premises (reconstructed before reading the Lean)

Brezis, Proposition 11.14, printed p. 356 (PDF 371, read; offset 15 confirmed). E Banach, N a closed subspace of E', N-perp = {x in E : pairing of f with x is 0 for all f in N}. Statement: dim N < infinity if and only if codim N-perp < infinity, and IN THAT CASE dim N = codim N-perp. It is also true that dim N-perp <= codim N, but one may have dim N-perp < codim N < infinity (example: N the kernel of an element xi of E'' not in E, a hyperplane with N-perp = {0}). The equality of dimensions is asserted only when finite.

## Binder table (preannihilator_finiteDimensional_and_finrank_eq)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace R, CompleteSpace | source | Real Banach space. |
| N : Submodule R (StrongDual R E), hN : IsClosed N | source | N a closed subspace of E'. |
| Nperp : Submodule R E with hNperp characterizing membership | typing | Names the preannihilator by its defining property. |
| conclusion 1a: FiniteDimensional N iff FiniteDimensional (E / Nperp) | source | dim N < infinity iff codim N-perp < infinity. |
| conclusion 1b: finrank N = finrank (E / Nperp), unconditional | excess | Brezis asserts the equality only in the finite case. Module.finrank is 0 for an infinite-dimensional space, so for infinite-dimensional N the Lean equation says 0 = 0 and the printed Statement, read as mathematics, claims equality of infinite dimensions. |
| conclusion 2: FiniteDimensional (E' / N) implies FiniteDimensional Nperp and finrank Nperp <= finrank (E' / N) | source | The finite-codimension case of dim N-perp <= codim N, a genuine integer inequality (nothing to prove when the codimension is infinite). |

## Constants and witnesses

No constants.

## Traps

- Junk values: `finrank` in conclusion 1b. The Statement writes finrank_R(N) = finrank_R(E / N-perp) as a second unconditional conjunct and never says that finrank is the dimension only when finite. Read as mathematics with cardinal dimension it is false in the infinite case. Counterexample: E = l^1(Gamma) with Gamma of cardinality continuum, N = E' = l^infinity(Gamma), closed. Then N-perp = {0}, E / N-perp = E, of Hamel dimension continuum, while l^infinity(Gamma) has cardinality at least 2^continuum, so dim N is strictly larger than dim E / N-perp. The Lean equation holds only because both finranks are 0.
- Vacuity: N = {0} gives N-perp = E and both sides 0. Non-vacuous for every E. Closedness of N is printed in the source though the Lean conclusion may not need it.
- Mathlib restatement: no.

Verdict: FAIL

Reasons: the printed Statement and the Lean assert finrank N = finrank (E / N-perp) with no finiteness condition, which is true only by the convention finrank = 0 for infinite-dimensional spaces; the source asserts it only "in that case" (when finite). Smallest fix: change the Lean and the Statement to "if N is finite-dimensional then finrank N = finrank (E / N-perp)" (equivalently, under FiniteDimensional N), keeping the iff of finite-dimensionality and the second assertion as they are.
