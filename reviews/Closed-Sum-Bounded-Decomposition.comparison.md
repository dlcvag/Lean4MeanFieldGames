# Fidelity comparison: Closed-Sum-Bounded-Decomposition

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Statement or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 2.10, printed p. 37 (PDF p. 52; offset PDF = printed + 15, confirmed at printed 6/PDF 21, 46/PDF 61, 86/PDF 101). Text layer used. Real scalars (Preface).

Hypotheses: E a Banach space; G and L closed linear subspaces of E such that G + L is closed. Conclusion (13): there is a constant C >= 0 such that every z in G + L can be written z = x + y with x in G, y in L, norm(x) <= C norm(z) and norm(y) <= C norm(z). The constant depends on E, G, L only, not on z; it is quantified before z. The proof is by the open mapping theorem for the sum map G x L -> G + L.

## Statement of the note against the source

The note: E a real Banach space, G and L closed subspaces with G + L closed; there exists C >= 0 such that for every z in G + L there are x in G, y in L with z = x + y and both norms bounded by C norm(z). Identical to the source including the order of quantifiers (C before z). Standalone, LaTeX only.

## Lean (`exists_decomposition_norm_le_of_isClosed_add`)

`∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ G + L, ∃ x ∈ G, ∃ y ∈ L, z = x + y ∧ ‖x‖ ≤ C * ‖z‖ ∧ ‖y‖ ≤ C * ‖z‖`, with `G + L : Submodule ℝ E` the sum submodule (same as `G ⊔ L`), closedness hypotheses for G, L and G + L in the norm topology.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, [NormedAddCommGroup E] | typing | Banach space E |
| [NormedSpace ℝ E] | standing | real scalars |
| [CompleteSpace E] | source | E Banach |
| G L : Submodule ℝ E | source | linear subspaces |
| hG : IsClosed G | source | G closed |
| hL : IsClosed L | source | L closed |
| hGL : IsClosed (G + L) | source | G + L closed |
| conclusion (C >= 0, quantifier order, decomposition and both bounds) | source | formula (13) |

## Constants and witnesses

C is a single real constant, existentially quantified before z (so independent of z), with 0 <= C, exactly as in the source. The decomposition (x, y) depends on z, as in the source; it is not claimed unique, and it is not claimed linear or continuous in z. Matches.

## Traps

- Junk values: none. For z = 0 the bounds force x = y = 0 only through the existential choice, fine since 0 = 0 + 0.
- Topology: all closedness is in the norm topology of E (needed so G, L, G + L are Banach spaces for the open mapping theorem). Correct.
- Vacuity: satisfiable (G = L = E, or G, L with G + L finite-dimensional or closed by complementarity). The hypothesis that G + L is closed is not automatic in infinite dimensions (that is the point of the theorem), so the statement is not trivial.
- Strength: both bounds are required and given; the case "only norm(x) bounded" would be weaker and is not what is stated.
- Mathlib restatement: borderline. The proof is about 25 lines: set up the continuous linear sum map G x L -> G + L, show surjectivity, apply `ContinuousLinearMap.exists_preimage_norm_le` (Mathlib's open mapping bound), and project. This is the book's own proof, one Mathlib lemma plus the setup; not a direct restatement of a single Mathlib theorem, so I would not require `restates_mathlib`.
- Standalone: yes.

Verdict: PASS. Hypotheses, quantifier order, constant dependence and both bounds match Theorem 2.10.
