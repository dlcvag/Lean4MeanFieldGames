# Fidelity comparison: Fredholm-Alternative

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis (2011), Theorem 6.6 (Fredholm alternative), printed p. 160 (PDF 175), proof on pp. 160-162. Standing assumption of Chapter 6 (printed p. 156, Section 6.1): E and F are Banach spaces; a compact operator is a bounded T whose image of the closed unit ball B_E has compact closure; K(E) = K(E, E). T' denotes the Banach adjoint E' to E'; N(.) is the kernel, R(.) the range; for a subspace of E', N^perp is the set of x in E annihilated by every f in the subspace (Section 2.6 convention).

Theorem 6.6: T in K(E). Then (a) N(I - T) is finite-dimensional; (b) R(I - T) is closed, and R(I - T) = N(I - T')^perp; (c) N(I - T) = {0} iff R(I - T) = E; (d) dim N(I - T) = dim N(I - T'). (T' is compact by Schauder's theorem, so N(I - T') is finite-dimensional too, by (a) applied to T'.)

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace over R, CompleteSpace | standing | Chapter 6 fixes E Banach. |
| T : E to E continuous linear (E →L[R] E) | source | T in L(E), the bounded operators. |
| hT : IsCompactOperator T | source | T in K(E). For a continuous linear map between normed spaces, Mathlib's "some neighbourhood of 0 has relatively compact image" is equivalent to "T(B_E) has compact closure" (the unit ball is such a neighbourhood and every neighbourhood contains a multiple of it). |
| Conclusion (a): FiniteDimensional ker(id - T) | source | 6.6(a). |
| Conclusion (b1): IsClosed range(id - T) | source | 6.6(b). |
| Conclusion (b2): range(id - T) = orthogonalBilin (topDualPairing R E) ker(id - precomp T) | source | In Mathlib `S.orthogonalBilin B = {y | for all x in S, B x y = 0}` for B = topDualPairing, (f, x) to f x, with S the kernel in E'. So the right side is {x in E | f x = 0 for all f in ker(I - T')}, exactly N(I - T')^perp. `precomp T : f to f ∘ T` is the Banach adjoint. The identity on StrongDual is the identity of E'. |
| Conclusion (c): Injective (id - T) iff Surjective (id - T) | source | 6.6(c): N(I - T) = {0} iff R(I - T) = E. |
| Conclusion (d): finrank ker(id - T) = finrank ker(id - precomp T) | source | 6.6(d). |

## Constants and witnesses

No constants or witnesses; four assertions about the fixed operator. Matches the source.

## Traps

- Junk values: finrank is 0 for infinite-dimensional spaces. Here both kernels are finite-dimensional (the first by (a), the second by (a) applied to the compact adjoint T', Schauder, whose compactness is also a project challenge), so the equation in (d) is a genuine equality of finite numbers, not 0 = 0. The Lean statement does not itself assert finite-dimensionality of ker(I - T'), but that follows, so no junk equality is possible.
- Closure topology: "closed" is norm-closed in E; the dual is only used as the annihilator. Correct.
- Vacuity: hypotheses satisfiable (T = 0, or any finite-rank operator); conclusions non-trivial.
- Restriction of class: none (all compact operators on all real Banach spaces).
- Extra hypotheses: none.
- Standalone Statement: it uses "ker(I - T*)^perp" and "dim" without defining perp as the annihilator in E (not an orthogonal complement); it is Brezis's notation for the subspace of E annihilated by N(I - T'). A reader could be confused with the dual-space orthogonal, so I recommend writing "the set of x in E with f(x) = 0 for all f in ker(I - T^*)". Not a failure.
- Restates Mathlib: no.
- Fidelity section: citation Theorem 6.6, p. 160, is correct.

Verdict: PASS

Reasons: every hypothesis is Brezis's (Banach E, compact T); each of the four conclusions (a)-(d) is formalized faithfully, with the annihilator checked against Mathlib's definition of orthogonalBilin and the Banach adjoint checked against precomp.
