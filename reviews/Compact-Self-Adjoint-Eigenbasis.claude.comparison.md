# Compact-Self-Adjoint-Eigenbasis: Claude audit

Verdict: PASS. The Lean states Brezis's Theorem 6.11 in Brezis's setting: a separable real Hilbert space and a compact self-adjoint operator. The conclusion is a Hilbert basis indexed by a countable set of vectors, each an eigenvector (nonzero by Mathlib's `HasEigenvector`). The challenge is identical.

## Premises from the source (read before the Lean)

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), `literature/books/foundations/Brezis2011.pdf`, Theorem 6.11, printed p. 167.

- Standing convention: vector spaces are over R in Chapters 1–10 (p. 1, "Let E be a vector space over R". Chapter 11 treats C separately, and Proposition 11.34 is the complex version).
- Definition of a Hilbert basis (Section 5.4, p. 143): a sequence (e_n) with |e_n| = 1, the e_n mutually orthogonal, and their span dense.
- Theorem 6.11: H is a separable Hilbert space and T a compact self-adjoint operator. Then there is a Hilbert basis composed of eigenvectors of T. Eigenvectors are nonzero by definition (EV(T), Section 6.3). Quantified over every such H and T, with existence of the basis.

## Note against source

The Statement has H separable and real, T compact self-adjoint, and concludes that a countable w ⊆ H is a Hilbert basis, each element a nonzero vector with Tu = μu. This matches Brezis. Allowing a finite w when dim H < ∞ is the natural reading. Brezis writes a sequence, and his proof's union of bases is finite in that case.

## Note against Lean

- `[InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]` means a separable real Hilbert space.
- `IsCompactOperator ⇑T` means T is compact. `IsSelfAdjoint T` means T† = T for the Hilbert adjoint.
- The conclusion `∃ w b, w.Countable ∧ ⇑b = Subtype.val ∧ ∀ u : w, ∃ μ, HasEigenvector (↑T) μ (b u)`. Here b is a `HilbertBasis w ℝ H`: orthonormal, with dense span, since Mathlib's Hilbert basis is an isometric isomorphism with ℓ²(w). `HasEigenvector` requires b u ≠ 0 and T(b u) = μ b u.
- The challenge `SpectralCompact.lean` has the identical statement.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `H`, `[NormedAddCommGroup H]` | typing | Carrier |
| `[InnerProductSpace ℝ H]` | standing | Brezis works over R (Ch. 1–10) |
| `[CompleteSpace H]` | source | "Hilbert space" |
| `[SeparableSpace H]` | source | "separable" in Thm 6.11 |
| `T : H →L[ℝ] H` | source | T ∈ ℒ(H) |
| `hT_compact` | source | compact |
| `hT_sa` | source | self-adjoint |

## Vacuity, junk values, readability

- Satisfiable: T = 0 on ℓ², or any H = {0} with w = ∅.
- No junk values. `HasEigenvector` excludes the zero vector, so a trivial "eigenvector 0" cannot satisfy the statement.
- Readable.

## Constants and witnesses

The witnesses w, b and the eigenvalues μ depend on H and T only, as in Brezis.
