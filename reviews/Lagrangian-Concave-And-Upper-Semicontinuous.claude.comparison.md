# Claude audit of Lagrangian-Concave-And-Upper-Semicontinuous

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

Rechecked on 4 December 2026; the statement is unchanged.

## Premises (source first)

Ekeland and Témam (1999), Chapter III, read in `literature/books/foundations/EkelandTemam1999.pdf` (PDF page = printed page + 15).

- Standing setting (§III.1, printed pp. 46-47): V, V* and Y, Y* are Hausdorff topological vector spaces placed in duality; Φ : V × Y → R̄ is an arbitrary function.
- Definition 3.1 (printed p. 54): -L(u, p*) = sup_{p ∈ Y} [⟨p*, p⟩ - Φ(u, p)] for all u ∈ V, p* ∈ Y*.
- Lemma 3.1, first part, (3.3), printed p. 55: for all u ∈ V, L_u : p* ↦ L(u, p*) is a concave u.s.c. function of Y* into R̄. No hypothesis on Φ. Proof: -L_u = Φ_u* ∈ Γ(Y*), a supremum of σ(Y*, Y)-continuous affine functions. Footnote 1: F is concave if -F is convex; convexity of an R̄-valued function is equivalent to convexity of its epigraph in V × R (Chapter I, Proposition 2.1).
- Upper semicontinuity is for the topology of Y* in the pairing, that is σ(Y*, Y) or any finer one.
- No constants or witnesses.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V`, `Y` types with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed spaces with their continuous duals in place of general dual pairs; named in the Statement and in the Fidelity "Scope" paragraph) |
| `Φ : V × Y → EReal` | source |
| `u : V` | source |
| conclusion 1: convexity of the set of q with `-lagrangian Φ u q.1 ≤ q.2` | source (concavity of L_u via Footnote 1 and Proposition I.2.1) |
| conclusion 2: `UpperSemicontinuous (lagrangian Φ u)` on `StrongDual ℝ Y` | source (u.s.c., for the norm topology, which is finer than weak-*) |
| conclusion 3: u.s.c. of `lagrangian Φ u ∘ WeakDual.toStrongDual` | source (u.s.c. for σ(Y*, Y), the book's topology) |

## Definitions

`lagrangian Φ u p* = -(⨆ p, (p* p : EReal) - Φ (u, p))` (`lean/AnalysisBase/Spec/Convex/Lagrangian.lean`). This is Definition 3.1 exactly. Subtraction of an `EReal` from a real is total and agrees with the book's conventions (a - (+∞) = -∞, a - (-∞) = +∞). Carrier: the continuous dual of the normed space Y, which is Y* of the pairing. No arbitrary choice.

## Source against note, note against Lean

The note states all three conclusions and names the normed restriction in its Statement and Fidelity section ("does not count as the source's full result"). The Lean matches the note: real epigraph of -L(u, ·) convex in `StrongDual ℝ Y × ℝ`, and u.s.c. in both topologies. Nothing lost: the book's weak-* u.s.c. is there.

## Vacuity, junk values, traps

No hypotheses, so no vacuity. No `toReal`, no division, no integrals, no `fderiv`. Concavity is not stated through `toReal`, which would be wrong with infinite values. No zero-argument `Prop` in the closure (`lagrangian` takes arguments). Not a weak target: it is the lemma's first part in full.

Verdict: PASS
