# Fidelity comparison: WeakStar-Hyperplane-Closed-Iff

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.4, Proposition 3.14 and Lemma 3.2 on printed p. 64, Corollary 3.15 on printed p. 65 (PDF pp. 79-80). Standing setting: E is a Banach space and E' carries sigma(E', E). Proposition 3.14: a linear functional phi on E' that is continuous for sigma(E', E) is of the form phi(f) = <f, x0> for some x0 in E. Corollary 3.15 (what the note cites): if H is a hyperplane in E' that is closed in sigma(E', E), then H = {f : <f, x0> = alpha} for some x0 in E, x0 not 0, and some real alpha. The book writes H = {phi = alpha} for a linear functional phi on E', phi not identically 0 (a hyperplane is defined by a not-necessarily-continuous linear functional); the proof shows phi is weak-star continuous at 0, then applies Proposition 3.14. Only this direction is printed; the converse (an evaluation hyperplane is weak-star closed) is immediate. Remark 11 on p. 65 uses the corollary for the closed hyperplanes of sigma(E', E'').

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [SeminormedAddCommGroup E]` | ruled | Book: Banach. Seminormed is more general; the argument is purely about the weak-star topology and finite-set neighborhoods and uses no completeness or norm of E. plan.md section 14 (generalization; sketch below). Seminormed goes one step beyond "normed, Banach or Hilbert"; flagged as a judgement. |
| `[NormedSpace ℝ E]` | source | Real scalars. |
| `φ : StrongDual ℝ E →ₗ[ℝ] ℝ` | source | The linear functional defining the hyperplane (algebraic linear, not assumed continuous, as in the book). |
| `hφ : φ ≠ 0` | source | The book's phi is not identically 0 (this is what makes H a hyperplane). |
| `α : ℝ` | source | The level alpha. |
| LHS `IsClosed {f : WeakDual ℝ E ∣ φ (toStrongDual f) = α}` | source | H closed in sigma(E', E). |
| RHS `∃ x₀, x₀ ≠ 0 ∧ ∀ f, φ f = f x₀` | source | phi is evaluation at some nonzero x0. This is stronger than the book's conclusion "H = {<f, x0> = alpha'}" (it gives phi = ev_{x0} with the same alpha); it is exactly what the book's proof proves via Proposition 3.14. |
| the direction RHS implies LHS | ruled | Not printed in the book (it is immediate: preimage of {alpha} under the weak-star continuous map f -> f(x0)). It strengthens the source statement, so it adds no hypothesis. plan.md section 14 (strongest valid version). |

Constants and witnesses: x0 depends on phi alone (not on alpha). Matches the book, where x0 comes from Proposition 3.14 applied to phi.

## Own proof sketch of the printed (seminormed) statement

(=>) Pick f1 in E' with phi(f1) = alpha (exists since phi not 0). Translation by f1 is a weak-star homeomorphism, so {phi = alpha} is closed iff ker phi is closed. A real linear functional on a topological vector space with closed kernel is continuous (`LinearMap.continuous_iff_isClosed_ker`). By Proposition 3.14 (Lemma 3.2, an algebraic fact about finitely many functionals, plus a finite-set neighborhood), phi = ev_{x0}. If x0 were 0 (or, for seminormed E, a null vector, since every continuous functional vanishes there), phi would be 0; so x0 is not 0. (<=) If phi = ev_{x0} then {phi = alpha} is the preimage of {alpha} under a weak-star continuous map to R, so it is closed. The conclusion holds for every real alpha, including 0.

## Traps

- Junk values: none.
- Topology check: closedness is for the weak-star topology (`WeakDual ℝ E`), as in the book. Not norm closedness, not sigma(E', E'').
- Vacuity: if E is trivial then E' = 0 and no phi is nonzero; the statement is then vacuous, but for nontrivial E it is substantive (E = R: phi = scaling).
- Restriction of class: none; the Lean covers the converse as well as the printed direction.
- Stand-alone Statement: "nonzero linear functional on E'", "weak-star topology" and "nonzero x0" are all stated. The Statement says "real seminormed space". Fine.
- Fidelity-section finding: it does not say that the biconditional adds the trivial converse and the sharper form phi = ev_{x0} relative to the printed Corollary 3.15. It should. This is a presentation gap, not a mathematical mismatch, since Lean's conclusion implies the book's.
- Mathlib restatement: no; about 60 lines using `LinearMap.continuous_iff_isClosed_ker` and `LinearMap.dualEmbedding_surjective`-type results.

Verdict: PASS

Reasons: the printed Statement is true and implies the book's Corollary 3.15 for hyperplanes; it adds the immediate converse. No extra hypothesis. Findings above are about wording of the Fidelity section.
