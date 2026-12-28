# Fidelity comparison: Weakly-Bounded-Set-Is-Bounded

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 2.2, Corollaries 2.4 and 2.5, printed pp. 33-34 (PDF pp. 48-49). Setting: G is a Banach space. Corollary 2.4: if B is a subset of G such that f(B) is bounded in R for every f in G', then B is bounded. Corollary 2.5: if B' is a subset of G' such that {<f, x> : f in B'} is bounded in R for every x in G, then B' is bounded in G'. Both follow from the uniform boundedness principle (Theorem 2.2): the first applied to the family of evaluations b in B acting on G' (completeness of G' is automatic), the second to the family B' acting on G (completeness of G is used). Only the implications "bounded in the weak sense implies norm bounded" are printed; Remark 4 notes informally that weakly bounded and strongly bounded coincide, and the forward implications are immediate.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]` | source | Real Banach space G. Completeness is needed for the second equivalence (Corollary 2.5). |
| `B : Set E` | source | Arbitrary subset of E (no conditions). |
| `B' : Set (StrongDual ℝ E)` | source | Arbitrary subset of E'. |
| conjunct 1, direction (=>) `IsBounded B → ∀ f, IsBounded (f '' B)` | ruled | The easy direction, not printed in Corollary 2.4 (Remark 4 mentions the equivalence). It is a strengthening of the source (a stronger conclusion), true by Lipschitz continuity of f. plan.md section 14, strongest valid version. |
| conjunct 1, direction (<=) `(∀ f, IsBounded (f '' B)) → IsBounded B` | source | Corollary 2.4. |
| conjunct 2, direction (=>) `IsBounded B' → ∀ x, IsBounded ((fun f => f x) '' B')` | ruled | The easy direction, not printed in Corollary 2.5; true since abs (f x) <= ‖f‖ ‖x‖. Same justification as the row for conjunct 1: plan.md section 14 (The setting), strongest valid version. |
| conjunct 2, direction (<=) | source | Corollary 2.5. |

Constants and witnesses: none existentially quantified in the statement; the Lean proof produces the bound from `banach_steinhaus`.

## Traps

- Junk values: `Bornology.IsBounded` is a genuine Prop about the norm bornology: no `sSup` or division. For the empty set both sides are true.
- Topology check: boundedness of B in E and of B' in E' uses the norm bornology of the strong dual `StrongDual ℝ E`, as in the book, not a weak-star bornology.
- Vacuity: B = a bounded set; also B = {n e_n} in l^2 is not weakly bounded (weak functionals see unbounded values), so the equivalence has content. The statement is true for every set, including unbounded ones; there is no hidden hypothesis.
- Restriction of class: none. The book's G is an arbitrary real Banach space and B, B' are arbitrary subsets. (Brezis treats real spaces in Chapter 2.)
- Stand-alone Statement: E', f(B) and "bounded in R" are explicit.
- Fidelity section accuracy: it says it adds the forward directions. Correct.
- Mathlib restatement: no. The proof uses `banach_steinhaus` and `LipschitzWith.isBounded_image`; it is not a single Mathlib lemma statement, though `banach_steinhaus` carries the whole weight of the reverse directions.

Verdict: PASS

Reasons: the Lean statement is the conjunction of the two printed corollaries with their trivial converses, for real Banach spaces. Both the printed Statement and the Lean are true. No extra hypothesis, and nothing from the source is lost.
