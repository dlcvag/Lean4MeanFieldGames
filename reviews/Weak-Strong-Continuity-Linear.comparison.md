# Fidelity comparison: Weak-Strong-Continuity-Linear

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.3, Theorem 3.10, printed pp. 61-62 (PDF pp. 76-77). Setting: E and F are Banach spaces and T is a linear operator E -> F (no continuity assumed a priori). Claim: T is continuous for the norm topologies if and only if T is continuous from (E, sigma(E, E')) to (F, sigma(F, F')). Proof: if T is strongly continuous, then x -> <f, Tx> is a strongly continuous functional, hence weakly continuous, and Proposition 3.2 gives weak-to-weak continuity. Conversely, the graph of T is closed for the product weak topology, hence strongly closed, and the closed graph theorem (which uses completeness of E and F) finishes. Remark 7 on p. 62 notes more variants.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` with `[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]` | source | Real Banach space E. Completeness is needed for the converse (closed graph). |
| `[NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]` | source | Real Banach space F. |
| `T : E →ₗ[ℝ] F` | source | A linear operator, not assumed continuous. |
| conclusion `Continuous T ↔ Continuous (fun x : WeakSpace ℝ E => toWeakSpace ℝ F (T ((toWeakSpace ℝ E).symm x)))` | source | Strong continuity iff continuity from the weak topology of E to the weak topology of F. `WeakSpace ℝ E` is sigma(E, E'). Both directions are in the book. |

Constants and witnesses: none.

## Traps

- Topology check: the left side is norm-to-norm continuity (`Continuous T` for the norm topologies on E and F). The right side is continuity between the two `WeakSpace` topologies. No weak-star topology is involved. This matches the book.
- Junk values: none. No integral, norm quotient or `sSup`.
- Vacuity: T = identity on E = R; both sides true. For E infinite-dimensional and T an unbounded (discontinuous) linear map, both sides false. The equivalence is not vacuous.
- Restriction of class: none. The book states the same class (Banach spaces, linear T).
- Stand-alone Statement: the Statement defines E, F, T, E', F' and the weak topologies by name sigma(E, E'). Fine.
- Mathlib restatement: no. The forward direction is `WeakSpace.map`, but the converse uses the closed graph theorem in the form `LinearMap.continuous_of_seq_closed_graph` and Hausdorffness of the weak topology; it is about ten lines, a short proof but not one or two lemmas.
- Fidelity section accuracy: accurate (cites Theorem 3.10, printed pp. 61-62).

Verdict: PASS

Reasons: the Lean states exactly Brezis Theorem 3.10 with the same hypotheses (Banach spaces, linear T) and both implications. Nothing added or lost.
