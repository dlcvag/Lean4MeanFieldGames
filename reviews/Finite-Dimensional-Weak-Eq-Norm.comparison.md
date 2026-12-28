# Fidelity comparison: Finite-Dimensional-Weak-Eq-Norm

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis (2011), Proposition 3.6, printed p. 58 (PDF 73), with Proposition 3.5(i) on the same page and the definition of the weak topology in Section 3.2, printed p. 57 (PDF 72).

Standing: Section 3.2 begins "Let E be a Banach space"; the weak topology sigma(E, E') is the coarsest topology making every f in E' continuous. Proposition 3.5(i): x_n converges weakly to x iff f(x_n) tends to f(x) for every f in E'. Proposition 3.6: when E is finite-dimensional, sigma(E, E') and the usual (norm) topology coincide; in particular a sequence converges weakly iff it converges strongly. The proof shows every strongly open set is weakly open.

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace over R | standing | Section 3.2 fixes a Banach space. Because E is finite-dimensional the next row makes it complete, so the class of spaces is identical to the book's. |
| [FiniteDimensional R E] | source | Hypothesis of Proposition 3.6. (Any finite-dimensional real normed space is complete: all norms are equivalent to the l^1 norm on R^n.) |
| Conclusion 1: induced (toWeakSpace R E) topology = norm topology | source | The topology on WeakSpace R E is Mathlib's `WeakBilin` topology for the pairing (f, x) to f x, i.e. the coarsest making every f in E' continuous, which is sigma(E, E'). Inducing it along the linear equivalence E to WeakSpace transports it to E. The right side is the norm topology of E. |
| Conclusion 2: for all sequences u and points x, (for all f in E', f(u n) tends to f(x)) iff u tends to x in norm | source | Proposition 3.6's "in particular", via Proposition 3.5(i). |

## Constants and witnesses

None; two equalities/equivalences with no witnesses. Matches the source.

## Traps

- Closure/topology in the wrong sense: this is the trap that could arise, so I checked it. The topology on `WeakSpace ℝ E` is the weak one, and `TopologicalSpace.induced (toWeakSpace ℝ E) inferInstance` pulls back this weak topology along the identity-as-a-map; the RHS `(inferInstance : TopologicalSpace E)` is the norm topology (annotated). Equality of the two is exactly the book's claim, in the correct direction, neither trivial nor reversed. Weak is always coarser than norm, so the content is that norm-open sets are weakly open.
- Junk values: none.
- Vacuity: instance E = R^n (n arbitrary, including E = 0 where both topologies are trivial). Non-trivial conclusion.
- Restriction of class: none (every finite-dimensional real normed space).
- Extra hypotheses: none.
- Standalone Statement: "sigma(E, E')" is written with E' the continuous dual and is described as "induced on E". Fine.
- Restates Mathlib: no; the proof in `WeakTopologyBasics.lean` builds the coordinate-functional argument by hand (finite basis, continuous coordinate functionals, finite sum), not one or two Mathlib lemmas.
- Fidelity section: citation (Proposition 3.6, p. 58) correct.

Verdict: PASS

Reasons: hypotheses and both conclusions match Proposition 3.6; the weak topology in Lean is the correct one and equality is stated against the norm topology.
