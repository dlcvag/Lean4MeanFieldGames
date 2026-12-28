# Fidelity comparison — Preannihilator-Dimension-Codimension

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Brezis2011.pdf, printed p. 356, Proposition 11.14. Local sources were inspected directly; no other comparison was read.

E is a real Banach space (standing setting); for every norm-closed linear subspace N of its continuous dual, N⊥ consists of every x∈E annihilated by every f∈N. dim N is finite iff codim N⊥ is finite, with equality then. Also dim N⊥≤codim N, allowing infinite dimensions. Equality in this second comparison is NOT asserted: the source gives a nonreflexive hyperplane counterexample.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type u (universe u is bookkeeping) | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| [CompleteSpace E] | standing |
| N : Submodule ℝ (StrongDual ℝ E) | source |
| hN : IsClosed N (norm topology) | source |
| Nperp : Submodule ℝ E | source |
| hNperp : membership iff annihilation by N | source |
| x : E in hNperp | source |
| f : StrongDual ℝ E in hNperp | source |
| f ∈ N in hNperp | source |
| FiniteDimensional ℝ (StrongDual ℝ E ⧸ N), antecedent of second conclusion | source |

## Comparison

Verdict: PASS

Source against note: the first equivalence and finite-dimensional equality agree with Proposition 11.14. Its second assertion is the informative finite-codimension case of the source's extended-dimension inequality. If codim N is infinite, the source's inequality dim N⊥≤∞ imposes no condition; nothing substantive is lost by stating the finite case explicitly. In particular the note does not upgrade ≤ to = or assume reflexivity or weak-star closedness. Its finrank convention is explicit in the Statement.

Note against Lean: `SequenceDuals.lean:172` and the challenge at line 35 have identical target signatures. The second part concludes finite dimensionality as well as a numerical inequality, and is conditional on finite dimensionality of E′/N. An unconditional finrank inequality would be wrong; this statement avoids it. hNperp determines the actual preannihilator exactly. There is no project structure hiding assumptions. Upstream submodule fields are precisely linear-subspace closure laws, not analytical restrictions.

Proof sketch: evaluation gives injections E/N⊥→N* and N→(E/N⊥)* into algebraic duals. If either space is finite-dimensional, these imply finite dimensionality of both and opposite dimension inequalities. Evaluation also injects N⊥ into (E′/N)*: it descends because N annihilates N⊥, and is injective because continuous functionals separate points of E. This proves the second implication. No unjustified identification of E with E″ is used.

Vacuity: take E=R and N=0 or N=E′. For a diagnostic strict-inequality example, take a nonreflexive Banach E, ξ∈E″ outside the canonical image, and N=ker ξ. Then codim N=1 while N⊥=0. The audited statement permits 0<1, exactly as the source requires. No junk integrals or derivatives occur; the only totalized quantity is explicitly explained finrank. No output witnesses/constants, L∞ dual identification, L¹ weak compactness or compact-support ambiguity is present. The theorem is readable and retains the source's useful asymmetry.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed (exit 1): the built book and status editions are stale. It emitted five unrelated task-status warnings and an aggregate notice about 392 undocumented upstream declarations. It emitted no warning for this note or its target closure, in particular no zero-argument Prop warning. No generated file was rewritten. This is a source/signature/definition audit, not a new compilation or kernel replay. No other auditor's comparison or seeded-test fixture was read.
