# Fidelity comparison: Weak-Strong-Continuity-Linear

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before opening the note body or Lean

Source: Brezis (2011), §3.3, Theorem 3.10, pp. 61–62, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` has year 2011. For every pair of real Banach spaces E,F and every everywhere-defined linear operator T:E→F, norm-to-norm continuity is equivalent to continuity from σ(E,E′) to σ(F,F′). T is initially only algebraically linear. Weak topology uses all continuous real linear functionals. The theorem asserts both directions; it is not weak-to-strong continuity. No constant or witness is supplied. The proof composes with all F′ for the forward implication and uses a weakly closed graph and the Banach closed graph theorem for the reverse. Remark 7 adds a third equivalent strong-to-weak property; that is separate from the two-way theorem.

These source premises were recorded before examining the note body, production declaration, or challenge. The citation-bearing front matter was inspected to locate the source.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Domain universe, no mathematical restriction. |
| Universe `u_2` | typing | Codomain universe, no mathematical restriction. |
| `{E : Type u_1}` | source | Source domain. |
| `{F : Type u_2}` | source | Source codomain. |
| `[NormedAddCommGroup E]` | source | Normed structure of the stated Banach space. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | source | E is Banach. |
| `[NormedAddCommGroup F]` | source | Normed structure of the stated Banach space. |
| `[NormedSpace ℝ F]` | standing | Real scalar convention. |
| `[CompleteSpace F]` | source | F is Banach. |
| `(T : E →ₗ[ℝ] F)` | source | Arbitrary everywhere-defined linear operator; no continuity assumed. |
| `x : WeakSpace ℝ E` inside the function tested for continuity | typing | Point at which the same map is expressed on the weak-topology type alias. |
| All continuous linear functionals in the definition of `WeakSpace` | standing | Exactly σ(E,E′) and σ(F,F′), not an arbitrarily selected family. |

There are no project-defined structures or bundles. In particular T is only a `LinearMap`: it does not include a continuous-map field that could make the equivalence tautological. Its algebraic linearity fields are the source's linearity premise.

## Source, note and formal statement

Brezis Theorem 3.10 and the note agree on arbitrary real Banach spaces, every linear map, and the two-way equivalence. The declaration at `lean/AnalysisBase/FunctionalAnalysis/KreinSmulian.lean:29` and challenge at `Challenges/AnalysisBase/FunctionalAnalysis/KreinSmulian.lean:19` agree exactly. Both source and target of the right-hand continuous map are `WeakSpace`; this is weak-to-weak continuity and must not be read as weak-to-norm continuity despite the shortened declaration name. The full title and Statement are unambiguous. The third strong-to-weak equivalence in source Remark 7 is not claimed as part of this separate theorem.

Definition checks: Mathlib's `WeakSpace ℝ E` is `WeakBilin (topDualPairing ℝ E).flip`, the topology induced by evaluation against all of E′. `toWeakSpace` is the identity linear equivalence on the underlying carrier. Its inverse on the input and its forward map on the output only install the appropriate topologies; neither introduces continuity in the reverse weak-to-norm direction. This body, type and characterization therefore match the weak topology, with no representatives, selected test family or arbitrary choice. Every topology in the statement is fixed by the original normed structures.

Independent argument: if T is norm-continuous, each f∘T for f∈F′ belongs to E′, so the initial weak topology gives weak-to-weak continuity. Conversely, weak continuity gives a graph closed for the weak product topology since F with its weak topology is Hausdorff. It is therefore closed for the stronger norm product topology. The Banach closed graph theorem gives norm continuity. This verifies both directions without assuming boundedness in a disguised bundle. No constants or witnesses are requested; a norm bound, if extracted, may depend on T,E,F.

Nonvacuity: identity and zero maps on any real Banach space satisfy the equivalence, including infinite-dimensional spaces. Its two sides are not automatically true for an algebraic linear map: an unbounded linear functional built from an infinite Hamel basis is neither norm- nor weak-continuous. Identity on an infinite-dimensional Banach space also distinguishes the intended weak-to-weak statement from the false general weak-to-norm version. There is no integral, derivative, quotient norm or division to totalize. No compact-support assertion, identification of (L∞)′ with L¹, omitted vector-target structure or claim that L¹ boundedness gives a weakly convergent subsequence occurs. The hypotheses and conclusion are readable and give the whole cited theorem.

## Mechanical checks and verdict

The read-only `python3 tools/mfg.py coherence` run for this audit emitted no warning for this statement and no argument-free `Prop` warning in its closure. The overall command exited 1 because the built book edition is out of date; its open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not this theorem. The global upstream-declarations-without-notes count is informational. No build or audit-recording command was run, and this comparison does not claim a new kernel check. Source and challenge signatures were inspected directly.

Verdict: PASS

The note and formal target agree with the cited result in their explicitly stated setting; all hypotheses are accounted for above, and the stated restriction or generalization, where applicable, is justified under the project rules. No counterexample to the audited statement or mismatch was found.
