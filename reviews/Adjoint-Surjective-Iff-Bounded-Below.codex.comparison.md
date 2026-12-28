# Fidelity comparison: Adjoint-Surjective-Iff-Bounded-Below

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded first

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 2.21, printed pp. 47-48, with section 2.6 standing conventions (p. 43). Source checked in `literature/books/foundations/Brezis2011.pdf`, PDF pp. 58, 62-63; the bibliography key `brezisFunctionalAnalysisSobolev2010` names this 2011 book despite its suffix.

For every pair of real Banach spaces E,F and every densely defined, closed linear operator A:D(A) subset E -> F, the following are equivalent: A* is onto E*; there exists one finite constant C with ||u|| <= C||Au|| for every u in D(A); and ker A={0} with ran A closed. The constant may depend on A and the spaces/norms, but not on u. The adjoint is the Banach-space transpose, on its natural domain in F*, not a Hilbert adjoint. The printed theorem's opening line has a typographical omission around D(A); section 2.6 and its conclusion fix the domain as a subspace of E. Bounded everywhere-defined A is a proper special case, not the whole source result.

This source reconstruction was written before opening the full note, its Lean implementation, or its challenge.

## Comparison and binder inventory

Verdict: PASS

The note's Statement explicitly restricts A to an everywhere-defined continuous linear map and its Fidelity section explicitly identifies the more general densely defined closed-operator source. This satisfies the restricted-case ruling in plan.md section 7 (22 November 2026); it does not establish coverage of the full unbounded-operator theorem. Source positivity of C need not be stated separately: any finite C satisfying the estimate can be replaced by max(1,C), so the note's strict positivity is an equivalent normalization.

The implementation is `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:595`; the independent challenge is `Challenges/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:66`. Their signatures agree. Two equivalences anchored at surjectivity express all three conditions, including both directions. There is no hidden hypothesis restricting A to operators already known to satisfy one of them.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of E. |
| Universe `u_2` | typing | Universe of F. |
| `E : Type u_1` | source | Arbitrary source domain space. |
| `F : Type u_2` | source | Arbitrary source target space. |
| `[NormedAddCommGroup E]` | standing | Normed additive structure of the real Banach domain. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention, as in Brezis chapter 1. |
| `[CompleteSpace E]` | standing | E is Banach in section 2.6. |
| `[NormedAddCommGroup F]` | standing | Normed additive structure of the target. |
| `[NormedSpace ℝ F]` | standing | Real Banach target. |
| `[CompleteSpace F]` | standing | F is Banach in section 2.6. |
| `A : E →L[ℝ] F` | ruled | Continuous everywhere-defined specialization, disclosed in Statement and Fidelity; owner decision of 22 November 2026 in plan.md section 7, “Restricted statements and project lemmas.” |
| Existential `C : ℝ` | source | One bound for a fixed A. |
| `0 < C` in the conclusion | source | Equivalent positive normalization of the source's finite bound, by replacing C with max(1,C). |
| Universal `u : E` in the conclusion | source | All domain vectors; the disclosed restriction makes D(A)=E. |
| Norm inequality for each `u` | source | Precisely the source estimate, uniform in u. |
| Universal `g : StrongDual ℝ E` inside `Function.Surjective` | source | Every continuous functional on E is a target. |
| Existential `v : StrongDual ℝ F` inside `Function.Surjective` | source | Each g has a preimage v under the Banach transpose. |
| Equation `A.precomp ℝ v = g` inside surjectivity | source | The source equation A*v=g. |

No project-defined structure or bundle occurs in the statement. `ContinuousLinearMap`, `StrongDual`, kernels, and ranges are upstream constructions, not project bundles carrying additional assumptions. In particular continuity is part of the disclosed restriction on A, not a consequence silently assumed in a custom record.

Definition check: `ContinuousLinearMap.precomp` acts by v ↦ v.comp A, so its evaluation at u is v(Au). `StrongDual ℝ E` is the continuous scalar dual with its norm topology; this is not a Hilbert adjoint or algebraic dual. `A.ker = ⊥` means exactly injectivity. The range in the last conjunct is the actual algebraic image, and `IsClosed` refers to F's norm topology.

Proof sketch independently confirming the restricted statement: the closed range theorem identifies ran A* with (ker A)-perp when ran A is closed. Surjectivity of A* forces closedness of both ranges and forces ker A=0 because continuous linear functionals separate points. Conversely these two properties force ran A*=E*. An injective A with closed range has bounded inverse on its range by the open mapping theorem, yielding a uniform C; an estimate with C>0 makes a convergent image sequence lift to a Cauchy sequence in E, proving its range closed, and also proves injectivity.

The constant C may depend on A and both normed spaces but not on u. A preimage v may depend on g and A; the theorem promises neither a common v nor a continuous linear choice of preimages. This matches the source. Example E=F=ℝ, A=id has C=1 and verifies nonvacuity. A=0 on ℝ makes all three conditions false, which is correctly allowed by the equivalences. Zero-dimensional domain is allowed and causes no failure: C=1 suffices.

No integral, derivative, quotient by a potentially zero number, unspecified representative, or arbitrary fallback occurs in the target. There is no claim identifying an L-infinity dual with L1 or obtaining weak compactness from L1 boundedness; the compact-support trap is irrelevant. Target completeness is explicit. Every hypothesis has a standard Banach-space reading. The result is the full three-condition theorem in its explicitly announced bounded setting, not merely an implication or a tautological bundle.

Mechanical check: the root auditor ran read-only `python3 tools/mfg.py coherence` (exit 0; 686 notes, zero problems). It emitted no warning for this statement or its closure, including no zero-argument Prop warning. The unrelated warnings were three GPSM notes with open tasks and the global count of 331 upstream declarations without notes. No Lean build was performed for this comparison; statement/challenge agreement and source fidelity were inspected directly. No audit record was changed.
