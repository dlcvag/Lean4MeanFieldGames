# Fidelity comparison: Closed-Range-Theorem

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded first

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 2.19, printed p. 46, with section 2.6 standing conventions (p. 43). Source checked in `literature/books/foundations/Brezis2011.pdf`, PDF pp. 58,61. Bibliography key `brezisFunctionalAnalysisSobolev2010` correctly identifies this 2011 book.

For every pair of real Banach spaces E,F and every densely defined, closed linear operator A:D(A) subset E -> F, four properties are equivalent: ran A is norm closed; ran A* is norm closed in E*; ran A=(ker A*)-perp in F; ran A*=(ker A)-perp in E*. A* is the Banach transpose defined on those elements of F* whose composition with A is bounded on D(A). Pre-annihilators live in the original space, not its bidual. There are no existential constants or extra reflexivity/finite-dimensionality assumptions. Bounded everywhere-defined maps form only a special case.

This source reconstruction was written before opening the full note, its Lean implementation, or its challenge.

## Comparison and binder inventory

Verdict: PASS

The title and Statement name bounded/continuous everywhere-defined operators. Fidelity explicitly says that Brezis's theorem concerns densely defined closed unbounded operators and that this note specializes it. The restriction therefore meets the 22 November ruling in plan.md section 7. It is not evidence that the project's unbounded closed range theorem is complete.

The implementation `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:470` and challenge `Challenges/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:33` have identical signatures. The conjunction consists of three equivalences, each anchored at closedness of ran A. This is exactly a four-way equivalence, not three one-way implications. All range and kernel orientations match the source: ran A and preann(ker A*) lie in F; ran A* and ann(ker A) lie in E*.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of E. |
| Universe `u_2` | typing | Universe of F. |
| `E : Type u_1` | source | Arbitrary domain space. |
| `F : Type u_2` | source | Arbitrary target space. |
| `[NormedAddCommGroup E]` | standing | E's Banach normed additive structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | standing | E is Banach in section 2.6. |
| `[NormedAddCommGroup F]` | standing | F's Banach normed additive structure. |
| `[NormedSpace ℝ F]` | standing | Real scalar convention. |
| `[CompleteSpace F]` | standing | F is Banach in section 2.6. |
| `A : E →L[ℝ] F` | ruled | Bounded everywhere-defined special case, explicitly disclosed; owner decision of 22 November 2026 in plan.md section 7, “Restricted statements and project lemmas.” |

There are no further explicit binders and no project-defined structures or bundles in the statement. Unfolding upstream range means an existential x with Ax=y, kernel means Ax=0, and orthogonality means universal vanishing of the evaluation pairing; these are exactly the source's range/kernel/annihilator conventions and introduce no extra premises.

Definition check: `A.precomp ℝ` maps a continuous functional v on F to v ∘ A, with no Hilbert-space identification. `topDualPairing ℝ F` evaluates v at y, so applying `orthogonalBilin` to ker A* returns a subspace of F, not F**. Its flipped version on E sends ker A to its annihilator in E*. `IsClosed` is norm closedness on F and on the strong dual of E. There is no accidental weak or weak-star closure substituted into the closed-range condition.

Independent proof check in the disclosed setting: Hahn-Banach gives preann(ker A*)=closure(ran A), hence equivalence of conditions (i) and (iii). If ran A is closed, the induced map E/ker A → ran A is a Banach-space isomorphism. A functional annihilating ker A descends to ran A with a norm bound and extends to F by Hahn-Banach; this yields condition (iv), which yields closedness of ran A*. The converse closed-range implication follows from the standard closed-sum theorem for graph(A) and E×{0} in E×F, whose annihilator sums are ran A*×F*. This is a true bounded restriction of precisely the source argument, with no reflexivity assumption.

There are no constants or witnesses in the final conclusion; the images quantify preimages only for their individual elements. No dependence condition has been lost. E=F=ℝ with A=id or A=0 provides concrete nonvacuous instances. The zero operator has both closed ranges and the displayed identities hold (its kernels are the full spaces). The diagonal A on ℓ2 given by A(x)_n=x_n/(n+1) has dense proper range; it demonstrates why closure must not simply be omitted in the underlying annihilator lemma and why the four conditions are genuine conditions.

No junk derivative, integral, division, or choice-dependent definition occurs. No unsupported vector-valued dual identification is made; the continuous dual is scalar-valued and Banach assumptions are explicit. The L-infinity dual, L1 compactness, and compact-support traps are not implicated. All hypotheses translate to standard mathematics. The theorem contains all four advertised equivalences in the bounded setting.

Mechanical check: read-only `python3 tools/mfg.py coherence` run by the root auditor exited 0 (686 notes, zero problems), with no warning for this declaration or its closure and no zero-argument Prop warning. Three GPSM open-task warnings and a global missing-upstream-note count of 331 were unrelated. No fresh Lean build or audit-recording command was run.
