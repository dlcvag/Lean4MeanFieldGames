# Fidelity comparison (codex, 2026-11-24)

## Premises reconstructed before Lean

Only citation metadata and the Fidelity paragraph were read before writing this section; the Statement, Lean implementation and challenge have not yet been opened. The front matter has `sources: []`, and Fidelity describes a standard result new to this project with no single source. There is therefore no cited printed statement in `literature/` whose quantifiers can be reconstructed. The following is an independent mathematical reconstruction of the project lemma, rather than an invented attribution. The applicable source-free-lemma rule is plan.md section 7, “Restricted statements and project lemmas” (22 November 2026).

Let X be a real normed space, X′ its continuous real dual, D an arbitrary set, and A,B:X→X′ total operators. Suppose that, for either operator, every u,v∈D and every w∈X give a scalar pairing continuous in t∈[0,1] along (1−t)u+tv. Then A+B satisfies the same condition. No convexity, completeness, nonemptiness or monotonicity is required. Every variable is universal; no witness or constant is asserted. Proof: the pairing with A+B is the sum of the two continuous scalar functions.

## Binders and hypotheses

There is no printed-source classification to invent: substantive premises are classified under the recorded project-lemma decision and the functional-analysis setting in section 14. The table separately expands each occurrence of the project predicate. These are definitions, not structures with concealed fields; there are no further project bundle fields. `StrongDual ℝ X` is the upstream type of continuous real linear functionals, not an extra assumption on A's continuity as a map.

| Binder or hypothesis | Classification | Reason and scope |
|---|---|---|
| Universe level implicit in `Type*` | typing | Universe polymorphism; no restriction on the mathematical space. |
| `{X : Type*}` | ruled | Real normed-space functional analysis is allowed by plan.md section 14; the proof above works in every such space. |
| `[NormedAddCommGroup X]` | ruled | Normed vector-space carrier structure, plan.md section 14. Completeness is not assumed or used. |
| `[NormedSpace ℝ X]` | ruled | Real scalar structure, plan.md section 14; exactly the setting of the proof above. |
| `{D : Set X}` | ruled | An arbitrary constraint set, by plan.md section 7, project-lemma decision of 22 November 2026; the independent proof above justifies this premise, subject to the missing-tag defect below. |
| `{A : X → StrongDual ℝ X}` | ruled | A total map into the continuous real dual, by plan.md section 7, project-lemma decision of 22 November 2026; the independent proof above justifies this premise, subject to the missing-tag defect below. |
| `{B : X → StrongDual ℝ X}` | ruled | A second total dual-valued operator, by plan.md section 7, project-lemma decision of 22 November 2026; the independent proof above justifies this premise, subject to the missing-tag defect below. |
| `hA : IsHemicontinuousOperator D A` | ruled | The operator property assumed in the independently reconstructed lemma, by plan.md section 7, project-lemma decision of 22 November 2026; the independent proof above justifies this premise, subject to the missing-tag defect below. |
| `hB : IsHemicontinuousOperator D B` | ruled | The same property for the second summand, by plan.md section 7, project-lemma decision of 22 November 2026; the independent proof above justifies this premise, subject to the missing-tag defect below. |
| `hA` predicate: `u` | ruled | Universally quantified first endpoint; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hA` predicate: `hu` | ruled | Universally quantified membership u∈D; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hA` predicate: `v` | ruled | Universally quantified second endpoint; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hA` predicate: `hv` | ruled | Universally quantified membership v∈D; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hA` predicate: `w : X` | ruled | Every dual-pairing test vector, unrestricted; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hA` predicate: `t : ℝ` inside the scalar function | ruled | Continuity is tested on `Set.Icc 0 1`, including endpoints; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hA` predicate body: `ContinuousOn` | ruled | Continuity of t↦⟨A((1−t)u+tv),w⟩ on [0,1]; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hB` predicate: `u` | ruled | Universally quantified first endpoint; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hB` predicate: `hu` | ruled | Universally quantified membership u∈D; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hB` predicate: `v` | ruled | Universally quantified second endpoint; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hB` predicate: `hv` | ruled | Universally quantified membership v∈D; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hB` predicate: `w : X` | ruled | Every dual-pairing test vector, unrestricted; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hB` predicate: `t : ℝ` inside the scalar function | ruled | Continuity is tested on `Set.Icc 0 1`, including endpoints; project-lemma decision, plan.md section 7 (22 November 2026). |
| `hB` predicate body: `ContinuousOn` | ruled | Continuity of t↦⟨B((1−t)u+tv),w⟩ on [0,1]; project-lemma decision, plan.md section 7 (22 November 2026). |
| `conclusion` predicate: `u` | ruled | Universally quantified first endpoint; project-lemma decision, plan.md section 7 (22 November 2026). |
| `conclusion` predicate: `hu` | ruled | Universally quantified membership u∈D; project-lemma decision, plan.md section 7 (22 November 2026). |
| `conclusion` predicate: `v` | ruled | Universally quantified second endpoint; project-lemma decision, plan.md section 7 (22 November 2026). |
| `conclusion` predicate: `hv` | ruled | Universally quantified membership v∈D; project-lemma decision, plan.md section 7 (22 November 2026). |
| `conclusion` predicate: `w : X` | ruled | Every dual-pairing test vector, unrestricted; project-lemma decision, plan.md section 7 (22 November 2026). |
| `conclusion` predicate: `t : ℝ` inside the scalar function | ruled | Continuity is tested on `Set.Icc 0 1`, including endpoints; project-lemma decision, plan.md section 7 (22 November 2026). |
| `conclusion` predicate body: `ContinuousOn` | ruled | Continuity of t↦⟨A+B((1−t)u+tv),w⟩ on [0,1]; project-lemma decision, plan.md section 7 (22 November 2026). |

## Source, note, Lean and challenge

The note has no bibliography keys to verify in `literature/`; no external theorem is claimed or credited here. Its Fidelity paragraph acknowledges a source-free project result, and the independent derivation above establishes its mathematical content. The Statement matches every quantified premise and the complete conclusion of `AnalysisBase.Monotone.IsHemicontinuousOperator.add` in `lean/AnalysisBase/Monotone/OperatorCalculus.lean`. The corresponding declaration in `Challenges/AnalysisBase/Monotone/OperatorCalculus.lean` has the same binders, hypotheses and conclusion. The challenge imports `Mathlib` and `AnalysisBase.Spec.Monotone.Basic`, not its implementation.

The definition in `lean/AnalysisBase/Spec/Monotone/Basic.lean:45` tests arbitrary vectors w, and requires continuity on the entire closed interval [0,1]. Only u and v are required to belong to the specified set. Since A is total, the tested segment remains meaningful even when it leaves the set; no convexity was smuggled into the definition or proof. The note explicitly describes this convention. This is not continuity of A in norm on D, nor continuity only at t=0.

Addition is pointwise both in the operator argument and in its value as a continuous linear functional. The proof uses no compatibility, common modulus, boundedness or linearity assumption on A or B.

## Definitions, dependence and failure probes

Body: mathematically correct, with the quantified meaning expanded in the table. Carrier: correct for a real normed-space operator into its continuous dual; neither Banach completeness nor finite dimension is needed. Representatives: no quotient or representative selection occurs. Characterization: the predicate is exactly the property described above, not merely a sufficient condition. Choice: no `Classical.choose`, arbitrary default, or fallback branch occurs in these definitions. These are theorems, but the dependent predicate was checked under each of the definition-audit headings.

There are no existential output witnesses, constants or estimates; the operator in the conclusion is fixed by the input data. No dependence restrictions are lost. The independent proof works in arbitrary real normed spaces, validating the section 14 setting rather than assuming a generalization. The identified use is assembling and restricting operators for the project’s Minty and regularized variational-inequality results.

The hypotheses are satisfiable on a nonempty, unbounded domain: take X=R, D=R and A(x)(w)=xw (and B=A for addition). For restriction one can take D′=[0,1]. For scalar multiplication one can take c=1; c=0 also gives the zero operator. The constant zero operator supplies a witness in every real normed space. Empty domains are permitted and make the endpoint quantifiers vacuous, but the nonempty examples show that this is not the only case covered. Singletons and zero-dimensional spaces are also harmless.

No derivative, integral, division, finrank, or partial analytic operation occurs in the statement or its defining predicate. There is consequently no zero-by-nondifferentiability, nonintegrability, division-by-zero, or infinite-dimension fallback. The known compact-support, L-infinity duality, vector-valued integrability and L1 weak-compactness traps do not apply. The target is the full elementary closure lemma advertised by its title; it is not passed off as the much stronger variational-inequality existence theorem. All hypotheses have standard mathematical descriptions.

## Verdict and exact failure witness

Verdict: FAIL

The mathematics, prose and challenge agree, but this source-free project lemma lacks the `project-lemma` front-matter tag explicitly required by plan.md section 7, “Restricted statements and project lemmas,” decided 22 November 2026. The exact counterexample to compliance is the note’s actual front matter: `sources: []` and `tags: ["analysis", "monotone-operators"]`, together with its Fidelity statement that the result is new to the project with no single source. No `project-lemma` tag is present. This is a metadata/eligibility failure, not a false mathematical assertion: there is no mathematical counterexample to the theorem, as the independent proof above establishes. Adding the required tag is the identified repair; the audited note is left unchanged.

## Mechanical warnings and verification limits

The root auditor ran read-only `python3 -B tools/mfg.py coherence` centrally against the current export cache. It exited 1 for two repository-wide problems: the built book edition and built status edition are out of date. It printed open-task warnings for `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`, plus the aggregate notice that 388 upstream declarations lack notes (986 notes, two problems). None is a warning for this statement or its predicate closure, and no nullary-`Prop`/disguised-theorem warning was printed for it. Inspection of `IsMonotoneOperator` and `IsHemicontinuousOperator` confirms that they take the space, set and operator as parameters and contain no fixed unproved claim as an assumed field. The global book/cache issues do not establish a mathematical defect in this statement. No Lean rebuild was run; this comparison checks source text, definitions, quantifiers and proof reasoning, not a fresh compilation. The read-only comparison-form validator accepts this report’s verdict and binder table.
