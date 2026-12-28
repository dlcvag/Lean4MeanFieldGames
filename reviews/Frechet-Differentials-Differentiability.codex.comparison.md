# Codex fidelity comparison — Frechet-Differentials-Differentiability

Audit date: 2026-12-04. Auditor: codex; not a statement author.

## Source premises and quantifiers

Process disclosure: the initial citation/Fidelity lookup accidentally also displayed the note's generated Lean signature. The following source reconstruction was written before opening the actual Lean implementation or challenge, but the requested completely blind premises-first ordering was therefore not fully achieved. No other auditor's comparison or seeded-test fixture was read.

Source checked directly: `literature/books/Tran2021/chapter1-HJ.tex`, Definition 1.7 (lines 392–399) and Proposition 1.10 (491–555). The standing setting is an open set Ω ⊆ ℝⁿ, a real-valued function f on Ω, and an arbitrary x ∈ Ω. The vector p ranges over ℝⁿ. D⁺ and D⁻ use the upper and lower limits of (f(y) − f(x) − p·(y−x))/|y−x| as y → x through y ≠ x in Ω. These are extended limits, with no boundedness assumption. No continuity of f is assumed for (a), (b), or (c); continuity appears explicitly only in (d). The open-domain condition makes these local, unrestricted limits at every x under discussion.

Part (c): for every f and x, the two sets D⁺f(x), D⁻f(x) are each nonempty if and only if f is differentiable at x. When differentiability holds, both sets equal the singleton containing Df(x), the Euclidean gradient. The witnesses for the two nonemptiness assertions are initially independent; equality is a conclusion, not a premise. The source's proof invokes a touching theorem stated for continuous functions, but continuity is absent from this proposition's premise; a direct two-sided remainder proof must justify the printed statement.

Verdict: PASS

The two formal targets and the note give both the equivalence and both singleton formulas. The declared Hilbert-space generalization is valid and its completeness premise is mathematically justified by Riesz representation.

## Source → note → Lean

Read the two targets in `Challenges/AnalysisBase/Convex/FrechetDifferentials.lean` and `lean/AnalysisBase/Convex/FrechetDifferentials.lean:190` and `:222`. Both carry CompleteSpace E; the singleton formula alone has hd. The equivalence does not assume either one-sided witness in advance. In the formula, a conjunction of equalities to the same singleton is exactly the prose chained equality. The source's use of a continuity-dependent touching theorem is avoided by the direct argument below; continuity elsewhere is correctly absent. The source Euclidean case is recovered and the total-domain formulation is local. The citation is verified; the note omits the existing Tran key from its empty source metadata.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning / justification |
|---|---|---|
| Universe level u_1 | typing | Universe bookkeeping, no mathematical restriction. |
| E : Type* | ruled (plan.md section 14, The setting) | Real inner product ambient space; generalization justified below. |
| [NormedAddCommGroup E] | ruled (plan.md section 14, The setting) | Norm and additive structure of that ambient space. |
| [InnerProductSpace ℝ E] | ruled (plan.md section 14, The setting) | Real scalar product; no completeness or finite-dimensional assumption hidden here. |
| [CompleteSpace E] | ruled (plan.md section 14, The setting) | Hilbert setting permits every continuous linear derivative to be represented by a vector; genuine mathematical role, not just typing. |
| u : E → ℝ | source | Arbitrary real-valued function; total-domain representation is local at x. |
| x : E | source | Arbitrary point of the domain. |
| hd : DifferentiableAt ℝ u x (singleton target only) | source | Assumes differentiability at this point, not elsewhere. |
| p witnessing D⁺ nonempty | source | First independent witness in the left side of the equivalence. |
| q witnessing D⁻ nonempty | source | Second independent witness; equality is concluded, not assumed. |
| p : E inside a differential set | source | Arbitrary candidate supergradient or subgradient. |
| ε : ℝ in IsSupergradient / IsSubgradient | standing | Arbitrary error tolerance in the ε formulation of the source limit. |
| 0 < ε | standing | Positive tolerances; no uniform neighborhood in ε required. |
| h : E, eventually in 𝓝 0 | standing | All sufficiently small increments, with the neighborhood depending on the preceding data. |

## Independent proof of the generalized statement

Given p∈D⁺ and q∈D⁻, combine the remainder inequalities with tolerances ε/2. Then ⟨q−p,h⟩≤ε‖h‖ for all sufficiently small h. If q−p≠0, take h=t(q−p), t>0 arbitrarily small, and ε<‖q−p‖, obtaining a contradiction. Hence p=q. The upper and lower estimates now give |u(x+h)−u(x)−⟨p,h⟩|≤ε‖h‖, which is Fréchet differentiability. Conversely a continuous linear derivative on a real Hilbert space has a unique Riesz vector d, and its little-o remainder puts d in both differential sets. Pair any other upper or lower candidate with d in the opposite set to prove uniqueness. This proves the generality rather than merely assuming the Lean proof is correct.

Plan.md section 14 permits reusable Hilbert-space functional analysis. The identified use is the shared one-sided-differential/gradient calculus; the common vector representation makes the singleton formula usable with the project's gradient API. Completeness cannot simply be dropped for this equivalence: on incomplete c₀₀ with the ℓ² norm, the continuous linear functional h↦∑2⁻ⁿhₙ is differentiable but has no representing vector in c₀₀, so both vector differential sets are empty. This distinguishes a substantive premise here from the unnecessary prose completeness in the convexity and negation notes.

Witnesses/constants: in the forward direction the derivative depends on u,x and the initially given p,q, but uniqueness removes any ambiguity; in the reverse direction the witness is the canonical gradient of u at x. No estimate constant or dependence restriction is lost.

Vacuity: u(y)=‖y‖² gives D⁺=D⁻={2x} at every x. At x=0 on ℝ, u=abs has D⁻=[−1,1] but D⁺ empty and is not differentiable, so one nonempty differential is correctly insufficient. Dimension zero is also included.

Junk and choice: inspected Mathlib's `Analysis/Calculus/Gradient/Basic.lean:83`: gradient is the inverse Riesz map applied to fderiv. Its zero fallback is excluded by hd wherever gradient appears in the target. The equivalence itself mentions differentiability, not a totalized derivative value. Definition body/type/characterization of gradient: PASS under completeness and hd; representatives: PASS, actual vectors; arbitrary choice: PASS, derivative and Riesz representative are unique. No integrals or questionable limiting real quotients enter. This is the complete source part (c), with standard readable hypotheses.

## Definition audit

Inspected `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean` (lines 35–64). There are no project-defined structures or bundles, hence no hidden structure fields. The full local definitions are the predicates IsSupergradient and IsSubgradient, and the sets selecting their satisfying vectors.

Body: PASS. Supergradients require, for every real ε>0, eventually as h→0, u(x+h)≤u(x)+⟨p,h⟩+ε‖h‖; subgradients reverse the remainder bound with −ε‖h‖. Both differential sets are exactly their membership predicates. The sign and order of arguments are correct.

Carrier/type: PASS for the declared inner product setting. The sets consist of vectors representing linear functionals by the scalar product. They are local Fréchet differentials, not the global subdifferential of convex analysis. No convexity of u is built in.

Representatives: PASS. These are pointwise functions and vectors, not equivalence classes or quotient representatives. For a source function defined only on an open Ω, extend it arbitrarily outside Ω. At every x∈Ω, a ball lies in Ω, so the predicates, differentiability, and punctured limits are unchanged. Thus using a total function loses no source case.

Characterization: PASS. For h≠0 divide the remainder bound by ‖h‖>0; the condition for every positive ε is precisely the extended upper/lower-limit condition in Definition 1.7. Conversely multiply the eventual quotient bound; at h=0 the inequality is equality. No continuity or boundedness is smuggled into these definitions.

Choice: PASS. The definitions contain no Classical.choose, arbitrary extension selected by the formal theorem, derivative fallback, integral, supremum, or division. Neighborhoods may depend on ε,u,x,p, exactly as the source limits require.

## Mechanical warnings and validation limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for any declaration in this comparison, including no argument-free Prop warning. It exited 1 for an unrelated stale built book edition. It also warned about five unrelated open tasks (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and reported 421 upstream declarations without notes. These are not evidence of a defect in this statement; the whole-project coherence run is not claimed to have passed. No build, audit recording, approval, review command, or git write was performed.

The compact-support/restricted-measure, L∞-duality, and weak-L¹-compactness traps do not arise: there is no measure, integral, Sobolev density, or dual-space identification of that kind here. Scalar-valued functions are explicit. Space assumptions, derivative defaults, empty sets and dimension zero are checked specifically above. No other comparison was consulted.

## Form check

`python3 tools/mfg.py audit-form` accepted this comparison together with the other eight requested comparisons on 2026-12-04. The command reads comparison files only. Its acceptance checks form, not the mathematical verdict.
