# Fidelity comparison: Norm-Continuity-Implies-Hemicontinuity

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before reading Lean

No printed source is cited: `sources: []`; the citation/Fidelity scan calls this standard and new to this project, without a single source. No printed citation is available to verify in `literature/`; assess under plan.md §7's project-lemma rule. Before opening Lean/challenge or the full Statement, independently reconstruct: for any real normed space X, subset D⊆X and operator A:X→X', continuity of A in the dual norm on conv(D) implies hemicontinuity along every segment between two points of D. For x,y∈D and every fixed z∈X, t↦<A((1−t)x+ty),z> is continuous on [0,1], by composing the continuous affine segment map with A and evaluation at z. The convex hull is needed if D is not convex. No completeness, monotonicity or boundedness assumption is required.

## Source, note and Lean comparison

The theorem itself claims no printed source. Its definitions point to the existing bibliography key `ferreiraSolvingMeanFieldGames2025`; I checked that key in `bibliography/mfgv10_nn.bib` and the actual local text `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, subsection `subs:monotone`, definition `def:prelim` (lines 783–796). That source assumes a reflexive Banach space and a convex operator domain, defines monotonicity by the pairing of two differences, coercivity by the quotient **(A(v)−A(v₀))(v−v₀)/‖v‖**, and hemicontinuity by all endpoints in the domain and every test vector in X. These are definition checks, not an invented attribution of the auxiliary theorem to the paper. The general normed-space versions of the elementary algebra/continuity facts are allowed by plan.md section 14 and established by the proof sketch below.

The initial reconstruction above used the familiar uncentered coercivity quotient where it appeared. On opening the project definition, I found the centered quotient printed in FGU. For any fixed base point the difference is A(v₀)(v−v₀)/‖v‖, eventually bounded by 2‖A(v₀)‖; therefore the two divergence conditions are equivalent. All comparisons and proof sketches below use the project's exact centered definition.

The full handwritten Statement, generated signature, production declaration in `lean/AnalysisBase/Monotone/OperatorCalculus.lean`, and independent target in `Challenges/AnalysisBase/Monotone/OperatorCalculus.lean` agree on the binders and conclusion. The challenge imports only Mathlib and `AnalysisBase.Spec.Monotone.Basic`, and does not import its solution. No smaller special case is substituted for the stated project result.

## Binder and hypothesis inventory

The following table includes each outer binder and each component/quantifier of every project-defined predicate used. There are no additional project structures or bundled fields. `source` on an expanded predicate means its mathematical content is in the definition just checked, not that FGU prints this auxiliary theorem. The `ruled` entries cite the project-lemma decision and, where relevant, the generality allowed by section 14; they do not excuse the missing required note tag.

| Binder or hypothesis | Classification | Evidence |
| --- | --- | --- |
| Universe level u_1 | typing | Allows an arbitrary underlying type; no mathematical restriction. |
| X : Type u_1 | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| [NormedAddCommGroup X] | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| [NormedSpace ℝ X] | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| D : Set X | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| A : X → StrongDual ℝ X | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hA : ContinuousOn A (convexHull ℝ D) | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. The stronger norm-continuity premise is exactly the stated project implication. |
| conclusion: IsHemicontinuousOperator D A | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| conclusion.u : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.hu : u ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.v : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.hv : v ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.w : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.ContinuousOn (t ↦ A ((1−t)u+tv)(w)) [0,1] | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.t : ℝ (variable of the scalar continuous function) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |

## Independent proof, dependence and nonvacuity

For u,v∈D, the affine map γ(t)=(1−t)u+tv is continuous, and convexity of conv(D) puts γ([0,1]) inside that set. Therefore A∘γ is continuous on [0,1] into the continuous dual with its operator norm topology. Evaluation at every fixed w∈X is continuous linear, so t↦A(γ(t))(w) is continuous on [0,1], exactly the predicate in the conclusion. No completeness, reflexivity, compactness of D or convexity of D is needed, proving the section 14 generality directly.

There are no existential witnesses or constants in the conclusion: endpoints u,v and the test vector w are universally quantified, and continuity includes both endpoints. For X=ℝ and A(v)(w)=vw with D=ℝ, the premise and conclusion hold nonvacuously. Empty D makes the conclusion vacuous by its universal endpoints, as it should. The convex-hull premise is meaningful: with D={0,1} in ℝ and A(s)(w)=1_{s>1/2}w, A is continuous on the two-point set D but the segment pairing with w=1 jumps at t=1/2. Thus replacing conv(D) by D without convexity would be false. The note explicitly calls this norm continuity into the dual, and it does not confuse it with weak-star continuity or claim the converse. No weak target substitutes for the declared sufficient criterion.

## Definition checks and known traps

For the project predicates used here, `lean/AnalysisBase/Spec/Monotone/Basic.lean` was inspected directly. Body: mathematically correct—monotonicity is the nonnegative pairing of differences; coercivity is the centered quotient at infinity with an actual base point in the domain; hemicontinuity is continuity on the full closed parameter interval for every test vector. Carrier/type: real normed X and its continuous real dual; `StrongDual` has the operator norm topology. The operators are total, but monotonicity/coercivity constrain only the named domain, while hemicontinuity also sees its connecting segments. Representative independence: these are actual vectors and continuous linear functionals, with no quotient representative. Characterization: these are the exact displayed properties, not merely one-way sufficient bundles; the generalized domains/settings are identified above and justified by the proof. Choice: no `Classical.choose`, zero fallback, or arbitrary selected functional occurs in a statement or predicate body; a coercivity base point is existential and is not a canonical choice.

There are no integrals, derivatives, compact-support predicates, Lp duality assertions, vector-valued measure assumptions, or weak subsequence claims in these statements. The compact-support, L∞-duality, vector-valued-duality and L¹-weak-compactness traps therefore do not apply. Division by ‖v‖ occurs only in coercivity: the set ‖v‖>1 is eventually true on the cobounded filter, and thus any zero-denominator value at v=0 cannot create a false asymptotic claim. On a bounded domain the filter is bottom by design; the note and linked definition explicitly state this convention.

## Mechanical warnings

The centrally run read-only `python3 -B tools/mfg.py coherence` completed with exit 1: the built book edition and built status edition are out of date (986 notes, 2 problems). Its only warnings concern open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; it also reports 388 upstream declarations without notes. No warning names this statement or its closure, and no nullary-Prop warning was emitted for it. The project definitions inspected here all take X/domain/operator parameters; none assumes a fixed Prop-valued claim with no arguments. The unrelated global edition/task/upstream findings do not establish statement infidelity, but coherence is not globally green. No rebuild, audit registration, approval, review command, or git mutation was run; this is a fidelity inspection of current files and the existing export, not a new kernel-check claim.

## Verdict and concrete failure evidence

Verdict: FAIL

The mathematical statement and independent challenge match and the proof sketch verifies the claimed project lemma. The failure is the explicit eligibility requirement in plan.md §7, decision of 22 November 2026: an unsourced project lemma must carry the `project-lemma` tag. This note has `sources: []`, says it is new to the project with no single source, but its exact front-matter tag list is `tags: ["analysis", "monotone-operators"]`. This is the concrete counterexample to compliance: the required tag is absent. There is no mathematical counterexample to the theorem, and this report does not pretend that a metadata defect refutes a true theorem. The note must be tagged as required and re-audited/recorded under the normal process. No file other than this requested comparison was changed for this audit.
