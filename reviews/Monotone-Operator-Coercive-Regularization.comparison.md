# Fidelity comparison: Monotone-Operator-Coercive-Regularization

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before reading Lean

No printed source is cited: `sources: []`; the citation/Fidelity scan says this is standard and new to this project, with no single source. There are no cited source pages to check in `literature/`; assess it under plan.md §7's project-lemma rule. Before opening Lean/challenge or the full Statement, independently reconstruct: for every real normed space X, set D⊆X and operators A,B:X→X', assume A monotone on D, B coercive on D, and ε>0. Then A+εB is coercive on D, with the same base point as B. Positive scaling followed by addition of the monotone A proves the claim. B need not be monotone; ε is fixed before the asymptotic threshold is chosen.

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
| B : X → StrongDual ℝ X | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| ε : ℝ | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hε : 0 < ε | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hA: IsMonotoneOperator D A | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hA.v₁ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA.hv₁ : v₁ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA.v₂ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA.hv₂ : v₂ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA.0 ≤ (A v₁ − A v₂)(v₁−v₂) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB: IsCoerciveOperator D B | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hB.v₀ : X (existential) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB.hv₀ : v₀ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB.Tendsto (((B v) − (B v₀))(v−v₀)/‖v‖) (cobounded X ⊓ principal D) atTop | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. Quantifies every threshold eventually at infinity within the domain. |
| hB.v : X (variable of the quotient) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion: IsCoerciveOperator D (A+ε • B) | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| conclusion.v₀ : X (existential) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.hv₀ : v₀ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.Tendsto ((((A+ε • B) v) − ((A+ε • B) v₀))(v−v₀)/‖v‖) (cobounded X ⊓ principal D) atTop | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. Quantifies every threshold eventually at infinity within the domain. |
| conclusion.v : X (variable of the quotient) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |

## Independent proof, dependence and nonvacuity

Choose the base point for B. Its centered quotient multiplied by ε tends to +∞ since ε>0. The centered quotient of A is nonnegative on D by monotonicity, so the quotient for A+εB dominates ε times the quotient for B. This establishes coercivity. The proof uses no monotonicity of B and no completeness/convexity; therefore the section 14 normed-space generality is valid.

The base point is B's witness; thresholds may depend on ε, A, B and D. The quantifier order is: for every fixed ε>0, the perturbed operator is coercive. No threshold uniform in ε is asserted. X=D=ℝ, A=0, B(v)(w)=vw satisfies all premises and gives quotient ε|v|→∞. Taking ε=0 with these data would leave the zero operator, which is not coercive on unbounded ℝ; positivity is meaningful. The note faithfully states the intended abstract regularization lemma and does not claim a limit solution as ε tends to zero.

## Definition checks and known traps

For the project predicates used here, `lean/AnalysisBase/Spec/Monotone/Basic.lean` was inspected directly. Body: mathematically correct—monotonicity is the nonnegative pairing of differences; coercivity is the centered quotient at infinity with an actual base point in the domain; hemicontinuity is continuity on the full closed parameter interval for every test vector. Carrier/type: real normed X and its continuous real dual; `StrongDual` has the operator norm topology. The operators are total, but monotonicity/coercivity constrain only the named domain, while hemicontinuity also sees its connecting segments. Representative independence: these are actual vectors and continuous linear functionals, with no quotient representative. Characterization: these are the exact displayed properties, not merely one-way sufficient bundles; the generalized domains/settings are identified above and justified by the proof. Choice: no `Classical.choose`, zero fallback, or arbitrary selected functional occurs in a statement or predicate body; a coercivity base point is existential and is not a canonical choice.

There are no integrals, derivatives, compact-support predicates, Lp duality assertions, vector-valued measure assumptions, or weak subsequence claims in these statements. The compact-support, L∞-duality, vector-valued-duality and L¹-weak-compactness traps therefore do not apply. Division by ‖v‖ occurs only in coercivity: the set ‖v‖>1 is eventually true on the cobounded filter, and thus any zero-denominator value at v=0 cannot create a false asymptotic claim. On a bounded domain the filter is bottom by design; the note and linked definition explicitly state this convention.

## Mechanical warnings

The centrally run read-only `python3 -B tools/mfg.py coherence` completed with exit 1: the built book edition and built status edition are out of date (986 notes, 2 problems). Its only warnings concern open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; it also reports 388 upstream declarations without notes. No warning names this statement or its closure, and no nullary-Prop warning was emitted for it. The project definitions inspected here all take X/domain/operator parameters; none assumes a fixed Prop-valued claim with no arguments. The unrelated global edition/task/upstream findings do not establish statement infidelity, but coherence is not globally green. No rebuild, audit registration, approval, review command, or git mutation was run; this is a fidelity inspection of current files and the existing export, not a new kernel-check claim.

## Verdict and concrete failure evidence

Verdict: FAIL

The mathematical statement and independent challenge match and the proof sketch verifies the claimed project lemma. The failure is the explicit eligibility requirement in plan.md §7, decision of 22 November 2026: an unsourced project lemma must carry the `project-lemma` tag. This note has `sources: []`, says it is new to the project with no single source, but its exact front-matter tag list is `tags: ["analysis", "monotone-operators"]`. This is the concrete counterexample to compliance: the required tag is absent. There is no mathematical counterexample to the theorem, and this report does not pretend that a metadata defect refutes a true theorem. The note must be tagged as required and re-audited/recorded under the normal process. No file other than this requested comparison was changed for this audit.
