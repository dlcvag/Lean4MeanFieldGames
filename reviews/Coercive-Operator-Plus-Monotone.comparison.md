# Fidelity comparison: Coercive-Operator-Plus-Monotone

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before reading Lean

No printed source is cited: `sources: []` and the citation/Fidelity scan identifies a standard result new to this project, without a single source. There is no claimed printed theorem to check in `literature/`; plan.md §7's project-lemma rule applies. Independently, before opening Lean/challenge or the full Statement: for every real normed space X, subset D and maps A,B:X→X', if A is coercive on D and B is monotone on D, then A+B is coercive on D. Coercivity means that some v₀∈D satisfies <A(v),v−v₀>/‖v‖→+∞ along D at infinity. The same v₀ works. Monotonicity gives <B(v),v−v₀>≥<B(v₀),v−v₀>; the normalized lower bound is eventually at least −2‖B(v₀)‖ when ‖v‖≥‖v₀‖ and ‖v‖>0. Thus no monotonicity of A or boundedness of B is required.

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
| hA: IsCoerciveOperator D A | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hA.v₀ : X (existential) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA.hv₀ : v₀ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA.Tendsto (((A v) − (A v₀))(v−v₀)/‖v‖) (cobounded X ⊓ principal D) atTop | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. Quantifies every threshold eventually at infinity within the domain. |
| hA.v : X (variable of the quotient) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB: IsMonotoneOperator D B | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hB.v₁ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB.hv₁ : v₁ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB.v₂ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB.hv₂ : v₂ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB.0 ≤ (B v₁ − B v₂)(v₁−v₂) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion: IsCoerciveOperator D (A+B) | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| conclusion.v₀ : X (existential) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.hv₀ : v₀ ∈ D | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.Tendsto ((((A+B) v) − ((A+B) v₀))(v−v₀)/‖v‖) (cobounded X ⊓ principal D) atTop | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. Quantifies every threshold eventually at infinity within the domain. |
| conclusion.v : X (variable of the quotient) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |

## Independent proof, dependence and nonvacuity

For the base point v₀ supplied by hA, the centered quotient for A+B is the quotient for A plus (B(v)−B(v₀))(v−v₀)/‖v‖. For v∈D the latter is nonnegative by monotonicity and nonnegativity of the norm; at v=0 Lean's total division also gives 0, and that point is asymptotically irrelevant. Thus eventual domination preserves divergence to +∞. No norm estimate for B, monotonicity of A, or completeness is used. This proves the general normed-space statement allowed by section 14.

The conclusion can use hA's exact base point, so witnesses depend on D,A and the chosen coercivity witness; the existential conclusion makes no stronger canonicity or uniform-rate assertion. For X=ℝ, D=ℝ, A(v) the functional w↦vw and B=0, the quotient at v₀=0 is |v| and all hypotheses hold on an unbounded set. The same theorem also covers bounded D by the stated convention. The note's proof idea correctly uses the **centered** B difference, so its domination statement is valid. This is the full declared perturbation lemma, expressed readably with no extra premise.

## Definition checks and known traps

For the project predicates used here, `lean/AnalysisBase/Spec/Monotone/Basic.lean` was inspected directly. Body: mathematically correct—monotonicity is the nonnegative pairing of differences; coercivity is the centered quotient at infinity with an actual base point in the domain; hemicontinuity is continuity on the full closed parameter interval for every test vector. Carrier/type: real normed X and its continuous real dual; `StrongDual` has the operator norm topology. The operators are total, but monotonicity/coercivity constrain only the named domain, while hemicontinuity also sees its connecting segments. Representative independence: these are actual vectors and continuous linear functionals, with no quotient representative. Characterization: these are the exact displayed properties, not merely one-way sufficient bundles; the generalized domains/settings are identified above and justified by the proof. Choice: no `Classical.choose`, zero fallback, or arbitrary selected functional occurs in a statement or predicate body; a coercivity base point is existential and is not a canonical choice.

There are no integrals, derivatives, compact-support predicates, Lp duality assertions, vector-valued measure assumptions, or weak subsequence claims in these statements. The compact-support, L∞-duality, vector-valued-duality and L¹-weak-compactness traps therefore do not apply. Division by ‖v‖ occurs only in coercivity: the set ‖v‖>1 is eventually true on the cobounded filter, and thus any zero-denominator value at v=0 cannot create a false asymptotic claim. On a bounded domain the filter is bottom by design; the note and linked definition explicitly state this convention.

## Mechanical warnings

The centrally run read-only `python3 -B tools/mfg.py coherence` completed with exit 1: the built book edition and built status edition are out of date (986 notes, 2 problems). Its only warnings concern open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; it also reports 388 upstream declarations without notes. No warning names this statement or its closure, and no nullary-Prop warning was emitted for it. The project definitions inspected here all take X/domain/operator parameters; none assumes a fixed Prop-valued claim with no arguments. The unrelated global edition/task/upstream findings do not establish statement infidelity, but coherence is not globally green. No rebuild, audit registration, approval, review command, or git mutation was run; this is a fidelity inspection of current files and the existing export, not a new kernel-check claim.

## Verdict and concrete failure evidence

Verdict: FAIL

The mathematical statement and independent challenge match and the proof sketch verifies the claimed project lemma. The failure is the explicit eligibility requirement in plan.md §7, decision of 22 November 2026: an unsourced project lemma must carry the `project-lemma` tag. This note has `sources: []`, says it is new to the project with no single source, but its exact front-matter tag list is `tags: ["analysis", "monotone-operators"]`. This is the concrete counterexample to compliance: the required tag is absent. There is no mathematical counterexample to the theorem, and this report does not pretend that a metadata defect refutes a true theorem. The note must be tagged as required and re-audited/recorded under the normal process. No file other than this requested comparison was changed for this audit.
