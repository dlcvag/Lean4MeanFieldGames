# Fidelity comparison: Regularized-Strong-Variational-Inequality

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before reading Lean

No printed source is cited: `sources: []`; the citation/Fidelity scan calls this a project consequence of Strong-VI-Reflexive. No printed theorem is asserted, so there is no source-page attribution to verify in `literature/`. Under plan.md §7's project-lemma rule, before opening Lean/challenge or the full Statement, independently reconstruct: let X be a real reflexive Banach space and K a closed convex subset; let A,B:X→X' be monotone and hemicontinuous on K, with B coercive on K. For every fixed ε>0 there exists u∈K such that <A(u)+εB(u),v−u>≥0 for every v∈K. Coercivity supplies nonemptiness of K. The operator A+εB inherits monotonicity, hemicontinuity and coercivity, so the standard reflexive-space coercive variational-inequality existence argument applies. The solution may depend on all data and ε, without uniqueness or uniformity as ε→0.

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
| K : Set X | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| A : X → StrongDual ℝ X | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| B : X → StrongDual ℝ X | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hX : Surjective (inclusionInDoubleDual ℝ X) | ruled | plan.md section 14 (real normed functional analysis) and §7 decision of 22 November 2026 on project lemmas; independent proof below. This is the standard reflexivity condition; completeness follows as explained below. |
| hX.Φ : StrongDual ℝ (StrongDual ℝ X) (universal) | source | FGU reflexive Banach standing setting, expressed by the canonical map onto the double dual. |
| hX.x : X (existential preimage) | source | Expansion of the same reflexivity condition. |
| hX: inclusionInDoubleDual x = Φ | source | Expansion of the same reflexivity condition. |
| hK : Convex ℝ K | source | FGU theorem thm:monotone.abstract-weak, local TeX lines 801–808. |
| hK_closed : IsClosed K | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. Closedness puts the weak solution in K for the Minty upgrade. |
| ε : ℝ | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hε : 0 < ε | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hA_mono: IsMonotoneOperator K A | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hA_mono.v₁ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_mono.hv₁ : v₁ ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_mono.v₂ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_mono.hv₂ : v₂ ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_mono.0 ≤ (A v₁ − A v₂)(v₁−v₂) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_hemi: IsHemicontinuousOperator K A | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hA_hemi.u : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_hemi.hu : u ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_hemi.v : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_hemi.hv : v ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_hemi.w : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_hemi.ContinuousOn (t ↦ A ((1−t)u+tv)(w)) [0,1] | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hA_hemi.t : ℝ (variable of the scalar continuous function) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_mono: IsMonotoneOperator K B | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hB_mono.v₁ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_mono.hv₁ : v₁ ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_mono.v₂ : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_mono.hv₂ : v₂ ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_mono.0 ≤ (B v₁ − B v₂)(v₁−v₂) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_coer: IsCoerciveOperator K B | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hB_coer.v₀ : X (existential) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_coer.hv₀ : v₀ ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_coer.Tendsto (((B v) − (B v₀))(v−v₀)/‖v‖) (cobounded X ⊓ principal K) atTop | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. Quantifies every threshold eventually at infinity within the domain. |
| hB_coer.v : X (variable of the quotient) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_hemi: IsHemicontinuousOperator K B | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. |
| hB_hemi.u : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_hemi.hu : u ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_hemi.v : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_hemi.hv : v ∈ K | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_hemi.w : X (universal) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_hemi.ContinuousOn (t ↦ B ((1−t)u+tv)(w)) [0,1] | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| hB_hemi.t : ℝ (variable of the scalar continuous function) | source | FGU local TeX, def:prelim, lines 783–796; expanded predicate, not an extra hidden premise. |
| conclusion.u : X (existential solution) | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. FGU Minty remark rmk:hemicontinuous-upgrade, lines 832–840, applied to A+εB. |
| conclusion.hu : u ∈ K | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. FGU Minty remark rmk:hemicontinuous-upgrade, lines 832–840, applied to A+εB. |
| conclusion.v : X (universal test point) | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. FGU Minty remark rmk:hemicontinuous-upgrade, lines 832–840, applied to A+εB. |
| conclusion.hv : v ∈ K | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. FGU Minty remark rmk:hemicontinuous-upgrade, lines 832–840, applied to A+εB. |
| conclusion.0 ≤ (A+ε • B) u (v−u) | ruled | plan.md §7 decision of 22 November 2026 on project lemmas; independent proof below. FGU Minty remark rmk:hemicontinuous-upgrade, lines 832–840, applied to A+εB. |

## Independent proof, dependence and nonvacuity

Set C=A+εB. The pairing-of-differences identity proves monotonicity of C from those of A,B and ε>0. For fixed segment endpoints and test vector, C's scalar pairing is the sum of the continuous A pairing and ε times the continuous B pairing, proving hemicontinuity. At B's coercivity base point Q_C≥εQ_B→∞, so C is coercive. The weak variational inequality theorem in FGU (`thm:monotone.abstract-weak`, local TeX lines 801–808) supplies u∈closure K with C(v)(v−u)≥0 for all v∈K. Closedness gives u∈K. Test at u+t(v−u), 0<t≤1, divide by t>0 and let t↓0; hemicontinuity gives C(u)(v−u)≥0. This reconstructs the existence argument, rather than assuming the final conclusion as a bundled premise.

The paper's reflexive Banach standing assumption agrees with surjectivity of the canonical embedding: this embedding is an isometry by Hahn–Banach; the continuous double dual is complete because ℝ is; an onto isometry transfers completeness to X. Thus omitting a separate CompleteSpace binder loses no mathematical premise. Coercivity explicitly supplies a point of K, so omitting K.Nonempty does not allow an empty constraint set. The proof remains in the section 14 functional-analysis setting.

The witness u may depend on X,K,A,B and the fixed ε; the theorem does not promise uniqueness, a canonical choice, an ε-independent bound, or convergence as ε↓0. Its outer ∃u precedes ∀v∈K: one point works for every test point. For X=ℝ, K=ℝ, A=0, B(v)(w)=vw and any ε>0, all assumptions hold and u=0 satisfies the conclusion. If ε were zero and A the constant functional w↦w, B(v)(w)=vw on K=ℝ, the claimed conclusion would fail for every u by choosing v=u−1; the strict positivity protects a genuine endpoint. The conclusion is the strong VI with C evaluated at u, not just the weaker inequality with C evaluated at v. The abstract statement is exactly the declared regularization consequence, with no claim of full MFG existence.

## Definition checks and known traps

For the project predicates used here, `lean/AnalysisBase/Spec/Monotone/Basic.lean` was inspected directly. Body: mathematically correct—monotonicity is the nonnegative pairing of differences; coercivity is the centered quotient at infinity with an actual base point in the domain; hemicontinuity is continuity on the full closed parameter interval for every test vector. Carrier/type: real normed X and its continuous real dual; `StrongDual` has the operator norm topology. The operators are total, but monotonicity/coercivity constrain only the named domain, while hemicontinuity also sees its connecting segments. Representative independence: these are actual vectors and continuous linear functionals, with no quotient representative. Characterization: these are the exact displayed properties, not merely one-way sufficient bundles; the generalized domains/settings are identified above and justified by the proof. Choice: no `Classical.choose`, zero fallback, or arbitrary selected functional occurs in a statement or predicate body; a coercivity base point is existential and is not a canonical choice.

There are no integrals, derivatives, compact-support predicates, Lp duality assertions, vector-valued measure assumptions, or weak subsequence claims in these statements. The compact-support, L∞-duality, vector-valued-duality and L¹-weak-compactness traps therefore do not apply. Division by ‖v‖ occurs only in coercivity: the set ‖v‖>1 is eventually true on the cobounded filter, and thus any zero-denominator value at v=0 cannot create a false asymptotic claim. On a bounded domain the filter is bottom by design; the note and linked definition explicitly state this convention.

## Mechanical warnings

The centrally run read-only `python3 -B tools/mfg.py coherence` completed with exit 1: the built book edition and built status edition are out of date (986 notes, 2 problems). Its only warnings concern open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; it also reports 388 upstream declarations without notes. No warning names this statement or its closure, and no nullary-Prop warning was emitted for it. The project definitions inspected here all take X/domain/operator parameters; none assumes a fixed Prop-valued claim with no arguments. The unrelated global edition/task/upstream findings do not establish statement infidelity, but coherence is not globally green. No rebuild, audit registration, approval, review command, or git mutation was run; this is a fidelity inspection of current files and the existing export, not a new kernel-check claim.

## Verdict and concrete failure evidence

Verdict: FAIL

The mathematical statement and independent challenge match and the proof sketch verifies the claimed project lemma. The failure is the explicit eligibility requirement in plan.md §7, decision of 22 November 2026: an unsourced project lemma must carry the `project-lemma` tag. This note has `sources: []`, says it is new to the project with no single source, but its exact front-matter tag list is `tags: ["analysis", "monotone-operators"]`. This is the concrete counterexample to compliance: the required tag is absent. There is no mathematical counterexample to the theorem, and this report does not pretend that a metadata defect refutes a true theorem. The note must be tagged as required and re-audited/recorded under the normal process. No file other than this requested comparison was changed for this audit.
