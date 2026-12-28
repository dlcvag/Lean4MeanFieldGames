# Fidelity comparison: Matrix-Variance-Positive-Semidefinite

Auditor: codex.

## Premises first — source reconstruction

Written before opening the full note, its Lean module, or its challenge. The citation metadata says `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, standing assumptions, or conventions. The citation/fidelity search identifies this as a project lemma, not a transcription of a published theorem. No source premise will be inferred from the implementation or attributed to a paper. The applicable route is the project-lemma ruling in plan.md section 7: inspect the disclosure and supply an independent mathematical proof sketch. The reconstruction of the proposed lemma below is explicitly a reconstruction of the project claim, not of an unavailable source.

## Project claim and comparison

Quantify over a measure space (α,μ), d∈ℕ, a real weight m, and a real d-by-d matrix field R. Assume m(x)≥0 for every x, ∫m=1, every R(x) is symmetric, and every entry of mR and mR² is integrable. Define M and R₂ by their entrywise integrals. The claim is both the centered identity R₂−M²=∫m(R−M)² and positive semidefiniteness of R₂−M². No finiteness of μ or separate measurability of unweighted R is needed.

The note has the required project-lemma tag and no citations; Fidelity describes a generalization from a private unit-cube formalization, rather than claiming a printed theorem. The general measure-space version is allowed by plan.md section 14; the proof below verifies that no compact-domain continuity or probability-measure hypothesis has been silently lost. `lean/AnalysisBase/Convex/TraceSquareInequalities.lean:194` and `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean:52` have matching complete signatures and matching three `let` bodies. The note states both conjuncts of the Lean conclusion.

## Binder and hypothesis table

All free data below are universally quantified; local `let` bindings are fixed formulas, not existential choices. With no printed source, mathematical binders use the project-lemma ruling rather than being labelled source premises.

| Binder or hypothesis | Classification |
|---|---|
| universe of `α : Type*` | typing |
| `α : Type*` | ruled (plan.md section 14, general measure spaces) |
| `[MeasurableSpace α]` | typing |
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `μ : Measure α` | ruled (plan.md section 14, general measure spaces) |
| `m : α → ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hm_nonneg : ∀ x, 0 ≤ m x` | ruled (plan.md section 7, project-lemma ruling) |
| `hm_mass : ∫ x, m x ∂μ = 1` | ruled (plan.md section 7, project-lemma ruling) |
| `R : α → Matrix (Fin d) (Fin d) ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hR_symm : ∀ x, (R x).IsSymm` | ruled (plan.md section 7, project-lemma ruling) |
| `hR_int : ∀ i j, Integrable (fun x ↦ m x * R x i j) μ` | ruled (plan.md section 7, project-lemma ruling) |
| `hRR_int : ∀ i j, Integrable (fun x ↦ m x * (R x * R x) i j) μ` | ruled (plan.md section 7, project-lemma ruling) |
| bound `x : α` in pointwise hypotheses and integrands | typing |
| bound `i : Fin d` in entrywise hypotheses and definitions | typing |
| bound `j : Fin d` in entrywise hypotheses and definitions | typing |
| `let M := Matrix.of (fun i j ↦ ∫ x, m x * R x i j ∂μ)` | ruled (plan.md section 7, project-lemma ruling) |
| `let R2 := Matrix.of (fun i j ↦ ∫ x, m x * (R x * R x) i j ∂μ)` | ruled (plan.md section 7, project-lemma ruling) |
| `let diff2 := Matrix.of (fun i j ↦ ∫ x, m x * ((R x - M) * (R x - M)) i j ∂μ)` | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof, including integrability

First, m is integrable: a nonintegrable Bochner integrand has integral zero, whereas its given integral is one. This is also the pinned Mathlib lemma `MeasureTheory.integrable_of_integral_eq_one` in `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:236`. Thus the mass hypothesis cannot be satisfied by the junk integral.

Expand m(R−M)²=mR²−mRM−mMR+mM². Each entry of the first term is integrable by hRR_int. Entries of the two cross terms are finite sums of constant multiples of entries of mR, hence integrable by hR_int. Entries of the last term are constants times the integrable m. Therefore diff2's integrands are integrable too, before any integral linearity is used. Integrating the expansion gives R₂−M²−M²+M²=R₂−M² without assuming RM=MR pointwise. M is symmetric by entrywise integration; R−M is symmetric. For any vector v,

vᵀ diff2 v = ∫ m(x) ‖(R(x)−M)v‖₂² dμ ≥ 0.

The integrand is integrable because its expanded quadratic form is a finite linear combination of the integrable entries just established. Symmetry also passes through integration. This proves both conjuncts over arbitrary measures; no compactness, sigma-finiteness, completeness of the base measure, or choice of representative is required.

Definitions separately checked: the three local bodies are exactly the intended matrix moments; their carriers are real finite matrices; they are well defined for actual functions and invariant under μ-almost-everywhere changes of the weighted entries; they characterize the moments, rather than introducing an arbitrary matrix satisfying an inequality; and they make no `Classical.choose` choice. `Matrix.of` is the usual function-to-matrix identification. `PosSemidef` includes Hermitian symmetry and all quadratic-form tests, equivalent here to symmetric PSD. There are no project-defined structures or hidden assumption fields. Pointwise symmetry and nonnegativity are stronger than a.e. variants, but they are the explicit scope of this project lemma, not a purported transcription of a more general printed theorem.

Nonvacuity: on a one-point probability space with m=1 and constant symmetric R, all integrability hypotheses hold and the variance is zero. For a nonzero variance, take d=1, a two-point probability space with equal weights, m=1 and R=±1: M=0, R₂=1 and diff2=1. d=0 is retained, with the same nonvacuous mass condition and empty matrices. No derivatives or divisions occur.

There is no unknown constant. M depends only on μ,m,R, R₂ likewise, and diff2 uses that prescribed M, not an existentially chosen center. The ordinary mathematical wording is accurate, including the implied integrability of m. The full variance identity and PSD conclusion are present. No compact-support, duality, or L¹ weak-subsequence claim appears; the matrix target is finite dimensional, so no missing Banach-space assumption is hidden.

Verdict: PASS
All integrals are genuine under the stated assumptions, the general measure-space proof is valid, and the note agrees with both formal statements.

## Mechanical warnings and scope of validation

`mfg.py coherence` reported an out-of-date `docs/ledger.csv` (1641 notes, one problem), plus claimed-task warnings for Power-Convexity-Criterion and Trace-Product-Square-Dimension-Bound. No warning specific to this statement was printed. The global notice that 379 upstream declarations lack notes is a documentation backlog, not an additional mathematical hypothesis. No argument-free project `Prop` warning occurred; the existing export lists only this theorem in its local statement closure. Direct inspection also found no project-defined bundle or hidden field: the module imports Mathlib only. No other auditor’s comparison was read. This is a fidelity audit, not a new build or kernel replay. The comparison is checked with `mfg.py audit-form`.
