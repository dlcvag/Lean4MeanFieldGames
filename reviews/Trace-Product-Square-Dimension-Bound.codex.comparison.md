# Fidelity comparison: Trace-Product-Square-Dimension-Bound

Auditor: codex.

## Premises first — source reconstruction

Written before opening the full note, its Lean module, or its challenge. The citation metadata says `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, standing assumptions, or conventions. The citation/fidelity search identifies this as a project lemma, not a transcription of a published theorem. No source premise will be inferred from the implementation or attributed to a paper. The applicable route is the project-lemma ruling in plan.md section 7: inspect the disclosure and supply an independent mathematical proof sketch. The reconstruction of the proposed lemma below is explicitly a reconstruction of the project claim, not of an unavailable source.

## Project claim and comparison

For every natural number d and every pair of real d-by-d matrices K,R, assume K is positive semidefinite and R symmetric. The claim is (tr(KR))² ≤ d tr(KRKR). There are no source standing assumptions to add. The note has `sources: []`, the `project-lemma` tag and an explicit no-printed-source disclosure, satisfying plan.md section 7's provenance rule. The private origin is not evidence of a published correspondence.

The Statement matches `lean/AnalysisBase/Convex/TraceSquareInequalities.lean:35` and `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean:21`. Their complete theorem signatures agree after whitespace normalization. In particular there is no commutativity, invertibility, strict positivity, or positive-dimension assumption. Although the declaration name mentions division by d, the actual statement is the multiplied inequality, including d=0.

## Binder and hypothesis table

All free data below are universally quantified; local `let` bindings are fixed formulas, not existential choices. With no printed source, mathematical binders use the project-lemma ruling rather than being labelled source premises.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `K : Matrix (Fin d) (Fin d) ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `R : Matrix (Fin d) (Fin d) ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hK : K.PosSemidef` | ruled (plan.md section 7, project-lemma ruling) |
| `hR : R.IsSymm` | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and semantic checks

Let S be the symmetric positive semidefinite square root of K and A=SRS. A is symmetric, even when KR is not. Cyclicity of finite trace gives tr(A)=tr(KR) and tr(A²)=tr(KRKR). If λ₁,…,λ_d are the real eigenvalues of A, Cauchy–Schwarz gives (Σλ_i)² ≤ d Σλ_i². This proves the proposed claim for singular K as well; empty sums prove d=0. No basis or square-root choice survives in the conclusion.

Definitions: Mathlib's `Matrix.PosSemidef` has body “Hermitian and nonnegative quadratic form”; on real finite matrices Hermitian means symmetric and its finitely supported test vectors comprise all vectors. `Matrix.IsSymm` is transpose equality. These bodies, their real matrix carriers, their characterization of the intended concepts, and independence of representatives/choices all pass. Matrix multiplication and trace are the usual finite sums, not entrywise multiplication or a squared trace substituted for a trace of a square. No project structures need field expansion.

Nonvacuity: K=R=I in every positive dimension gives d²=d·d. An informative noncommuting case is K=diag(1,2), R=[[0,1],[1,0]]: tr(KR)=0, tr((KR)²)=4. This also checks that the theorem does not silently identify tr((KR)²) with the Frobenius norm squared of KR (which is 5 here). No integral, derivative fallback, or division occurs. d=0 is a legitimate empty-matrix boundary case, not the only satisfiable case.

There are no existential constants or witnesses; the coefficient is exactly d, independent of K and R. The standard finite-dimensional statement is readable and is the full stated project lemma, not a replacement for a claimed displacement-convexity theorem. The compact-support, L∞-duality, L¹ weak-compactness and general vector-target traps are inapplicable to this finite algebraic inequality.

Verdict: PASS
The note, challenge and Lean state the same true project lemma, including zero dimension and noncommuting matrices.

## Mechanical warnings and scope of validation

`mfg.py coherence` reported an out-of-date `docs/ledger.csv` (1641 notes, one problem), plus claimed-task warnings for Power-Convexity-Criterion and Trace-Product-Square-Dimension-Bound. The warning specific to this note says task `CONVEX-PSD-TRACE-SQUARE-INEQUALITIES` is still claimed although the theorem is proved. That is a task-status inconsistency and adds no premise or weakening. The global notice that 379 upstream declarations lack notes is a documentation backlog, not an additional mathematical hypothesis. No argument-free project `Prop` warning occurred; the existing export lists only this theorem in its local statement closure. Direct inspection also found no project-defined bundle or hidden field: the module imports Mathlib only. No other auditor’s comparison was read. This is a fidelity audit, not a new build or kernel replay. The comparison is checked with `mfg.py audit-form`.
