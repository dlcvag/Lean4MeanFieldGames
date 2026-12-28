# Fidelity comparison: McCann-Matrix-Trace-Bound

Auditor: codex.

## Premises first — source reconstruction

Written before opening the full note, its Lean module, or its challenge. The citation metadata says `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, standing assumptions, or conventions. The citation/fidelity search identifies this as a project lemma, not a transcription of a published theorem. No source premise will be inferred from the implementation or attributed to a paper. The applicable route is the project-lemma ruling in plan.md section 7: inspect the disclosure and supply an independent mathematical proof sketch. The reconstruction of the proposed lemma below is explicitly a reconstruction of the project claim, not of an unavailable source.

## Project claim and comparison

For every natural d≥1, every pair of real d-by-d matrices K,R with K positive semidefinite and R symmetric, and arbitrary real scalars m,P,P′, assume P≥0 and (1−1/d)P≤mP′. The claim is P tr(KRKR)+(mP′−P)(tr(KR))²≥0. In particular P′ is an independent scalar, not a derivative binder; neither m≥0 nor a function U is assumed.

The note explicitly calls this a pointwise matrix project lemma with no printed source, and has `sources: []` and `project-lemma`. Thus its reference to McCann describes its intended application, not a verified citation or a claim to prove the full displacement-convexity criterion. This distinction is stated in Fidelity. The Statement matches `lean/AnalysisBase/Convex/TraceSquareInequalities.lean:164` and `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean:36`; the full signatures agree after whitespace normalization.

## Binder and hypothesis table

All free data below are universally quantified; local `let` bindings are fixed formulas, not existential choices. With no printed source, mathematical binders use the project-lemma ruling rather than being labelled source premises.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `hd : 1 ≤ d` | ruled (plan.md section 7, project-lemma ruling) |
| `K : Matrix (Fin d) (Fin d) ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `R : Matrix (Fin d) (Fin d) ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hK : K.PosSemidef` | ruled (plan.md section 7, project-lemma ruling) |
| `hR : R.IsSymm` | ruled (plan.md section 7, project-lemma ruling) |
| `m : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `P : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `P′ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hP0 : 0 ≤ P` | ruled (plan.md section 7, project-lemma ruling) |
| `hMcCann : (1 - 1 / (d : ℝ)) * P ≤ m * P′` | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and semantic checks

Put q=tr(KRKR) and s=(tr(KR))². To obtain s≤dq independently, write K=S² with S symmetric PSD. A=SRS is symmetric, tr(A)=tr(KR), tr(A²)=q, and Cauchy–Schwarz on A's eigenvalues gives s≤dq. Since d>0 and P≥0, the desired expression is at least (mP′−(1−1/d)P)s, which is nonnegative by the two scalar inequalities s≥0 and the hypothesis. No sign of m or P′ separately is used.

Definitions: `PosSemidef` includes symmetry and nonnegativity on all vectors, `IsSymm` means transpose equality, trace and multiplication are ordinary matrix operations. Their bodies, carriers and characterization pass; there are no project bundles, quotient representatives, or arbitrary-choice outputs. The only denominator is the real cast of d; `hd` makes it strictly positive, so there is no Lean division-by-zero interpretation. No derivatives or integrals are evaluated.

Nonvacuity: d=1, K=R=[1], P=m=P′=1 gives the strict conclusion 1≥0. P=0 and d=1 are both retained endpoints. d=0 is deliberately excluded because the defining scalar condition contains 1/d, which has no ordinary mathematical meaning there. PSD includes singular K and R need not be PSD or commute with K. For example, d=2, K=I, R=diag(1,−1), P=m=P′=1 gives 2≥0.

There are no existential constants or witnesses; the coefficient 1−1/d depends only on d, and the conclusion uses the given scalars. The readable algebraic target matches the advertised scope; it does not purport to establish regularity, transport geodesics, or a functional theorem. None of the compact-support, duality, L¹ weak-compactness or infinite-dimensional vector-target traps apply.

Verdict: PASS
The pointwise scalar interpretation is explicit, the denominator is legitimate, and the note, Lean and challenge coincide.

## Mechanical warnings and scope of validation

`mfg.py coherence` reported an out-of-date `docs/ledger.csv` (1641 notes, one problem), plus claimed-task warnings for Power-Convexity-Criterion and Trace-Product-Square-Dimension-Bound. No warning specific to this statement was printed. The global notice that 379 upstream declarations lack notes is a documentation backlog, not an additional mathematical hypothesis. No argument-free project `Prop` warning occurred; the existing export lists only this theorem in its local statement closure. Direct inspection also found no project-defined bundle or hidden field: the module imports Mathlib only. No other auditor’s comparison was read. This is a fidelity audit, not a new build or kernel replay. The comparison is checked with `mfg.py audit-form`.
