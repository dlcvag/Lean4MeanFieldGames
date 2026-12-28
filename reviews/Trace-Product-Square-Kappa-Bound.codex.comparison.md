# Fidelity comparison: Trace-Product-Square-Kappa-Bound

Auditor: codex.

## Premises first — source reconstruction

Written before opening the full note, its Lean module, or its challenge. The citation metadata says `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, standing assumptions, or conventions. The citation/fidelity search identifies this as a project lemma, not a transcription of a published theorem. No source premise will be inferred from the implementation or attributed to a paper. The applicable route is the project-lemma ruling in plan.md section 7: inspect the disclosure and supply an independent mathematical proof sketch. The reconstruction of the proposed lemma below is explicitly a reconstruction of the project claim, not of an unavailable source.

## Project claim and comparison

Quantify over d∈ℕ, κ∈ℝ, and real d-by-d matrices K,R. Assume κ≥0, K−κI is positive semidefinite, and R is symmetric. The asserted bound is κ² tr(R²) ≤ tr(KRKR). There are no external standing assumptions. `sources: []`, `project-lemma` and the Fidelity disclosure identify a project lemma, not a printed-source theorem.

The note's Statement agrees with `lean/AnalysisBase/Convex/TraceSquareInequalities.lean:88` and `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean:28`; their full signatures agree after whitespace normalization. Lean's `κ • 1` is scalar times the identity matrix. No positive dimension or commuting-matrix condition was added.

## Binder and hypothesis table

All free data below are universally quantified; local `let` bindings are fixed formulas, not existential choices. With no printed source, mathematical binders use the project-lemma ruling rather than being labelled source premises.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | ruled (plan.md section 7, project-lemma ruling) |
| `κ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hκ : 0 ≤ κ` | ruled (plan.md section 7, project-lemma ruling) |
| `K : Matrix (Fin d) (Fin d) ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `R : Matrix (Fin d) (Fin d) ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `hK : (K - κ • 1).PosSemidef` | ruled (plan.md section 7, project-lemma ruling) |
| `hR : R.IsSymm` | ruled (plan.md section 7, project-lemma ruling) |

## Independent proof and semantic checks

The PSD assumption on K−κI implies K is symmetric. Choose an orthogonal diagonalization K=U diag(λ_i) Uᵀ. Testing K−κI on eigenvectors gives λ_i≥κ≥0. Set B=UᵀRU; it is symmetric. Cyclic trace and B_ij=B_ji give tr(R²)=Σ_ij B_ij² and tr(KRKR)=Σ_ij λ_iλ_j B_ij². Since λ_iλ_j≥κ², summing proves the result. This proof does not require simultaneous diagonalization or commutation.

Definition checks pass: `Matrix.PosSemidef` is Hermitian symmetry together with all quadratic-form inequalities, `IsSymm` is transpose equality, and over ℝ these are the intended notions. The carrier is the space of all finite real matrices. Bodies characterize the concepts, with no quotients, arbitrary representatives or choice-dependent output. The orthogonal basis used in a proof is not part of the statement. No project-defined structures occur.

Nonvacuity and endpoints: K=κI with arbitrary symmetric R gives equality; κ=0 is included; d=0 has empty traces and gives 0≤0. The sign of κ cannot simply be dropped: in dimension one, κ=−1, K=0, R=1 satisfies K−κI≥0 but would assert 1≤0. Symmetry of R also matters: K=diag(1,2), κ=1 and R=[[0,1],[-1,0]] would give −2≤−4. These tests check substantive hypotheses rather than showing inconsistency. No derivatives, integrals or divisions can introduce junk values.

The exact coefficient κ² depends only on the input lower bound κ. There is no existential coercivity constant or chosen witness. The result proves precisely the stated algebraic bound. The dimension and exponent endpoints in this statement are retained; the known compact-support, duality, weak-compactness and vector-valued-space traps do not arise.

Verdict: PASS
The proposed lemma is true, its lower spectral bound has the necessary sign, and the note and both formal signatures agree.

## Mechanical warnings and scope of validation

`mfg.py coherence` reported an out-of-date `docs/ledger.csv` (1641 notes, one problem), plus claimed-task warnings for Power-Convexity-Criterion and Trace-Product-Square-Dimension-Bound. No warning specific to this statement was printed. The global notice that 379 upstream declarations lack notes is a documentation backlog, not an additional mathematical hypothesis. No argument-free project `Prop` warning occurred; the existing export lists only this theorem in its local statement closure. Direct inspection also found no project-defined bundle or hidden field: the module imports Mathlib only. No other auditor’s comparison was read. This is a fidelity audit, not a new build or kernel replay. The comparison is checked with `mfg.py audit-form`.
