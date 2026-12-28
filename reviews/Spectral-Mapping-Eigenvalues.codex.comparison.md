# Fidelity comparison: Spectral-Mapping-Eigenvalues

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before note and Lean inspection

Brezis (2011), §11.4, Proposition 11.32, printed p.367, equation (21): universally quantify a complex Banach space E, a bounded complex-linear endomorphism T, and a complex polynomial Q. The printed assertion is Q(EV(T))=EV(Q(T)). Here EV(T)={λ : ∃x≠0, Tx=λx}, as defined on p.366. The displayed source does not explicitly restrict Q to nonconstant polynomials. This matters: for a nonzero space and an eigenvalue-free operator (e.g. the right shift on ℓ²), a constant Q=c gives Q(EV(T))=∅ but EV(cI)={c}. Thus the source's eigenvalue assertion needs a nonconstant-polynomial qualification or another treatment of constants. The source proof factors Q(t)−μ with nonzero leading coefficient, so it silently needs Q−μ not identically zero. No compactness, self-adjointness or finite dimensionality is assumed. Eigenvalue witnesses can depend on Q,T and the individual spectral value; the equality asserts only existence, not a common eigenvector for every root.

Source checked directly in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to the 2011 book. Only citation metadata was inspected before this reconstruction; no note body, project Lean, challenge, or other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| Universe `u_1` | typing | Size parameter only. |
| `E : Type u_1` | source | Underlying complex vector space. |
| `[NormedAddCommGroup E]` | ruled | Completeness is omitted under plan.md section 14; the algebraic proof below establishes the generalized claim. |
| `[NormedSpace ℂ E]` | source | The complex scalar setting preceding Proposition 11.32. |
| `T : E →L[ℂ] E` | source | Bounded complex-linear endomorphism. |
| `Q : Polynomial ℂ` | source | Complex polynomial Q. |
| `hQ : 0 < Q.natDegree` | ruled | Explicitly disclosed restricted/corrected case, under plan.md section 7, owner decision of 22 November 2026, “Restricted statements and project lemmas”; the Statement names degree at least one and Fidelity explains the printed broader claim and its failure. |
| Left set binder `μ : ℂ` | source | Arbitrary candidate eigenvalue of Q(T). |
| Left existential `x : E` | source | Eigenvector witness may depend on μ,T,Q. |
| Left condition `x ≠ 0` | source | Eigenvectors must be nonzero. |
| Left condition `aeval T Q x = μ • x` | source | Eigenvector equation for Q(T). |
| Image-function binder `t : ℂ` | source | Polynomial evaluated at each scalar eigenvalue. |
| Right set binder `t : ℂ` | source | Candidate eigenvalue of T. |
| Right existential `x : E` | source | Eigenvector witness for this t. |
| Right condition `x ≠ 0` | source | Nonzero eigenvector requirement. |
| Right condition `T x = t • x` | source | Eigenvector equation for T. |

`ContinuousLinearMap` and `Polynomial` are upstream bundles. The former carries precisely a function, complex linearity and continuity; the latter finite polynomial data. No project-defined structure or extra bundled premise appears.

## Comparison and independent checks

Source against note: two changes are disclosed correctly: E need only be normed, and Q must be nonconstant. The second is essential, not merely an easy-case tactic. For the unilateral right shift S on complex ℓ², there is no eigenvalue: if Sx=λx and λ≠0, induction from the first coordinate forces x=0; if λ=0, injectivity of S does the same. With Q=c, the source's left image Q(EV(S)) is empty, but EV(Q(S))=EV(cI)={c}. This is a counterexample to the unqualified printed equation (21), not to the note's corrected theorem.

The plan.md §7 restricted-statement conditions are met: the Statement explicitly says degree at least one, the Statement is true, and the Fidelity section explicitly contrasts this with the printed assertion and explains the omitted constant case. This comparison does not treat the corrected restricted assertion as evidence for the false unqualified source claim. Source bookkeeping observation: there is no Brezis misprint file under `paper_registry/misprints/`, and no corresponding 11.32/spectral-mapping entry was found in `docs/SPEC_CHANGES.md`. The note documents the mathematical correction, but the source-misprint register still needs that entry; no other file is changed in this audit. The classification above uses the explicit §7 ruling, not a nonexistent recorded source-specific approval.

Independent proof, also justifying removal of completeness under plan.md section 14: a T-eigenvector of eigenvalue t is a Q(T)-eigenvector of eigenvalue Q(t), by polynomial evaluation. Conversely, fix μ and a nonzero x with (Q(T)−μI)x=0. Since deg Q≥1, the nonzero polynomial Q−μ splits over ℂ into a nonzero scalar times finitely many factors X−t_j. If none of t_j is an eigenvalue of T, all T−t_j I are injective; their product is injective, contradiction. Hence μ=Q(t_j) for an eigenvalue t_j. This argument uses only linear algebra and algebraic closure, so no completeness is needed.

Note against Lean: the declarations at `lean/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:79` and `Challenges/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:26` have identical signatures, including the section's normed complex-space binders. `0 < Q.natDegree` excludes every constant polynomial, including zero despite its natural degree convention. `Polynomial.aeval T Q` uses composition for multiplication of operators and scalar multiplication of the identity for constants, exactly Q(T). The image and the two explicitly nonzero existential eigenvector predicates are correctly ordered. The equation does not demand that every root of Q−μ be an eigenvalue.

Definition checks: the eigenvalue sets have the correct scalar carrier and quantify actual nonzero vectors. They characterize point spectrum exactly, independently of representatives or arbitrary choices. No project `Prop` is used as a theorem-like assumption. No numerical constants occur. The inverse-direction eigenvalue t and its eigenvector may depend on μ,T,Q; the forward direction can reuse the original eigenvector. No simultaneous choice or uniform dependency is asserted.

Nonvacuity: E=ℂ, T=aI, Q=X² satisfies the premise and gives both sides {a²}. The zero space gives two empty sets. The right-shift test with nonconstant Q also gives empty eigenvalue sets, consistent with the injective-product argument. There are no derivatives, integrals or divisions in the assertion, and the degree fallback cannot make the premise true for Q=0. Readability is standard spectral theory. It is the full nonconstant polynomial point-spectrum equality, not a one-way inclusion or a finite-dimensional substitute. The Lp, compact-support and weak-L¹ traps are absent.

Verdict: PASS

The corrected nonconstant-polynomial statement is true, its source deviation is explicit, and its Lean/challenge quantifiers agree with the note. The missing source-misprint register entry is reported above without changing another file.

## Mechanical warnings and scope

The root auditor ran `python3 tools/mfg.py coherence` without `--write`. There was no warning for this statement and no zero-argument `Prop` warning in its closure. The command's failure was the unrelated built-book edition being out of date; its task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reported an aggregate 331 upstream declarations without notes. None supplies or hides a premise here. This is a source/statement audit, not a fresh compilation or kernel replay. No other comparison was read; no audit was recorded.
