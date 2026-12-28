# Fidelity comparison: Isometry-Eigenvalues-On-Circle

## Source premises reconstructed first

Source: `literature/books/foundations/Brezis2011.pdf`, Proposition 11.37, printed p. 370, with the preceding definition on p. 369 and complex-space conventions in §11.4. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies this book.

Before opening the target Lean and challenge, the source premises are: H is an arbitrary complex Hilbert space; T is any bounded complex-linear operator H → H satisfying ∀u∈H, ‖Tu‖=‖u‖. For every complex scalar λ, if there exists u≠0 with Tu=λu, then |λ|=1. The eigenvector is existential inside the eigenvalue hypothesis, not an arbitrary vector allowed to be zero. The conclusion is inclusion of the entire point spectrum in the unit circle, without a surjectivity assumption. Completeness and the inner product belong to the source's setting but are not used by the norm-cancellation argument. No constants or choices are existentially produced.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe level `u_1` | typing | Polymorphic carrier only. |
| `E : Type u_1` | ruled | `plan.md` section 14, functional analysis and target-space rules: use a normed space when only norm geometry is needed; proof below. |
| `[NormedAddCommGroup E]` | ruled | `plan.md` section 14: underlying normed additive structure of the generalized setting; proof below. |
| `[NormedSpace ℂ E]` | ruled | `plan.md` section 14: complex normed space instead of complex Hilbert space; complex scalars come from the cited spectral result. |
| `T : E →L[ℂ] E` | source | Arbitrary bounded complex-linear endomorphism. Continuity and linearity are bundled, not extra hypotheses. |
| `hT : ∀ u, ‖T u‖ = ‖u‖` | source | Isometry assumption. |
| `u : E` quantified in `hT` | source | Norm preservation holds at every vector. |
| `μ : ℂ` in the eigenvalue set | source | Every complex eigenvalue is tested. |
| Existential `x : E` | source | Eigenvector witness for the chosen μ. |
| `x ≠ 0` | source | Essential part of the eigenvector definition. |
| `T x = μ • x` | source | Eigenvector equation. |
| Universal element of the subset conclusion / point of `Metric.sphere 0 1` | source | The set inclusion asserts modulus one for every eigenvalue. |

No project-defined structure or bundle occurs in the statement. There are no additional implicit space hypotheses from the surrounding section.

## Source, note, and Lean

The source's first assertion is exactly the advertised point-spectrum inclusion. The note explicitly records the generalization from complex Hilbert spaces to complex normed spaces, and both its Statement and its title match that scope. This is not a restriction to an easier spectral statement: the designated source clause is itself about eigenvalues, while the other clauses have separate notes.

The production declaration at `lean/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:192` and the challenge in `Challenges/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean` use the identical set comprehension, nonzero witness, norm-preservation hypothesis and unit sphere. `Metric.sphere (0 : ℂ) 1` means distance to zero equals one, hence complex modulus equals one. No unwanted assumption of an eigenvector's existence is made globally; it is the premise of each member of the inclusion.

Independent proof of the section 14 generalization: given any nonzero eigenvector x, norm preservation and absolute homogeneity give ‖x‖ = ‖Tx‖ = |μ|‖x‖. A norm separates points, so ‖x‖>0; cancellation yields |μ|=1. Neither an inner product nor a limit or completeness is used. This covers any complex normed space and serves the cited spectral-operator result directly.

## Definitions, vacuity, and dependencies

Definition body: PASS; the explicit eigenvalue predicate is precisely existence of a nonzero eigenvector. Carrier: PASS; scalars are ℂ and vectors are in E. Independence of representatives: PASS; these are actual vectors, with no quotient-representative choice. Characterization: PASS; both directions of membership are definitional. Arbitrary choice: PASS; the existential is not replaced by `Classical.choose` or a default vector. No project-defined predicate needs field expansion.

The conclusion contains no constants or chosen witnesses. The eigenvector may depend on μ and T, exactly as in the source. Hypotheses are satisfiable: T=identity on ℂ gives eigenvalue 1; multiplication by any unit complex number gives that eigenvalue. The zero space is permitted and has no eigenvalues, making the inclusion empty in that legitimate case rather than rendering all instances vacuous. The proof's cancellation is protected by x≠0. No derivatives, integrals, infinite-dimensional `finrank`, inverse fallback, or division at zero occurs in the target. Compact-support, scalar-L∞-duality, vector-valued integrability and L¹ weak-subsequence traps do not occur. The statement uses ordinary normed-space language and makes no stronger claim that its whole spectrum lies on the circle.

## Mechanical warnings and review scope

`python3 tools/mfg.py coherence` was run read-only for this batch. It emitted no warning for this statement and no nullary-`Prop` warning for its definition closure. Its exit status 1 was due to an out-of-date built book edition; the other reported warnings concerned unrelated paper tasks and uncovered upstream declarations. None is a hidden premise of this theorem. The production declaration and its independent challenge were inspected; no compilation or audit-recording command was run. No other system's comparison was read.

Verdict: PASS

The source clause, note and Lean target agree, with all setting changes explicitly justified above and no excess hypothesis.
