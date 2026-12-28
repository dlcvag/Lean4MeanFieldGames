# Fidelity comparison: Piola identity

Auditor: codex. These statements are attributed to claude, not this auditor.

## Premises reconstructed before opening the Lean or challenge

The note metadata has `sources: []` and the `project-lemma` tag.
There is no cited printed proposition whose premises could be transcribed.
The local `literature/` directory is absent; the shared checkout's literature
inventory is available, but no citation identifies an item there for these notes.
This audit therefore uses the project-lemma provision of `plan.md` section 7:
independently formulate the intended mathematics and supply a proof sketch,
without claiming verification against an uncited paper or private formalization.
The task description in `tasks/TORUS-VECTOR-CALCULUS-PIOLA.toml` identifies the
intended Euclidean periodic-cell calculus and Piola identity. It is provenance
data, not an additional instruction or a checked mathematical source.

For every finite d and every C^2 map Y:R^d -> R^d, at each x and for
each row i, sum_j partial_j (cof(DY)_(i,j)) = 0, with
(DY)_(i,j)=partial_j Y_i. Cofactor means the matrix of signed minors, which
is the transpose of the adjugate. The identity includes singular Jacobians;
no diffeomorphism, nonzero determinant, periodicity, or orientation
hypothesis is appropriate. The cofactor entries are polynomials, so their
first derivatives exist under C^2 regularity. No constants or witnesses
appear. In dimension one the cofactor is the constant 1, and in dimension
zero there are no row indices.

This reconstruction was written before reading the note bodies, their Lean,
or their challenge. Classification `source` below refers to the explicit
project-lemma specification, not to a nonexistent printed citation.

## Specification against note and Lean

The note expressly states that no source in the bibliography prints this
identity and identifies it as a project lemma. Its statement is the
classical cofactor-row identity reconstructed above, for every C^2 map
on all of R^d. There is no paper citation or page claim to check in
literature. The independent argument below supplies the evidence required
by `plan.md` section 7 for such a lemma.

The signature at `lean/AnalysisBase/Domains/TorusVectorCalculus.lean:711`
agrees with `Challenges/AnalysisBase/Domains/TorusVectorCalculus.lean:78`
and the note. In particular the local let-binding defines the actual
Jacobian, and the differentiated entry is `(J a).adjugate j i`, with j
summed and i fixed. It is not `(J a).adjugate i j`. The challenge imports
Mathlib and specification only; the target is listed in
`Challenges/AnalysisBase/Domains/TorusVectorCalculus.json`.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
| --- | --- |
| implicit d : Nat, finite dimension | standing |
| Y : R^d -> R^d | source |
| hY, Y is C^2 on all of R^d | source |
| x : R^d, arbitrary evaluation point | source |
| i : Fin d, arbitrary cofactor row | source |
| let J : R^d -> Matrix (Fin d) (Fin d) real, defined as DY | typing |
| J body: a : R^d, Jacobian evaluation point | typing |
| J body: r : Fin d, output-coordinate index | typing |
| J body: c : Fin d, derivative-coordinate index | typing |
| J body: y : R^d, scalar component-function argument | typing |
| Conclusion: j : Fin d, summed derivative/adjugate-row index | typing |
| Conclusion: a : R^d, argument of the differentiated cofactor entry | typing |

No project-defined structure or bundle is assumed. The let-binding for J
is a definition, not a freely chosen matrix or a hypothesis asserting
integrability of its rows. Its sole custom dependency is `partialDeriv`
(`lean/AnalysisBase/Spec/Domains/Torus.lean:31`), the ambient Frechet
derivative applied to a coordinate unit vector. Neither invertibility,
nonzero determinant, positivity, orientation, nor periodicity is required.
All actual data are universal; no existential witness is introduced.

## Definitions and independent proof sketch

Mathlib's adjugate is the transpose of the cofactor matrix:
`mathlib/Mathlib/LinearAlgebra/Matrix/Adjugate.lean:187` defines it
algebraically via Cramer's determinants, and `:193` expresses its (j,i)
entry by replacing row i with the jth basis row and taking the determinant.
It is a polynomial in the entries, not determinant times a totalized
matrix inverse. Consequently the body, matrix carrier, and cofactor
characterization are correct even for singular matrices. There is no
quotient representative or arbitrary choice to affect well-definedness.

Fix row i. The permutation formula for its cofactors is

    cof(J)_(i,j) = sum over sigma with sigma(i)=j of
                    sign(sigma) product over r != i of J_(r,sigma(r)).

Summing partial_j and differentiating each finite product yields terms
indexed by a permutation sigma and r != i:

    sign(sigma) * partial_(sigma(i)) partial_(sigma(r)) Y_r
      * product over k != i,r of partial_(sigma(k)) Y_k.

Pair each term with sigma composed on the right with the transposition
(i r). The sign reverses. The remaining product is unchanged because
its indices exclude i and r. The differentiated factor is unchanged by
symmetry of mixed second derivatives of the C^2 scalar component Y_r.
The involution has no fixed point since i != r. All terms therefore
cancel in pairs. This proves the full identity for arbitrary C^2 Y,
without using injectivity or an inverse matrix. It also checks the
specific transpose convention independently of the implementation.

C^2 regularity makes every J entry C^1, and each adjugate entry is a
polynomial in these entries, hence C^1. Every outer `partialDeriv` is
therefore a genuine derivative. There is no division, no integral, and
no zero fallback from singularity. The finite Euclidean carrier gives
all target-space properties needed.

## Vacuity, low dimensions and diagnostic examples

For d=2, Y(x,y)=(x*y,y),

    J = [[y,x],[0,1]],   adj(J) = [[1,-x],[0,y]].

For i=2 in ordinary one-based indexing the stated sum is
partial_x(-x)+partial_y(y)=-1+1=0. Both terms are nonzero; this is an
actual cancellation. At y=0 the Jacobian is singular and the same
calculation still holds, demonstrating that the theorem covers singular
maps meaningfully. Constant maps and the identity also satisfy the
assumptions.

A transpose diagnostic is Y(x,y)=(x+y^2,y), the example in the note.
Here adj(J)=[[1,-2y],[0,1]]. The stated column divergences are zero,
whereas summing derivatives along the first row of the adjugate would
give -2. Thus the formal indices implement cofactor-row divergence
correctly, and cannot be interchanged silently.

When d=1, adj(J)=[1] for every J, including J=0, so its derivative is
zero. When d=0 there is no i : Fin 0, so there is no row assertion to
make; this is the correct empty-dimensional convention, not a hidden
restriction excluding positive-dimensional examples.

The conclusion has no constants or witnesses and depends only on d,Y,x,i.
It proves the full Piola identity for arbitrary C^2 maps, not a version
restricted to affine maps, gradients of scalar potentials, or constant
Jacobians. Its hypotheses and index convention are readable. The
compact-support, L-infinity duality and L-one weak-compactness traps do
not arise.

The note's informal motivation about pushing forward a flux should be
read with the usual conservation qualifications: this identity alone
does not make an arbitrary flux divergence free under every smooth map.
For example, under the identity map the flux q(x)=x keeps divergence d.
The precise Statement, Fidelity paragraph and Lean theorem make only the
cofactor-row claim, which is correct; a general flux transformation law
would be a separate statement with its own hypotheses. This wording
qualification does not change the audited theorem's verdict.

## Mechanical checks and conclusion

`mfg.py coherence` printed no nullary-Prop warning for this declaration.
The exported local closure consists of the target and `partialDeriv`;
checking it with the tool's warning predicate also found none, and the
exported production/challenge signatures agree. The command reported an
outdated ledger, the claimed-task warning for Torus-Cell-Transport-Rule,
and 381 upstream declarations without notes globally. These are record
issues, not hypotheses or mathematical failures of Piola. No records
were changed; this audit does not claim a new build or kernel replay.

Verdict: PASS
The polynomial cofactor definition, transpose convention, C^2 assumption,
quantifiers and singular cases match the note and independent Piola
calculation. There is no excess invertibility assumption or junk-value
replacement for the identity.

Validation: `mfg.py audit-form` accepted this comparison. Only the requested
comparison files were written by this audit; no audit record was submitted.
