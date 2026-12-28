# Fidelity audit: Zmatrix-Sup-Norm-Stability

## Premises reconstructed before reading Lean

The front matter has `sources: []` and the tag `project-lemma`: there is no
printed source or citation to reconstruct or verify in `literature/`. This is
therefore a project-lemma audit under plan.md section 7, not an attribution to
a book theorem. Before opening the statement bodies or Lean, the independent
mathematical formulation to test is as follows.

Let I be an arbitrary finite index set and A a real square matrix indexed by I.
Let delta be a real number with delta > 0. Assume A(i,j) <= 0 for every distinct
i,j, and sum_j A(i,j) >= delta for every i. All vector inequalities are
coordinatewise. Vectors range over all real functions on I. Empty I is allowed;
then the vector space is zero dimensional and the assertions hold trivially.
No mesh, irreducibility, symmetry, or boundary condition is assumed.

For every vector x, max_i |x(i)| <= delta^(-1) max_i |(Ax)(i)|, with the norm
of the empty vector equal to zero. The factor must be exactly delta^(-1).

## Binder and hypothesis table

Rows marked as applying to each target are shared verbatim by those targets.
Nested quantifiers are spelled out; no project bundle is a target premise.

| Binder or hypothesis | Classification |
| --- | --- |
| `ι : Type u` (each target; arbitrary index carrier) | ruled (plan.md section 7, project-lemma ruling) |
| Universe `u` | typing |
| `[Fintype ι]` (each target; finite index set) | ruled (plan.md section 7, project-lemma ruling) |
| `A : Matrix ι ι ℝ` (each target) | ruled (plan.md section 7, project-lemma ruling) |
| `δ : ℝ` (each target) | ruled (plan.md section 7, project-lemma ruling) |
| `hδ : 0 < δ` (each target) | ruled (plan.md section 7, project-lemma ruling) |
| `hoff : ∀ k j, j ≠ k → A k j ≤ 0` (each target) | ruled (plan.md section 7, project-lemma ruling) |
| `k : ι` in `hoff` (arbitrary row) | ruled (plan.md section 7, project-lemma ruling) |
| `j : ι` in `hoff` (arbitrary column) | ruled (plan.md section 7, project-lemma ruling) |
| `j ≠ k` in `hoff` (off-diagonal restriction) | ruled (plan.md section 7, project-lemma ruling) |
| `hrow : ∀ k, δ ≤ ∑ j, A k j` (each target) | ruled (plan.md section 7, project-lemma ruling) |
| `k : ι` in `hrow` (every row) | ruled (plan.md section 7, project-lemma ruling) |
| `j : ι` in the row sum (all columns) | ruled (plan.md section 7, project-lemma ruling) |
| Internal bundle `IsZMatrixWithMargin A δ`: parameters `ι`, `[Fintype ι]`, `A`, `δ` as above | ruled (plan.md section 7, project-lemma ruling) |
| Bundle field `offDiag_nonpos : ∀ k j, j ≠ k → A k j ≤ 0` (same nested binders as `hoff`) | ruled (plan.md section 7, project-lemma ruling) |
| Bundle field `margin_le_rowSum : ∀ k, δ ≤ ∑ j, A k j` (same nested binders as `hrow`) | ruled (plan.md section 7, project-lemma ruling) |
| `x : ι → ℝ` (every real vector) | ruled (plan.md section 7, project-lemma ruling) |

## Source, definitions, and common checks

The Fidelity section explicitly calls this a project lemma; `sources: []` makes
no bibliographic claim. The unnamed earlier formalization is provenance, not a
checkable printed theorem. No source citation is present to check in
`literature/`; no claim of paper coverage is established here. The mathematical
premises above were written before opening the note bodies, solution or challenge.
The project-lemma ruling, rather than an invented source, justifies the table's
mathematical binders. The proof sketch below supplies its required independent
justification. These are arbitrary finite real matrices, as the notes say.

The target signatures contain no project-defined bundle; their proofs construct
`IsZMatrixWithMargin` from exactly `hoff` and `hrow`. Its two fields are included
above to check for hidden premises. At
`lean/NumericsBase/Schemes/MonotoneMatrix.lean:48`, its definition has these
separate verdicts: body PASS (exactly the two entry conditions); carrier PASS
(real square matrices on a finite type); representative independence PASS
(actual functions, no quotient); characterization PASS (equivalent to the two
conditions, with positivity of delta deliberately separate); arbitrary choice
PASS (no chosen data or fallback). The prose uses a positive margin only when
`hδ` is supplied. Matrix-vector multiplication is the finite sum over columns;
function order is pointwise. Decidable equality adds no mathematical restriction.

Nonvacuity: on `Fin 2`, take A = delta times the identity for any delta > 0.
Off-diagonal entries are zero and each row sum equals delta. A non-diagonal
example is [[2,-1],[-1,2]] with delta = 1. Empty index sets give the unique
zero-dimensional vector and matrix; the conclusions remain valid (the empty
matrix is the identity of its one-element matrix ring). No nonempty assumption
is silently needed. At delta = 0, A = [0], x = [1], y = [0] shows why the strict
margin cannot be dropped. There are no integrals, derivatives, support,
measure-theoretic representatives, dual-space identifications or weak-compactness
claims: the four known traps in plan.md section 7 do not enter. No hypothesis
assumes the desired conclusion. The finite real setting is readable and directly
useful for discrete monotone linear systems.

`mfg.py coherence` completed with 1577 notes and zero problems. It emitted no
argument-free Prop warning for these targets. Its general notice about 369
upstream declarations without notes is not a hidden hypothesis. No compilation,
challenge replay, or audit recording was performed for this fidelity review.

## Note against Lean and independent proof

The target at `lean/NumericsBase/Schemes/MonotoneMatrix.lean:203` and the
challenge at `Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:44` have
identical signatures. The ordinary Pi norm on `ι → ℝ` is the finite supremum
of the absolute coordinate values, not the Euclidean norm. This is confirmed
by `pi_norm_le_iff_of_nonneg` in
`.lake/packages/mathlib/Mathlib/Analysis/Normed/Group/Constructions.lean:317`.
Thus the Lean inequality is precisely the Statement's infinity-norm inequality.

Independent proof: write c = ||Ax||_infinity >= 0 and t = c/delta >= 0.
For the constant vector t, (A t)_k = t sum_j A_kj >= c. Both Ax and A(-x)
are componentwise <= c, so comparison gives x <= t and -x <= t. Hence
|x_k| <= t for all k and ||x||_infinity <= t. The comparison used here follows
by taking a positive maximum of w: nonpositive off-diagonal entries imply
(Aw)_k >= w_k sum_j A_kj >= delta w_k > 0, contradicting Aw <= 0.
For empty indices, both norms are zero.

The constant is exactly delta^(-1), uniform in x, the number of indices, and
A provided the same positive lower row-sum bound is retained. It does not
assert that every family of mesh matrices possesses such a common delta:
the note's mesh-uniform application is conditional on that stated uniform
margin. Since hδ ensures delta != 0, no totalized division fallback enters.
The estimate is sharp: for A = delta times identity and any nonzero x, equality
holds. It neither assumes nor returns an unspecified stability constant and
is the entire claimed bound. Coherence emitted no target-specific warning.

Verdict: PASS
The norm, factor, quantifiers and strict positive margin match the stated
supremum-norm stability result.

Form validation: `mfg.py audit-form` (checked after writing this comparison).
