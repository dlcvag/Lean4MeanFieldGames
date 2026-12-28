# Fidelity audit: Zmatrix-Invertible-Inverse-Nonneg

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

The map x -> Ax must be bijective; A must be a unit and its actual two-sided
inverse must have nonnegative entries. There is no right-hand-side restriction.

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
| `[DecidableEq ι]` (unit/inverse target only) | typing |
| `i : ι` in inverse conclusion (every row) | ruled (plan.md section 7, project-lemma ruling) |
| `j : ι` in inverse conclusion (every column) | ruled (plan.md section 7, project-lemma ruling) |
| Vectors `x,y : ι → ℝ` universally quantified in injectivity | ruled (plan.md section 7, project-lemma ruling) |
| Equality `A.mulVec x = A.mulVec y` in injectivity | ruled (plan.md section 7, project-lemma ruling) |
| Right-hand side `b : ι → ℝ` universally quantified in surjectivity | ruled (plan.md section 7, project-lemma ruling) |
| Solution `x : ι → ℝ` existentially quantified in surjectivity | ruled (plan.md section 7, project-lemma ruling) |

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

The Statement matches `zMatrix_mulVec_bijective` at
`lean/NumericsBase/Schemes/MonotoneMatrix.lean:189` and
`zMatrix_isUnit_and_inv_nonneg` at
`lean/NumericsBase/Schemes/MonotoneMatrix.lean:196`. The challenge counterparts
are at `Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:31` and
`Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:38`; their signatures agree.
Bijective means injective and surjective on the entire real vector space.
`IsUnit A` means a genuine two-sided multiplicative inverse, not merely a
nonzero matrix. The other conjunct quantifies over every inverse entry.

Independent proof: the positive-maximum argument for w = x-y gives x <= y
from Ax <= Ay. Applying it in both directions when Ax = Ay gives injectivity.
The map is a linear endomorphism of a finite-dimensional real vector space,
so rank-nullity gives surjectivity and a unique inverse linear map, hence an
inverse matrix B. For every coordinate vector e_j >= 0, comparison applied to
0 and B e_j gives B e_j >= 0. Its i-th component is B_ij, proving entrywise
nonnegativity. This also handles the zero-dimensional space.

The inverse matrix is uniquely determined by A; a solution depends only on A
and the arbitrary right-hand side, not on choices or a hidden sign restriction.
There is no numerical constant in the conclusion. Mathlib's matrix inverse
has a zero fallback for singular matrices, as checked in
`.lake/packages/mathlib/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean:163`.
The explicit `IsUnit A` conjunct and the preceding injectivity argument rule
that fallback out. The proof also establishes determinant invertibility before
using the inverse identity. Positivity alone would be a weak target because of
that fallback; the actual conjunction is the full required claim. The generated
note excerpt shows only the first declaration, but the front matter names both
and the second was checked directly. No warning specific to these two targets
was emitted by coherence.

Verdict: PASS
Both bijectivity and genuine inverse positivity match the note, without using
singular-matrix junk values.

Form validation: `mfg.py audit-form` (checked after writing this comparison).
