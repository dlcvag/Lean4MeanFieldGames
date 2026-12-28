# Fidelity audit: Zmatrix-Comparison-Principle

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

For every x,y, Ax <= Ay must imply x <= y. For every real function c on I
with c(i) >= 0 for every i, the same implication must hold for A + diag(c).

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
| `[DecidableEq ι]` (diagonal target only) | typing |
| `x : ι → ℝ` (both targets) | ruled (plan.md section 7, project-lemma ruling) |
| `y : ι → ℝ` (both targets) | ruled (plan.md section 7, project-lemma ruling) |
| `h : A *ᵥ x ≤ A *ᵥ y` (first target) | ruled (plan.md section 7, project-lemma ruling) |
| `d : ι → ℝ` (diagonal target) | ruled (plan.md section 7, project-lemma ruling) |
| `hd : ∀ k, 0 ≤ d k` (diagonal target) | ruled (plan.md section 7, project-lemma ruling) |
| `k : ι` in `hd` (every diagonal entry) | ruled (plan.md section 7, project-lemma ruling) |
| `h : (A + diagonal d) *ᵥ x ≤ (A + diagonal d) *ᵥ y` | ruled (plan.md section 7, project-lemma ruling) |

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

The Statement matches both targets in
`lean/NumericsBase/Schemes/MonotoneMatrix.lean:176` and
`lean/NumericsBase/Schemes/MonotoneMatrix.lean:182`, and their challenge
counterparts at `Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:18` and
`Challenges/NumericsBase/Schemes/MonotoneMatrix.lean:24`. The signatures agree,
including the added diagonal, arbitrary x and y, and componentwise conclusions.

Independently, let w = x-y. If some w_i > 0, choose a maximum w_k > 0 by
finiteness. Then (Aw)_k - w_k sum_j A_kj = sum_j A_kj(w_j-w_k) >= 0:
the diagonal term vanishes and all other terms are products of nonpositive
numbers. Hence (Aw)_k >= delta w_k > 0, contradicting Aw <= 0. Adding a
nonnegative diagonal preserves all off-diagonal signs and increases each row
sum, so the same argument applies. The empty case needs no maximum.

There are no existential constants or witnesses in either conclusion; every
admissible delta and every nonnegative d are allowed. The targets give the full
claimed comparison principles, not a special case. No division or inverse junk
value is involved. The coherence warning that this result is proved while task
`SCHEMES-ZMATRIX-COMPARISON` is claimed concerns workflow metadata, not fidelity.

Verdict: PASS
Both comparison statements faithfully express the project's stated lemma and
follow from exactly the listed premises.

Form validation: `mfg.py audit-form` (checked after writing this comparison).
