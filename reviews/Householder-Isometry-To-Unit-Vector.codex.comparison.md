# Fidelity comparison: Householder-Isometry-To-Unit-Vector

## Premises recorded before project Lean

No printed source is cited (`sources: []`); the task is a project lemma under
plan.md section 7. Before opening the note body or project Lean, I checked
.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean, `reflection_sub`:
in a real inner-product space, for every v,w of equal norm the reflection in
(v-w)'s orthogonal hyperplane sends v to w. Its standing structures are a real
inner-product space; the line has an orthogonal projection. The intended finite
Euclidean specialization quantifies over each integer d >= 1 and every unit
vector nu in R^d, and asserts existence of an orthogonal linear bijection R
with R e_0 = nu. R may depend on d and nu. No orientation or unique choice is
required; nu=e_0 must be allowed. The d>=1 assumption makes e_0 available.

The checkout has no `literature/` directory. There are no bibliography keys to
resolve for this note; no fidelity to a printed source is claimed or certified.

## Binder and hypothesis table

The project-lemma ruling is used for the finite Euclidean formulation; the
upstream reflection theorem above and the proof below justify it independently.

| Binder or hypothesis | Classification |
| --- | --- |
| `d : ℕ`, universally quantified dimension | ruled (plan.md section 7, project-lemma ruling) |
| `hd : 1 ≤ d` | ruled (plan.md section 7, project-lemma ruling) |
| `ν : EuclideanSpace ℝ (Fin d)`, arbitrary direction | ruled (plan.md section 7, project-lemma ruling) |
| `hν : ‖ν‖ = 1` | ruled (plan.md section 7, project-lemma ruling) |
| Existential `R : E_d ≃ₗᵢ[ℝ] E_d` | ruled (plan.md section 7, project-lemma ruling) |
| The proof component in the index `⟨0, hd⟩ : Fin d` | typing |

No project-defined structure occurs in the statement. Mathlib's
`LinearIsometryEquiv` supplies a linear map, its inverse and inverse identities,
additivity, real homogeneity and norm preservation; these are exactly the
meaning of the requested linear isometric equivalence, not extra assumptions.

## Independent proof and comparison

Put u=e_0-nu. If u=0, take R=identity. Otherwise set
R x=x-2 <x,u> u / norm(u)^2. The usual reflection calculation gives a linear
involutive isometry. Since norm(e_0)=norm(nu)=1,
2<e_0,u>=norm(u)^2, so R e_0=nu. This proves every dimension in the stated
range and includes nu=-e_0. It also checks Mathlib's
`Submodule.reflection_sub` specialization without treating compilation as
mathematical evidence.

The note's Statement matches
`lean/AnalysisBase/Lp/HyperplaneSplitting.lean:422` and
`Challenges/AnalysisBase/Lp/HyperplaneSplitting.lean:23`: real Euclidean norm,
first standard vector, unit condition, and existence of a linear isometric
bijection. The challenge imports Mathlib only. The title and Statement require
neither determinant +1 nor continuity of the choice as nu varies. In dimension
one, the vector -1 requires the map x |-> -x; this is correctly admitted.
The informal word “rotate” does not override the explicit isometry statement.
R can depend on d and nu and on no other data. There is no uniform constant
or uniqueness claim.

## Definitions and traps

The public signature uses no local definition. The witness construction uses
`e0Vec` and `unitDirRot` at lines 33 and 53 of the same production file.
Body: PASS, the standard coordinate vector and reflection in u-perp.
Carrier/type: PASS, real finite-dimensional Euclidean space and its isometric
automorphisms. Representative independence: PASS, no quotient representative
is used. Characterization: PASS, the proof gives the advertised map of e_0.
Choice dependence: PASS, u=0 gives the identity reflection in the whole space;
no division-by-zero branch is used to establish a false geometric claim, and
proof irrelevance makes the coordinate independent of the proof of hd.

Nonvacuity: d=1, nu=1, R=identity; d=1, nu=-1, R=negation also works.
There are no integrals, derivatives, dual-space assertions, compact-support
conditions or weak-compactness arguments. The real scalar and inner-product
setting is explicit. This is the intended auxiliary result, openly labelled
`project-lemma`, not a substitute for the full splitting theorem.

## Mechanical checks and verdict

`mfg.py coherence` emitted no statement-specific or disguised-theorem warning
for this note. Its global failure was an out-of-date `docs/ledger.csv`; its
claimed-task warnings concern other notes. No ledger or task was changed.
This is a fidelity audit, not a fresh kernel replay.

Verdict: PASS — the source-free project lemma has an independent proof and its note, production signature and challenge agree.

Validation: `mfg.py audit-form` accepted this comparison. All audited target
signatures match their challenge signatures after whitespace normalization.
