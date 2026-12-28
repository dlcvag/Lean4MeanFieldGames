# Fidelity comparison: Rigid-Displacement

## Source premises reconstructed before reading Lean

Source inspected: `literature/papers/TemamStrang1980/TemamStrang1980.pdf`,
Temam and Strang, *Functions of Bounded Deformation*, journal pp. 7–21 (1980).
The local worktree has no literature folder; the repository's main checkout copy
was read. Printed pp. 9 and 17 were also visually checked to resolve OCR.
This section was written before opening the target Lean or challenge; only the
notes' citation metadata and Fidelity paragraphs had been located at this stage.

Standing setting (p. 9, §1.1, (1.1)): Ω is an open bounded subset of real N-space,
with C¹ boundary, locally on one side of that boundary. N is arbitrary (the
motivating cases are 2 and 3). Coordinates are orthonormal; all component indices
range from 1 to N. Functions in L¹ are equivalence classes for Lebesgue measure.
The strain is εᵢⱼ(u) = (∂ⱼuᵢ + ∂ᵢuⱼ)/2, with derivatives interpreted as
distributions, hence tested against arbitrary compactly supported smooth scalar
functions in Ω. M₁(Ω) denotes finite bounded measures. Definition 1.1 and its
following paragraph require u ∈ L¹(Ω;ℝᴺ) and equivalently all εᵢⱼ(u) ∈ M₁(Ω).
The norm printed in (1.4) is the sum of component measure norms plus the L¹ norm;
it must not silently be identified with a Frobenius total variation norm.

At (2.10)–(2.11), p. 17, a rigid field has existential parameters a ∈ ℝᴺ and an N by N matrix b with bᵀ = −b, and satisfies u(x) = a + bx. The printed kernel identity concerns distributions on Ω. The forward assertion needs neither connectedness nor boundary regularity; the reverse assertion on disconnected Ω would require componentwise motions, so it is not safe to import that reverse assertion without qualification.

No other system's comparison has been read.


## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; E d = EuclideanSpace ℝ (Fin d), including d = 0 | ruled (plan.md, section 14) |
| r : E d → E d, field on all ambient space | ruled (plan.md, section 14) |
| a : E d, existential translation | source |
| B : E d →L[ℝ] E d, existential linear part | source |
| x : E d in skew-adjointness, universally quantified | source |
| y : E d in skew-adjointness, universally quantified | source |
| ∀ x y, inner (B x) y = −inner x (B y) | source |
| x : E d in the representation, universally quantified | source |
| ∀ x, r x = a + B x | source |

## Source → note → Lean

`IsRigidMotion`, `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean:93`,
unfolds to precisely the existential translation and skew-adjoint linear part in the
Statement. A linear map of finite-dimensional Euclidean space is automatically
continuous, so `→L[ℝ]` adds no analytic restriction. Taking the inner-product identity
on coordinate vectors gives Bᵢⱼ = −Bⱼᵢ, and bilinearity proves the converse.
No orientation, dimension-three cross product, or finite isometry is substituted.
The witnesses a and B depend on r, not on a subsequently chosen test or point.

The source describes fields on Ω and the project describes ambient affine fields.
Restriction gives every source field of the displayed form; the same affine formula
extends it to ambient space. This justifies the concrete ambient encoding under
plan.md section 14. At d = 0 there is one field and the same formula holds. The
note correctly qualifies its explanatory kernel assertion by connectedness: the
unqualified reverse implication of (2.10)–(2.11) would fail on a disconnected union
of two balls with different translations. That reverse implication is not this
predicate or this audit's target.

## Definition verdicts

- Body: PASS. Exactly r(x) = a + Bx and B skew-adjoint.
- Carrier/type: PASS. All real Euclidean vector fields, with no boundedness or
  integrability restriction. This is the pointwise ambient notion the Statement names.
- Representatives: PASS for that stated carrier. It is intentionally pointwise, not
  an L¹-quotient predicate: changing a constant field at one point in positive
  dimension can destroy `IsRigidMotion`. The source's distributional kernel must
  instead be read as having a rigid representative; no invariance under point
  modifications is asserted for this definition.
- Characterization: PASS. The matrix and operator descriptions are equivalent by the
  coordinate calculation above, not merely compatible examples.
- Arbitrary choice: PASS. Only existential quantification; no selected witness or
  fallback value. There are no integrals or derivatives in the body.

Nonvacuity is witnessed by B = 0 and any a, as in
`isRigidMotion_const` in `lean/AnalysisBase/BoundedVariation/DeformationBasic.lean`.
For d = 2 a nonzero skew matrix also gives a nonconstant example. This is a definition,
not a weakened substitute for the converse kernel theorem. Its binders are readable.

## Mechanical checks and scope

`mfg.py coherence` completed with 1088 notes and 0 problems. It printed no
argument-free Prop warning for this statement. It also reported a global backlog
of 426 upstream declarations without notes; that documentation count is not an
extra mathematical premise. No other system's comparison or audit fixture was read.
This is a fidelity audit of the source, note, definitions and signatures; no new build
or audit record was made. The six requested theorem signatures were checked directly
against `Challenges/AnalysisBase/BoundedVariation/DeformationBasic.lean` and agree.

Verdict: PASS
The definition exactly expresses an ambient infinitesimal rigid displacement,
with the pointwise-versus-distributional distinction made explicit above.
