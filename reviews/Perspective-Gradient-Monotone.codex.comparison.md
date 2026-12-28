# Fidelity comparison — Perspective-Gradient-Monotone

## Source reconstruction (written before reading the note and Lean)

Source: `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`.
Assumption 1, lines 412–421, assumes H and its momentum derivative are C¹ on
[0,1] × ℝ. For every x in [0,1], H(x,p)/|p| tends to +∞ as |p| tends to ∞,
and H_pp(x,p)>0 for every real p. Fix an arbitrary such x. The sign convention
at lines 262–264 is L(x,v)=sup over all real p of (-vp-H(x,p)). Remark 2.1
makes L and L_v C¹ and L strictly convex in its real velocity variable.
The perspective is F(x,j,m)=sup_p(-jp-mH(x,p)); for every real j and strictly
positive real m it equals m L(x,j/m) (lines 323–330). There is no assertion here
that this real formula represents the extended-valued perspective at m=0.

The uniqueness proof at lines 640–652 writes the gradient pairing between two positive-density states as a sum of two tangent deficits, weighted by the opposite positive masses. Both deficits are nonnegative, and strict convexity implies equality exactly when the velocities j₁/m₁ and j₂/m₂ coincide. This is a pointwise ingredient, not the full PDE uniqueness theorem or the operator theorem of Proposition 3.14 (lines 1119–1134), which has additional functional and growth assumptions.


## Binder and hypothesis classification

Every listed theorem is universally quantified over its outer binders. Rows
shared by two theorems apply separately to each occurrence. Bound variables
inside hypotheses and conclusions are also identified below.

| Binder or hypothesis | Classification |
|---|---|
| L : ℝ → ℝ in both theorems | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| L' : ℝ → ℝ in both theorems, explicit derivative values | typing |
| hL : ConvexOn ℝ Set.univ L, nonnegative theorem | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| hL : StrictConvexOn ℝ Set.univ L, equality theorem | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| j₁ : ℝ in each theorem | source |
| m₁ : ℝ in each theorem | source |
| j₂ : ℝ in each theorem | source |
| m₂ : ℝ in each theorem | source |
| hm₁ : 0 < m₁ in each theorem | source |
| hm₂ : 0 < m₂ in each theorem | source |
| hL'₁ : HasDerivAt L (L' (j₁/m₁)) (j₁/m₁) in each theorem | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| hL'₂ : HasDerivAt L (L' (j₂/m₂)) (j₂/m₂) in each theorem | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |

## Comparison and independent proof

Verdict: PASS

This is the pointwise integrand calculation actually present in the uniqueness
proof. The note explains that it does not prove the operator theorem or PDE
uniqueness. The signs agree after substituting jᵢ=-φᵢ_t, mᵢ=φᵢ_x. Simultaneously
reversing the two differences does not change their product. The equality
condition is exactly equality of velocities, not equality of flux-density states.

Independent proof of the scalar generalization: put vᵢ=jᵢ/mᵢ and dᵢ=L'(vᵢ).
Expand the pairing to obtain
m₁[L(v₁)-L(v₂)-d₂(v₁-v₂)] + m₂[L(v₂)-L(v₁)-d₁(v₂-v₁)].
Both brackets are nonnegative by supporting-line inequalities. For strictly
convex L differentiable at the base point each is strictly positive when
v₁≠v₂: equality with a tangent at a distinct point would make L affine on
the intervening segment, contradicting strict convexity. Positive masses
therefore force equality only at equal velocities. Conversely equal velocities
give identical derivative coefficients and pairing zero. No spatial regularity
or integral assumption is needed, justifying plan.md section 14 generality.

Both signatures at `lean/AnalysisBase/Convex/Perspective.lean:265` and line 287
match the note and `Challenges/AnalysisBase/Convex/Perspective.lean:68` and
line 80. For L(v)=v², L'(v)=2v, states (1,1),(0,1) give pairing 2; states
(1,1),(2,2) give pairing 0. These test nonvacuity and the essential ray equality
case. Strict convexity is required only for the equivalence. With L=0,
different velocities also give zero, so it could not be dropped there.
All denominators are positive and both derivative assumptions assert genuine
derivatives. There is no integral whose value can vanish by nonintegrability.
No constants or existential choices occur: the assertion is uniform over the
specified function and both states, with no assertion of uniform strictness.

## Closure, mechanical checks, and scope

These are theorem audits. Their statement closures use standard real arithmetic,
Mathlib calculus, convexity, order and filters; there is no project-defined
structure or bundle with hidden fields to classify. In particular, the separate
extended-real `AnalysisBase.Convex.perspective` later in the solution module is
not used in these statements. The scalar function is written explicitly.
Body: correct on the stated domain. Carrier: real scalar functions and real
coordinate pairs, as in the source at fixed x. Representative independence:
there is no quotient or representative choice. Characterization: the displayed
formula specifies the function exactly, rather than merely imposing a property.
Arbitrary choice: none in these formulas; any existential witness is discussed
above. No unmentioned coercivity or uniformity is supplied by an instance.

`mfg.py coherence` was run read-only. It printed no statement-specific warning
and no nullary Prop warning for these targets. It exited 1 because the built
book and status editions are out of date, and noted 475 upstream declarations
without notes project-wide. These are not mathematical failures of this
statement; no generated output was changed. This audit does not claim a new
build, kernel replay, or challenge-check run. The challenge signatures and
JSON target lists were inspected as text, including every secondary target.

The citation key `almadehRankingMeanFieldPlanning2026` was checked in
`bibliography/mfgv10_nn.bib`, against the local source title and authors.
The source passages were read directly, before the note and Lean. The existing
misprint list was checked; none of its corrections changes these formulas.
No other system's comparison was read. The support/measure, L∞ duality,
vector target-space, and L¹ weak-compactness traps do not apply to these
finite-dimensional scalar, pointwise statements. There are no integrals,
Sobolev boundary conditions, a.e. identifications, or limits of weak sequences
in their conclusions. All filenames in this comparison are repository-relative.

Validation: `mfg.py audit-form` is run on all six completed comparisons.
