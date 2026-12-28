# Fidelity comparison — Perspective-Function-Convex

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

Remark 2.1, line 446, asserts joint convexity in (j,m) at each fixed x, as a supremum of linear functions. On the finite positive-density domain this quantifies over any two real fluxes, positive masses, and nonnegative convex weights summing to one. Strict convexity of the perspective itself is not asserted.


## Binder and hypothesis classification

Every listed theorem is universally quantified over its outer binders. Rows
shared by two theorems apply separately to each occurrence. Bound variables
inside hypotheses and conclusions are also identified below.

| Binder or hypothesis | Classification |
|---|---|
| L : ℝ → ℝ, arbitrary scalar function | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| hL : ConvexOn ℝ Set.univ L | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| p : ℝ × ℝ in the perspective function | typing |
| two points in ℝ × (0,∞) quantified by ConvexOn | ruled (plan.md section 7, disclosed positive-density restriction) |
| nonnegative real weights a,b with a+b=1 in ConvexOn | standing |

## Comparison and independent proof

Verdict: PASS

The note states precisely convexity on the positive-density half-plane and
explicitly distinguishes it from convexity of the extended-valued supremum.
The restriction satisfies plan.md section 7: the Statement names the domain,
and Fidelity explains what is left out. There is a mathematical reason to
exclude the endpoint for this real-valued formula: for L(v)=v², its totalized
value at (j,m)=(1,0) is 0, whereas at (1,1) it is 1 and at their midpoint
(1,1/2) it is 2. Thus simply including m=0 would violate convexity (2>1/2).
No claim of full extended-valued coverage is made.

Independent proof of the generalization to arbitrary convex L: for weights
a,b≥0, a+b=1, and positive m₁,m₂, set M=a m₁+b m₂>0. The combined velocity
is the convex combination of j₁/m₁ and j₂/m₂ with weights a m₁/M and b m₂/M.
Apply convexity of L and multiply by M. The half-plane itself is convex.
This covers also zero weights. It needs no Hamiltonian, smoothness, or spatial
regularity and is useful wherever a scalar convex cost occurs (plan.md section 14).

`lean/AnalysisBase/Convex/Perspective.lean:217` and
`Challenges/AnalysisBase/Convex/Perspective.lean:62` have the same statement.
`Set.univ ×ˢ Set.Ioi 0` means unrestricted flux and strictly positive mass,
in that coordinate order. No conclusion of strict convexity is smuggled in:
the perspective is affine along positive rays. L(v)=v² gives the nontrivial
example j²/m; the domain contains (0,1). No constants or existential witnesses
occur, and convex weights and points are universally quantified. Division is
honest everywhere convexity is asserted; no derivative or supremum is used.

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
