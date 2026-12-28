# Fidelity comparison — Hamiltonian-Momentum-Derivative-Bijective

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

At each fixed x, the standard convex analysis behind Remark 2.1 requires the map p ↦ H_p(x,p) to be continuous, strictly increasing and onto ℝ: for every real velocity v there is exactly one real p with H_p(x,p)=-v. The premises are global in p; no uniform lower bound on H_pp is stated.


## Binder and hypothesis classification

Every listed theorem is universally quantified over its outer binders. Rows
shared by two theorems apply separately to each occurrence. Bound variables
inside hypotheses and conclusions are also identified below.

| Binder or hypothesis | Classification |
|---|---|
| H : ℝ → ℝ → ℝ, Hamiltonian with unused parameter values unrestricted | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| DpH : ℝ → ℝ → ℝ, explicit momentum derivative function | typing |
| x : ℝ, fixed parameter, with no interval restriction | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| hDpH : ∀ p, HasDerivAt (H x) (DpH x p) p | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| p : ℝ in hDpH | source |
| hsuper : H(x,p)/abs(p) → +∞ along cocompact ℝ | source |
| p : ℝ in the superlinearity function | source |
| hDppH : ∀ p, 0 < deriv (DpH x) p | source |
| p : ℝ in hDppH | source |
| ordered real momenta in StrictMono; real points in Continuous and both Tendsto conclusions | standing |
| real momenta in Injective and every real target y with an existential preimage in Surjective | standing |

## Comparison and independent proof

Verdict: PASS

The note accurately extracts the pointwise inverse property used by Remark 2.1.
It explicitly says this is implicit convex analysis, not a separately numbered
paper theorem, and does not claim the other Legendre regularity results.
The fixed parameter can be any real label: neither the hypotheses nor proof
use a neighborhood of x. This is a useful scalar generalization under plan.md
section 14, and does not extend a PDE domain by fiat. Full C¹ regularity is
weakened to the actual pointwise derivative hypotheses, as the note discloses.

Independent proof: positivity of the derivative of DpH forces differentiability
and continuity, and the mean value theorem gives strict increase. For p>0 the
secant slope (H(x,p)-H(x,0))/p tends to +∞, and lies below DpH(x,p).
For p<0 the secant slope (H(x,0)-H(x,p))/(-p) tends to -∞, and lies above
DpH(x,p). The two asserted endpoint limits follow. Continuity and these limits
give a preimage of every real number by the intermediate value theorem;
strict increase gives uniqueness. This also proves the generalized statement.

The complete five-part conclusion in `lean/AnalysisBase/Convex/LegendreParameter.lean:74`
matches the note and `Challenges/AnalysisBase/Convex/LegendreParameter.lean:24`.
`cocompact ℝ` represents escape in both directions, not merely p→+∞.
The function quotient at p=0 is irrelevant to that filter. The strict inequality
`0 < deriv ...` excludes the nondifferentiability fallback 0; it does not
silently permit a nonexistent second derivative. H(x,p)=p² and DpH(x,p)=2p
provide a concrete nonvacuity witness for every x. No uniform positive lower
bound on H_pp is assumed. The preimage of a value y may depend on H,DpH,x,y;
no uniform-in-x choice or quantitative constant is claimed, matching the source.
The target is readable and establishes the full stated scalar bijection.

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
