# Fidelity comparison — Perspective-Function-Derivatives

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

Remark 2.1, lines 438–444, gives F_j=L_v(x,j/m) and F_m=L(x,j/m)-(j/m)L_v(x,j/m), for every j∈ℝ and m>0. Multiplying these by j and m gives jF_j+mF_m=F. This latter algebraic identity is used in the uniqueness proof (lines 641–643) and the estimate at lines 1270–1274; it is not a separately printed theorem.


## Binder and hypothesis classification

Every listed theorem is universally quantified over its outer binders. Rows
shared by two theorems apply separately to each occurrence. Bound variables
inside hypotheses and conclusions are also identified below.

| Binder or hypothesis | Classification |
|---|---|
| L : ℝ → ℝ in each theorem | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| L' : ℝ → ℝ in each theorem, explicit coefficient function | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| j : ℝ in each theorem | source |
| m : ℝ in each theorem | source |
| hm : 0 < m in each theorem | source |
| hL' : HasDerivAt L (L' (j/m)) (j/m), derivative theorem only | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| p : ℝ × ℝ in joint function | typing |
| j' : ℝ in first coordinate restriction | typing |
| m' : ℝ in second coordinate restriction | typing |
| arbitrary real increments represented by fst and snd in the derivative map | typing |

## Comparison and independent proof

Verdict: PASS

The note distinguishes its derivative theorem from the algebraic Euler
identity for arbitrary coefficient function L'. In particular it does not
identify an arbitrary L' with an actual derivative without the HasDerivAt
premise. The paper's C¹ assertions for F and its derivatives are expressly
outside this note, so the local derivative conclusion is not presented as
that stronger regularity theorem. Suppressing a fixed x is harmless.

Independent proof: at m>0 the quotient has differential δj/m-j δm/m².
The chain rule followed by the product rule gives
L'(j/m)δj + (L(j/m)-L'(j/m)j/m)δm. Restricting to the two coordinate lines
gives exactly the two one-variable HasDerivAt conclusions. The positivity
provides a neighborhood with nonzero denominator. Multiplying the displayed
coefficients by j,m and canceling proves Euler's identity for arbitrary L,L'.
This verifies the pointwise, scalar generalization allowed by plan.md section 14.

All three derivative conclusions at `lean/AnalysisBase/Convex/Perspective.lean:82`
and the Euler identity at line 148 match the Statement and the two challenge
targets at `Challenges/AnalysisBase/Convex/Perspective.lean:23` and line 36.
The coefficient of snd has the correct minus sign, and the coordinate order
is (j,m). L(v)=v², L'(v)=2v gives derivative (2j/m,-j²/m²), so the hypotheses
are consistent. With m=0, L'=1, L=0 and j=1 the purported Euler equality
would be 1=0; positivity is substantive, not a removable junk-value guard.
HasDerivAt/HasFDerivAt assert actual differentiability, not totalized derivative
values. No constants or witnesses are asserted. All derivative coefficients
depend only on L and its derivative at j/m and on the state, as in the source.
The algebraic target is meaningful together with the separately checked
calculus target, rather than a replacement for differentiation.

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
