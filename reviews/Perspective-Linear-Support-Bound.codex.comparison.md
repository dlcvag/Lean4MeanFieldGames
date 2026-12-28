# Fidelity comparison — Perspective-Linear-Support-Bound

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

Lemma 2.2, lines 449–461, assumes Assumption 1 and quantifies over every x∈[0,1] and both (j,m),(j₀,m₀)∈ℝ×ℝ⁺. It concludes F_j(x,j,m)j₀+F_m(x,j,m)m₀≤F(x,j₀,m₀). Strict convexity in the uniqueness proof, lines 645–650, gives equality exactly at equal velocities; the equality characterization is an additional extracted consequence, not the displayed Lemma 2.2.


## Binder and hypothesis classification

Every listed theorem is universally quantified over its outer binders. Rows
shared by two theorems apply separately to each occurrence. Bound variables
inside hypotheses and conclusions are also identified below.

| Binder or hypothesis | Classification |
|---|---|
| L : ℝ → ℝ in each theorem | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| L' : ℝ → ℝ in each theorem, explicit derivative function | typing |
| hL : ConvexOn ℝ Set.univ L in tangent_le | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| hL : StrictConvexOn ℝ Set.univ L in tangent_eq_iff | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| j : ℝ in each theorem | source |
| m : ℝ in each theorem | source |
| j₀ : ℝ in each theorem (explicit in tangent_le) | source |
| m₀ : ℝ in each theorem | source |
| hm : 0 < m in each theorem | source |
| hm₀ : 0 < m₀ in each theorem | source |
| hL' : HasDerivAt L (L' (j/m)) (j/m) in each theorem | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |

## Comparison and independent proof

Verdict: PASS

Item 1 matches Lemma 2.2, using the derivative formulas already reconstructed
from the source. The note explicitly identifies item 2 as an additional
characterization extracted from the strict tangent inequality in the uniqueness
proof. Only convexity is needed for the non-strict bound; strict convexity is
needed for its equality case. These are stated separately, with no hidden
assumption of differentiability at the comparison velocity.

Independent proof of the generalization: set v=j/m, w=j₀/m₀, d=L'(v).
The left side equals m₀[L(v)+d(w-v)]. The supporting-line inequality for a
convex L differentiable at v bounds this by m₀L(w). If L is strictly convex,
equality at w≠v would force L to agree with its tangent throughout the segment
between v and w, contradicting strict convexity. If w=v equality follows by
substitution. Multiplication by m₀>0 preserves both inequality and equality.
This proves the general scalar statement under plan.md section 14 without
the source's additional Hamiltonian or spatial regularity assumptions.

The statements at `lean/AnalysisBase/Convex/Perspective.lean:163` and line 186
match the note and `Challenges/AnalysisBase/Convex/Perspective.lean:43` and
line 52. Equality is an iff and compares ratios, in the correct order; it does
not assert strict convexity of the perspective. For L(v)=v², L'(v)=2v,
j=0, m=m₀=1 and j₀=1 the inequality is 0<1. Equal-ratio states (1,1),(2,2)
produce equality despite distinct points. These verify satisfiability and
rule out an accidentally stronger equality condition. Positive masses prevent
both quotient fallbacks, and HasDerivAt prevents derivative fallback. There
are no integrals, suprema, unspecified constants, or existential witnesses.
The supporting coefficients depend only on L and its derivative at j/m;
the comparison state is arbitrary, exactly as in the source lemma.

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
