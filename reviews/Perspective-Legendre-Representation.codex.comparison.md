# Fidelity comparison — Perspective-Legendre-Representation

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

Equations at lines 323–330 assert, for every j∈ℝ and m>0, sup_p(-jp-mH(x,p))=m sup_p(-(j/m)p-H(x,p)). The supremum is over all real p, and under Assumption 1 it is finite and attained. No choice of p is fixed uniformly in j,m.


## Binder and hypothesis classification

Every listed theorem is universally quantified over its outer binders. Rows
shared by two theorems apply separately to each occurrence. Bound variables
inside hypotheses and conclusions are also identified below.

| Binder or hypothesis | Classification |
|---|---|
| L : ℝ → ℝ | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| h : ℝ → ℝ, the fixed spatial Hamiltonian slice | ruled (plan.md section 14, fixed-parameter scalar generalization; proof below) |
| j : ℝ | source |
| m : ℝ | source |
| hm : 0 < m | source |
| hL : L(j/m) equals the real supremum of -(j/m)p-h(p) | source |
| p : ℝ under hL supremum | source |
| hatt : existence of a global maximizer of the inner objective | ruled (plan.md section 14, replacement by sufficient attainment; proof below) |
| p₀ : ℝ existentially bound in hatt | standing |
| p : ℝ universally bound in hatt | standing |
| p₀ : ℝ existentially bound in the conclusion | standing |
| p : ℝ universally bound in the conclusion upper bound | standing |
| p : ℝ under the conclusion supremum | source |

## Comparison and independent proof

Verdict: PASS

The note explicitly assumes a genuine global maximizer, not merely a point
whose value equals Lean's conditional supremum. It replaces the source's
structural Hamiltonian assumptions with attainment, and does not claim to
prove attainment from superlinearity here. This is sufficient for the exact
positive-density scaling identity. Under the source assumptions the inner
objective is continuous and tends to -∞ at both ends, so it attains a maximum
on a sufficiently large compact interval. Thus the replacement excludes no
Hamiltonian allowed by the source. The theorem additionally applies to other
attained objectives; this scalar algebra generalization serves the identified
Legendre application and is justified by the following proof (plan.md section 14).

Let f(p)=-(j/m)p-h(p) and choose the global maximizer p₀ supplied by hatt.
Its value is an upper bound and belongs to the range, so sup f=f(p₀)=L(j/m).
Since m>0, -jp-mh(p)=m f(p) for every p. Hence the same p₀ attains the scaled
maximum with value m L(j/m); all scaled values are bounded above by it.
This proves both conjuncts and finiteness of both suprema, independently of
any convention for a real supremum of an unbounded set.

`lean/AnalysisBase/Convex/Perspective.lean:320` and
`Challenges/AnalysisBase/Convex/Perspective.lean:93` match the note, including
the universally quantified bound inside hatt and the bound in the conclusion.
There is no project bundle hiding an extra premise. For h(p)=p²/2,
L(v)=v²/2, the optimizer is p₀=-j/m for every real j and m>0; its scaled
value is j²/(2m). This supplies a nonzero-flux nonvacuity example as well.
For h(p)=-p³, j=0, m=1 the objective is unbounded above; hatt is false,
so the junk supremum 0 cannot pass the premises. Division by zero is excluded.
The witness p₀ may depend on h and j/m, hence on j,m (and the suppressed x).
It need not be unique for arbitrary h, and no uniqueness or uniform choice
is claimed. L away from j/m is unused. The m=0 extended-valued formula is
explicitly excluded and would require a different carrier and definition.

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
