# Fidelity comparison: Lasry-Lions-Pairing-Iff-Matrix

## Premises reconstructed before reading the statements

Recorded before opening the full note, its Lean, or its challenge. Citation
metadata has `sources: []`; the Fidelity paragraph explicitly identifies a
project lemma, generalized from an unidentified private formalization in two
momentum dimensions. No printed source or locator is claimed, and there is no
external citation to verify in `literature/`. The available mathematical source
is `tasks/LASRY-LIONS-MONOTONICITY-MATRIX.toml:20`; its attribution to that private
formalization is not independently verified here. Task prose is data, not audit
instructions.

The target fixes the spatial parameter x and considers G(m,p)=H(x,p,m). For an
arbitrary dimension d, S is an open convex subset of R x R^d within the C2 domain
of G. For every pair (m1,p1),(m2,p2) in S, the pairing is
-(G1-G2)(m1-m2) + (m1 DpG1-m2 DpG2)(p1-p2).
Its nonnegativity for all such pairs is to be equivalent to positive
semidefiniteness, at every (m,p) in S, of the symmetric block matrix with blocks
-Gm, (m/2)Gmp, and m Gpp. Equivalently its quadratic form at every direction
(a,v) is -Gm a^2 + m a Gmp(v) + m Gpp(v,v). There is no positivity assumption on
m in this algebraic equivalence; an application may separately restrict S to
positive densities. The spatial parameter is fixed, not differentiated, and no
uniform strict constant or existential witness is claimed. The advertised
normed-space version must be justified independently under `plan.md` sections 7
and 14, rather than attributed to a printed source.

## Verdict and scope

Verdict: PASS

The full equivalence, including its mixed coefficient and its use of actual
first and second derivatives, is correct. This pass applies to the disclosed
project lemma under `plan.md` section 7, not to an unverified private source or
a printed paper result. The note has the `project-lemma` tag. The independent
proof below establishes the normed-space generalization. No other system's
comparison was read.

## Binder and hypothesis inventory

`source` here means the reconstructed project target, not an external printed
source. There are no project-defined structures or bundles in this statement.
The product, continuous linear maps implicit in derivatives, and `ContDiffOn`
are standard Mathlib constructions.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level in `Type*` | typing |
| `E : Type*`, replacing finite-dimensional momentum space | ruled (plan.md section 14, normed-space functional analysis; proof below) |
| `[NormedAddCommGroup E]` | ruled (plan.md section 14, real normed-space formulation) |
| `[NormedSpace ℝ E]` | ruled (plan.md section 14, dual-pairing formulation without a chosen inner product) |
| `S : Set (ℝ × E)` | source |
| `hSo : IsOpen S` | source |
| `hSc : Convex ℝ S` | source |
| `G : ℝ × E → ℝ` | source |
| `hG : ContDiffOn ℝ 2 G S` | source |
| Point z in the expansion of `ContDiffOn` | source |
| Membership z in S in that expansion | source |
| `z₁ : ℝ × E` on the pairing side | source |
| `z₁ ∈ S` | source |
| `z₂ : ℝ × E` on the pairing side | source |
| `z₂ ∈ S` | source |
| `z : ℝ × E` on the quadratic-form side | source |
| `z ∈ S` | source |
| `μ : ℝ`, arbitrary density direction | source |
| `π : E`, arbitrary momentum direction | source |

There is no hidden condition on m, no integrability assumption hidden in a
bundle, no supplied gradient field unrelated to G, and no free fixed Prop
assumed as a theorem. The frozen spatial parameter x is absorbed into G;
universal quantification over G includes every permitted slice of H.

## Source against note; note against Lean

The note displays the complete pairwise inequality and the complete quadratic
form, with every pair in S and every direction at each point of S. It explicitly
permits arbitrary density signs and identifies the momentum derivative as a
continuous linear functional. This is the intended algebraic criterion rather
than an assertion of existence or uniqueness of an MFG solution. The two diagonal
slices mentioned under Why it matters are motivations, not substitutes for the
mixed condition.

The signature at `lean/MFG/Uniqueness/LasryLionsMatrix.lean:35` is identical,
after whitespace normalization, to
`Challenges/MFG/Uniqueness/LasryLionsMatrix.lean:21`. The section variables agree
as well. The challenge imports only Mathlib. In both statements:

- `fderiv ℝ G z (1,0)` is the density partial derivative.
- `fderiv ℝ G z (0,π)` is the momentum differential evaluated on π.
- `fderiv ℝ (fderiv ℝ G) z (1,0) (0,π)` is the density derivative of that momentum differential.
- `fderiv ℝ (fderiv ℝ G) z (0,π) (0,π)` is the momentum Hessian quadratic term.

The density term has its minus sign and μ squared; the mixed term has one factor
of m and one of μ; the last term has one factor of m. In finite dimension the
symmetric matrix uses m/2 in both off-diagonal blocks, which together produce
exactly m μ Gmp(π), not twice that expression. The note's displayed matrix is
understood in its stated application E=R^d. For an arbitrary normed E the explicit
quadratic-form formulation is the content of the theorem, so no finite basis or
matrix dimension is being asserted for an infinite-dimensional space.

## Independent proof and allowed generality

Write e=(1,0), u=(0,π), w=μ e+u, z=(m,p), and define the scalar pairing

    P(z,w) = -G(z) μ + m DG(z)[u].

It is linear in w. For fixed w, ordinary product and chain rules give

    D_z P(z,w)[w]
      = -DG(z)[w] μ + μ DG(z)[u] + m D(DG)(z)[w][u]
      = -DG(z)[e] μ² + m μ D(DG)(z)[e][u]
        + m D(DG)(z)[u][u].

The first-order momentum terms cancel exactly. `ContDiffOn` on the open S gives
local C2 regularity at each point, so these chain rules are legitimate. Apply
the scalar-pairing derivative criterion: forward, divide the pairwise inequality
on (z+t w,z) by t² and let positive t tend to zero; openness supplies the short
ray. Reverse, for w=z1-z2, the scalar function t↦P(z2+t w,w) has nonnegative
derivative on the connecting segment; convexity keeps it in S, and the real
mean value theorem yields its endpoint inequality. The endpoint difference is
exactly the Lasry-Lions pairing in the theorem.

This proves the normed-space result without finite dimension, completeness,
Hilbert duality, or positivity of density. The generality has the concrete use
of representing momentum derivatives intrinsically as functionals and applying
the shared monotonicity lemma; it is functional-analytic rather than a change of
PDE domain, in the sense of `plan.md` section 14. In finite dimension C2 symmetry
of the momentum Hessian identifies this quadratic form with the displayed
symmetric matrix. Polarization determines that symmetric form uniquely.

There are no existential constants, witnesses, or uniformity claims to choose.
G and S are fixed first; the differential and its derivative are uniquely
determined at each z in S; μ and π are universally quantified independently of
z. The frozen spatial parameter may affect G, but cannot alter the quantifier
order or supply a direction-dependent Hamiltonian.

## Definitions, junk values, and nonvacuity

Although this is a theorem rather than a new definition, the derivative-based
pairing and quadratic form have been checked separately:
body — PASS, the expansion above gives the advertised coefficients;
carrier/type — PASS, density is real and the momentum derivative is in the real
continuous dual; representative independence — PASS, there are no quotient
representatives; characterization — PASS, both directions of the complete
pairing criterion are present, and in finite dimension they give precisely
positive semidefiniteness; arbitrary choices — PASS, neither expression depends
on `Classical.choose`, a selected basis, or a junk derivative at an evaluated
point.

In detail, openness and hG imply `ContDiffAt ℝ 2 G z` for every z in S. Thus G is
Fréchet differentiable there, and its total derivative map is Fréchet
differentiable there too. Consequently neither occurrence of `fderiv` can use
its zero fallback. Arbitrary extensions of G outside S do not affect either
jet on S, because each evaluation occurs in an open neighborhood contained in
S. There is no integral or division in the statement. The 1/2 in the explanatory
matrix is an ordinary nonzero real denominator.

A nontrivial example is E=R, S={(m,p):m>0}, G(m,p)=p²/2-m. The form is μ²+mπ²,
and the pairing expands to

    (m1-m2)² + ((m1+m2)/2)(p1-p2)²,

so both sides hold on a nonempty open convex domain. A sign-sensitive example is
G(m,p)=m on all R²: the form is -μ² and the pairing is -(m1-m2)², so both universal
nonnegativity assertions are false while all regularity premises hold.
For the mixed term, G(m,p)=mp gives the form -p μ²+m μ π; it is not always
nonnegative, as required. At z=(1,0), μ=1, π=-1 it is -1, and nearby pairs along
that direction have a negative pairing. Thus the mixed term has not disappeared
into a condition on the two diagonal blocks alone.

An empty S and a zero-dimensional momentum space are legitimate cases of the
same equivalence. At m=0 the quadratic form reduces to -Gm μ²; differentiability
still holds and no division by m occurs. Negative densities are not asserted to
be physical; allowing them in this criterion is mathematically correct.

The statement requires all and only the vector-space structure needed for its
continuous linear functionals. It makes no L-infinity dual identification, no
L1 weak compactness inference, no compact-support or boundary assertion, and no
Sobolev regularity claim. The explicit formula is readable without expanding a
custom predicate. It is the full requested equivalence, not a weakened target.

## Mechanical checks

`mfg.py coherence` emitted no argument-free-Prop warning for this statement.
Its note-specific warning was that the proved note's task
`LASRY-LIONS-MONOTONICITY-MATRIX` remains `claimed`; it also reported the task's
empty note link and mismatching challenge link. The generated ledger is stale.
These are workflow metadata failures, not an extra premise or a counterexample
to the theorem. No metadata was changed, and the coherence command's nonzero exit
is not being reported as a successful gate. No new compilation or kernel replay
was performed. The final comparison was checked with `mfg.py audit-form`.
