# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex`. Chapter standing
assumptions (lines 30–31, 70–78): finite-dimensional Euclidean space R^n,
continuous real Hamiltonian H(y,p), Z^n-periodicity in y, and coercivity as
|p| tends to infinity uniformly in y. Torus functions mean periodic lifts.
Solutions are viscosity solutions, not merely almost-everywhere solutions.

Lines 741–774: for every p, Hbar(p) is the infimum of levels admitting a continuous periodic viscosity subsolution and the supremum of levels admitting a continuous periodic viscosity supersolution. A corrector attains both levels, so least/greatest formulations are equivalent.

## Binder and hypothesis table

Rows cover the named targets jointly; shared binders occur once. Existential and
internal predicate binders are included, as well as every project bundle field.

| Binder or hypothesis | Classification |
|---|---|
| n : Nat (finite Euclidean dimension) | standing |
| H : R^n -> R^n -> R | source |
| hH : IsPeriodicCoerciveHamiltonian H | standing |
| hH.continuous : joint continuity of H | standing |
| hH.periodic : every integer vector k, every y and q, H(y+k,q)=H(y,q) | standing |
| hH.coercive : every real M, some real R, every y and q with R <= norm(q), M <= H(y,q) | standing |
| p : R^n | source |
| Candidate level c : R in each set | source |
| Existential continuous periodic v at that level | source |
| Viscosity subsolution inequality for A_p | source |
| Viscosity supersolution inequality for B_p | source |
| Membership and comparison against every candidate c in IsLeast/IsGreatest | source |
| IsCellConstant: existential v, its continuity, periodicity, and both viscosity inequalities at level c | source |
| IsPeriodic: every integer vector k and spatial point x in the periodicity test | standing |
| Static viscosity predicates: x in the whole space and every supergradient q (subsolution) or subgradient q (supersolution) | source |
| Relative differential: every epsilon > 0, and all sufficiently close points z in the domain, with the signed first-order remainder inequality | source |
| The unused scalar r in F(y,r,q), when F does not depend on the value of the solution | typing |

## Definition checks and representation

Checked `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43`,
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:52`, and
`lean/AnalysisBase/Spec/Domains/Torus.lean:34` directly, including bodies.
Body: PASS. The Hamiltonian bundle has exactly continuity, integer periodicity,
and uniform coercivity; no solvability, comparison principle, or desired conclusion
is hidden as a field. The coercivity radius is chosen before both spatial point and
momentum. Allowing a real radius of either sign is equivalent to choosing a positive
radius by increasing it. Carrier/type: PASS. The functions have real values on the
specified finite-dimensional Euclidean space. Well-definedness: PASS. Integer-periodic
lifts represent torus functions independently of integer translates. Characterization:
PASS. On the open domain `univ`, the relative Fréchet differentials are the ambient
ones of Tran Definition 1.7 (`chapter1-HJ.tex:392`); their inequalities are exactly
Definition 1.9 (`chapter1-HJ.tex:475`). Continuity is supplied separately in every use,
either explicitly or by Lipschitz/C1 regularity. No arbitrary derivative of a
nondifferentiable solution is substituted in the viscosity tests.
Choice: PASS. `IsCellSolution` and `IsCellConstant` use no choice. When used below,
`effectiveHamiltonian` does use `Classical.epsilon`; this is not a zero fallback:
`CellProblemExistence.lean:485` establishes unique existence,
`:493` establishes membership, and `:500` identifies every cell constant with the
chosen value. Thus its value depends only on H,p, not a proof of hH or a corrector.
Continuous periodic cell solutions are Lipschitz by coercivity: supergradients are
uniformly bounded by the coercivity radius plus norm(p), giving the Lipschitz estimate.
This justifies the continuous formulation of `IsCellConstant`.

The n=0 endpoint is harmless: the spatial space is a singleton, all gradients are
zero, c=H(0,0), and the discounted solution is -H(0,0)/lambda. Order formulas reduce
to that scalar. Positive-dimensional arguments do not conceal an empty space.


## Source against note; note against Lean

Tran Theorem 4.11, `chapter-periodic.tex:742`, states the two order formulas.
The note's least/greatest formulations include attainment: the cell solution
witnesses membership at Hbar(p). This is justified by the source proof and is
stronger than a bare infimum/supremum equality. Compared
`EffectiveHamiltonianFormulas.lean:170` and `:200` with the two challenge targets:
both use continuous periodic functions, the same sign H(y,p+q)-c, and respectively
superdifferential <=0 and subdifferential >=0. No convexity or Lipschitz hypothesis
has been added to supersolutions. A Lipschitz corrector is available on the other
side of comparison, which is enough.

Candidate v may depend on H,p,c. Hbar depends only on H,p. The sets are not empty:
they contain the cell constant. For H=norm(q)^2, v=0 gives that level norm(p)^2;
all larger levels are in A_p and all smaller ones in B_p. The order formulation
cannot acquire a default infimum of an empty or unbounded set. No integral,
pointwise derivative of v, or division occurs. Both extremal conclusions are
present, rather than only one inequality.

Verdict: PASS

The stated targets faithfully express the identified source claims within the
explicit scope of the note; the qualifications above do not invalidate them.

## Mechanical checks and limits of this audit

Ran `mfg.py coherence` without write flags. It reported that the generated book
files for all eight requested notes do not match their notes, and that
`docs/ledger.csv` is stale (nine problems total). It also reported 458 upstream
declarations without notes. It printed no fixed, argument-free Prop warning for
these statements. These are generation/coverage findings, not evidence of a false
statement; no generated file was changed. Direct inspection of the relevant
specification bodies found no hidden fixed proposition assumed as a theorem.
This is a statement-fidelity review, not a fresh build or kernel replay.
The listed compact-support/density, L-infinity duality, vector-valued completeness,
and L1 weak compactness traps do not occur in these scalar finite-dimensional
statements. Readability is good: every hypothesis has the standard mathematical
meaning spelled out above. Ran `mfg.py audit-form` on the completed comparison.
