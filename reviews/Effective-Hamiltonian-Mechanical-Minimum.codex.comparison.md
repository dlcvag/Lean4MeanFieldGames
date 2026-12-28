# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex`. Chapter standing
assumptions (lines 30–31, 70–78): finite-dimensional Euclidean space R^n,
continuous real Hamiltonian H(y,p), Z^n-periodicity in y, and coercivity as
|p| tends to infinity uniformly in y. Torus functions mean periodic lifts.
Solutions are viscosity solutions, not merely almost-everywhere solutions.

Lines 1200–1233: H(y,p)=|p|^2/2-V(y), V continuous periodic with minimum zero. Then Hbar(0)=0 and Hbar(p)>=0 for every p. Nonnegativity plus an attained zero expresses the normalization. No smoothness of V is assumed.

## Binder and hypothesis table

Rows cover the named targets jointly; shared binders occur once. Existential and
internal predicate binders are included, as well as every project bundle field.

| Binder or hypothesis | Classification |
|---|---|
| n : Nat | standing |
| V : R^n -> R | source |
| hV : Continuous V | source |
| hVp : IsPeriodic V (first target) | source |
| hH for H(y,q)=norm(q)^2/2-V(y) (second target) | standing |
| hH.continuous : joint continuity | standing |
| hH.periodic : every k,y,q, invariance under y+k | standing |
| hH.coercive : every M, some R, all y,q with norm(q)>=R | standing |
| hVnn : every y, 0 <= V(y) | source |
| y0 : R^n | source |
| hy0 : V(y0)=0 | source |
| Every p in the nonnegativity conclusion | source |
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

Compared the two declarations at the end of `EffectiveHamiltonianConvex.lean`
with challenge lines 88 and 101. Their normalizations and signs are correct:
H=norm(p)^2/2-V, not plus V. The first target makes the implicit standing
assumptions explicit. In the second, hH does not add an independent restriction:
hV plus periodic V implies hH by the first target, and hH.periodic at momentum
zero implies periodic V. The source minimum-zero condition is exactly
nonnegativity plus an attained zero. The conclusion includes attainment at p=0
and a lower bound for every p, so it really states the global minimum.

Independent check: phi=0 gives Hbar(0)<=0 in the inf-max formula. A cell corrector
satisfies norm(p+Dv)^2/2-V=Hbar(p) almost everywhere. Thus Hbar(p)>=-V almost
everywhere. Continuity of V and positive Lebesgue measure of each ball at y0 give
Hbar(p)>=0. In dimension zero the same conclusion follows directly from V(y0)=0.
There is no requirement that the corrector be differentiable at y0, a potential
pitfall correctly avoided. V=0 is a witness in every dimension. Hbar depends only
on V,p; no minimizer depends on p since the asserted minimizer is exactly zero.
The denominator 2 is nonzero; no integral or default extremum is used.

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
