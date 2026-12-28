# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex`. Chapter standing
assumptions (lines 30–31, 70–78): finite-dimensional Euclidean space R^n,
continuous real Hamiltonian H(y,p), Z^n-periodicity in y, and coercivity as
|p| tends to infinity uniformly in y. Torus functions mean periodic lifts.
Solutions are viscosity solutions, not merely almost-everywhere solutions.

Lines 902–968: add convexity of H(y,.) at every y. For every p, Hbar(p)=inf over all periodic C1 phi of max_y H(y,p+Dphi(y)). No minimizing C1 phi is asserted. Spatial maxima exist by compactness.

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
| hconv: every spatial y, ConvexOn R univ (H y) | source |
| p : R^n | source |
| Candidate upper level c : R | source |
| Existential phi : R^n -> R | source |
| ContDiff R 1 phi | source |
| IsPeriodic phi | source |
| Every y, H(y,p+gradient phi(y)) <= c | source |
| Subtype value phi in indexed infimum | source |
| Subtype property: C1 and periodic | source |
| Spatial y in indexed supremum | source |
| All lower-bound competitors in IsGLB | source |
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

Compared `EffectiveHamiltonianConvex.lean:261` and the following
`effectiveHamiltonian_eq_iInf_iSup` with challenge lines 31 and 43.
The subtype really requires C1 and periodicity; there is no unconstrained-function
branch in the infimum. The GLB set consists of upper levels, rather than just
maxima, but has the same infimum: every such function has an attained spatial
maximum, and its permitted c are exactly the reals above that maximum.
The note explains this equivalence correctly. Convexity is used for mollification,
not inserted as a hypothesis that an optimal corrector is smooth.

The zero function belongs to the subtype. Continuity and periodicity of its
gradient, and of every admissible gradient, make each H(y,p+Dphi) bounded and
attain its maximum on a compact cell. Hence the spatial real supremum is genuine.
All these maxima are bounded below by the cell constant, so the outer real
infimum is also genuine. A Lipschitz corrector mollified at a sufficiently small
scale gives a value within epsilon of Hbar(p); phi can depend on H,p,epsilon.
No minimizing C1 function is claimed. Gradients are genuine C1 derivatives.
For H=norm(q)^2, phi=0 attains norm(p)^2, confirming nonvacuity. This covers the
full Theorem 4.13 formula and both directions.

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
