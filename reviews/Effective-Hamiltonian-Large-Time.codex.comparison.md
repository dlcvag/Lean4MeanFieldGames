# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex`. Chapter standing
assumptions (lines 30–31, 70–78): finite-dimensional Euclidean space R^n,
continuous real Hamiltonian H(y,p), Z^n-periodicity in y, and coercivity as
|p| tends to infinity uniformly in y. Torus functions mean periodic lifts.
Solutions are viscosity solutions, not merely almost-everywhere solutions.

Lines 804–844: for each fixed p, the unique periodic viscosity solution w of w_t+H(y,p+Dw)=0, w(y,0)=0 satisfies w(y,t)/t -> -Hbar(p) uniformly in y as t tends to positive infinity. The proof gives a uniform bound on |w+Hbar(p)t| from a corrector. Its constant may depend on H,p and the chosen corrector, never on y,t.

## Binder and hypothesis table

Shared binders across the named targets occur once; internal predicate binders
and project bundle fields are included.

| Binder or hypothesis | Classification |
|---|---|
| n : Nat | standing |
| H : R^n -> R^n -> R | source |
| hH : IsPeriodicCoerciveHamiltonian H | standing |
| hH.continuous | standing |
| hH.periodic: every k,y,q and integer translation equality | standing |
| hH.coercive: every level M, some R, every y,q with norm(q)>=R | standing |
| p : R^n | source |
| w : R x R^n -> R, allowing nonperiodic solutions; proof below | ruled (plan.md section 14, concrete Euclidean and cylinder settings) |
| hw : viscosity solution on positive times of w_t+H(y,p+Dw)=0 | source |
| hw_cont : every T, continuity on [0,T] x R^n | standing |
| hw_bdd : every T, bounded image on [0,T] x R^n | standing |
| hw0 : every y, w(0,y)=0 | source |
| v : R^n -> R (bound target) | source |
| hv_cont : Continuous v | source |
| hv_per : IsPeriodic v | source |
| hv : cell solution at Hbar(p) | source |
| M : R | source |
| hM : every y, abs(v(y))<=M | source |
| t : R | source |
| 0<=t (bound target) | source |
| y : R^n (bound and uniform limit) | source |
| ViscositySolution conjunct: subsolution tests at local maxima | source |
| ViscositySolution conjunct: supersolution tests at local minima | source |
| Test phi : R x R^n -> R, globally C1 | standing |
| Test time t0>0 and spatial point x0 | source |
| Local extremum of w-phi relative to the open domain | source |
| Time derivative plus Hamiltonian of the spatial derivative, with <=0 or >=0 | source |
| Riesz identification of spatial continuous linear functional with its vector | typing |
| Uniform convergence: every epsilon>0, some eventual time threshold, all spatial y | source |
| Cell predicate: every spatial point and every supergradient/subgradient with respective inequality | source |
| Differential: every epsilon>0 and all sufficiently close spatial z | source |
| Periodicity predicate: every integer k and point y | standing |
| IsCellConstant inside Hbar: existential continuous periodic viscosity corrector | source |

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



Evolution predicate body: PASS. In
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean` the subsolution tests maxima of
w-phi and uses <=0, and the supersolution tests minima and uses >=0. Carrier/type:
PASS, with time first and spatial dual correctly converted by inverse Riesz.
Well-definedness: PASS; the time domain is open, so relative local tests coincide
with ambient tests. Global C1 tests give all local first-order tests by cutoff.
Characterization: PASS for continuous w, with initial data separately imposed.
Choice: PASS; no arbitrary choice enters these predicates. The tested fderiv is
of a C1 test function, not of w. The convention agrees with Tran's viscosity
definition and its differential/test equivalence in `chapter1-HJ.tex:403`.

## Source against note; note against Lean

Compared `EffectiveHamiltonianLargeTime.lean:615` and `:651` with challenge
lines 91 and 108. All signs, time order, initial data, strip regularity and the
uniform-in-space limit agree. The bound is 2M for every t>=0. The time-zero case
follows directly from hw0, since hM forces M>=0. There is no time-periodicity
assumption and no reversal of time in `atTop`.

The source takes the unique solution on the torus. The note explicitly states a
result for a given solution, with existence deferred; it does not misrepresent
this as a Cauchy existence/uniqueness theorem. Allowing bounded continuous strip
solutions on the whole space is a useful concrete extension for comparison.
The source solution satisfies strip boundedness and continuity by compactness
and periodicity. The extra allowed nonperiodic solutions do not create excess
hypotheses or weaken the convergence conclusion.

Independent proof sketch for this extension (plan.md section 14): a continuous
periodic cell corrector is bounded and Lipschitz by coercivity. Compare w to
v(y)-Hbar(p)t+M and v(y)-Hbar(p)t-M on each finite time interval. Doubling the
spatial variables and penalizing their separation gives bounded test momenta
because v is Lipschitz; a small coercive spatial localization controls infinity
because w is bounded on the strip. Joint continuity and periodicity of H give
uniform continuity on bounded momentum sets. A positive time penalty rules out
a positive interior maximum, and continuity with the initial ordering excludes
time zero. Sending localization and doubling parameters to zero gives both
comparisons without uniform continuity or periodicity of w. Hence
abs(w+Hbar(p)t)<=2M. For every epsilon>0 choose t>max(1,2M/epsilon); dividing by
this strictly positive t gives uniform convergence. This also explains why
boundedness is on finite strips, not on the entire positive time axis.

M may depend on H,p and the chosen v, but never on y,t. The limit chooses a cell
corrector independently of time; the threshold can depend on epsilon,H,p,v.
Division at t=0 is irrelevant to the limit filter, which eventually has t>1.
For H(y,q)=norm(q)^2, w(t,y)=-norm(p)^2*t, v=0 and M=0 satisfy the hypotheses
for every p and show that the sign of the limit is correct. Neither integrals
nor uncontrolled extrema occur. The large-time claim itself is fully present.

Verdict: PASS

The bound and uniform limit match the source, with the disclosed and justified
extension to bounded continuous strip solutions on Euclidean space.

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
