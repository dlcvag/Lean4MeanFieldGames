# Fidelity comparison — Time-Dependent-First-Order-Energy-Bound

Auditor: codex (OpenAI). Date: 2026-12-02.

## Source reconstruction (written before reading the note body or Lean)

Source: GPV, *Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf` in the main checkout
(`.`). Bibliography key
`GPV` matches authors, title, year and DOI 10.1007/978-3-319-38934-9.
The local PDF's numbered pages 61–68 contain the cited results.

Standing conventions, pp. 9 and 61: the unit torus is R^d/Z^d with unit-volume
Lebesgue measure; T>0 and epsilon>=0 are fixed. Data V, uT, m0 and classical
solutions u,m are smooth; m0 and m are strictly positive, integral m0=1.
The density retains mass one. Classical solutions satisfy the equations on
the time cylinder and the initial/terminal conditions. The quadratic system
(6.2) is -u_t-epsilon Delta u+|Du|^2/2+V=F(m),
m_t-epsilon Delta m-div(m Du)=0, with u(T)=uT and m(0)=m0.
The chapter permits local F smooth on (0,infinity), and nonlocal couplings;
individual propositions may restrict these. Constants in estimates are
uniform over solutions for fixed data, not universal over data.

Proposition 6.6 is in section 6.2 (not 6.1), p. 63, with its proof on p. 64.
For fixed data there exists C>0 such that every classical solution of (6.2)
satisfies integral_0^T integral [(m+m0)|Du|^2/2+m F(m)] <= C.
The proof uses the interaction absorption condition (6.4), p. 61:
integral F(rho) <= C + (1/2) integral rho F(rho).
It also needs absorption of integral m0 F(m), rather than merely the
unweighted integral; this point must be checked against the precise formal
hypothesis. Smooth positivity of m0 on the compact torus supplies a positive
minimum. No restriction to epsilon=0 is made; 'first-order' describes the
estimate. The displayed proposition does not explicitly require F>=0.
C may depend on T, epsilon, V, m0, uT and the coupling/absorption data, but
must be selected before the solution.


## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : Nat | ruled | plan.md section 14: periodic Euclidean setting; d=0 checked below. |
| V | standing | Smooth periodic datum in GPV p. 61. |
| V.toFun | source | The corresponding real-valued function on the torus, represented by its lift. |
| V.smooth | standing | Chapter 6 assumes all data smooth; this is not a hidden estimate. |
| V.periodic | standing | Unit-torus setting; integer translation invariance. |
| uT | standing | Smooth periodic datum in GPV p. 61. |
| uT.toFun | source | The corresponding real-valued function on the torus, represented by its lift. |
| uT.smooth | standing | Chapter 6 assumes all data smooth; this is not a hidden estimate. |
| uT.periodic | standing | Unit-torus setting; integer translation invariance. |
| m0 | standing | Smooth periodic datum in GPV p. 61. |
| m0.toFun | source | The corresponding real-valued function on the torus, represented by its lift. |
| m0.smooth | standing | Chapter 6 assumes all data smooth; this is not a hidden estimate. |
| m0.periodic | standing | Unit-torus setting; integer translation invariance. |
| F : Real -> Real | source | Local coupling option explicitly allowed on p. 61; values at nonpositive arguments are unused. |
| CF : Real | source | Uniform constant in (6.4); no unnecessary positivity assumption. |
| epsilon : Real | source | Viscosity in (6.2). |
| T : Real | source | Time horizon. |
| h_epsilon : 0 <= epsilon | standing | Chapter 6 includes all nonnegative viscosities. |
| hT : 0 < T | standing | p. 61. |
| hm0_pos | standing | Strict positivity of the initial density, p. 61. |
| hm0_mass | standing | Initial density has mass one. |
| hF_cont | ruled | plan.md section 14: relax smooth local coupling to continuous on positive arguments; independent proof below. |
| hF_cond | source | Property (6.4) imposed on the coupling uniformly over positive probability densities. |
| hF_cond: rho | source | Every smooth positive probability density, not just the chosen solution. |
| rho.toFun | source | Density function tested in (6.4). |
| rho.smooth | standing | Chapter smooth convention. |
| rho.periodic | standing | Torus convention. |
| hF_cond: positivity of rho | standing | Positive densities in the chapter. |
| hF_cond: integral rho = 1 | standing | Probability normalization. |
| Existential C | source | Uniform positive bound in Proposition 6.6. |
| C > 0 | source | Positive constant explicitly stated in Proposition 6.6. |
| Universal u after C | source | Every classical solution value function. |
| Universal m after C | source | Every classical solution density. |
| ContDiff uncurry u | standing | Smooth classical solution. |
| ContDiff uncurry m | standing | Smooth classical solution. |
| Periodicity of u slices | standing | Torus convention. |
| Periodicity of m slices | standing | Torus convention. |
| Positivity of m | standing | Classical solution convention p. 61. |
| Terminal condition u(T)=uT | source | (6.3). |
| Initial condition m(0)=m0 | source | (6.3). |
| Hamilton–Jacobi equation | source | (6.2). |
| Fokker–Planck equation | source | (6.2). |
| Spatial variables x,y and lattice k in periodicity | standing | All points and all integer translations, as in the torus convention. |
| Coordinate indices i,j in derivatives and sums | typing | Fin d indexes the standard orthonormal basis; no extra analytic hypothesis. |
| Time variables s,t in equations and integrals | source | Universally quantified times in the stated interval; integration variables are bound locally. |
| Interval memberships in the equations | source | The equations hold throughout [0,T]. |

## Shared definitions and semantic checks

I inspected `lean/AnalysisBase/Spec/Domains/Torus.lean`, the only project
Spec imported by these challenges. The reachable project definitions are
`IsPeriodic`, `partialDeriv`, `euclideanCell` (where used), and
`SmoothPeriodic` with its evaluation coercion (where used).

- Body: PASS. `IsPeriodic` is invariance under every integer translation;
  `partialDeriv i f x` is `fderiv R f x` applied to the ith unit vector;
  `euclideanCell d` is precisely the coordinate product (0,1]^d.
  `SmoothPeriodic` has exactly `toFun`, `smooth`, and `periodic` fields.
- Carrier/type: PASS. Real Euclidean d-space has the intended Euclidean
  gradient and Hessian; sums of coordinate squares are the squared Euclidean
  gradient/Frobenius norms. The cell has volume one, also for d=0.
- Independence of representatives: PASS. Periodic lifts descend to the
  torus, their derivatives remain periodic, and integration over this
  half-open fundamental cell equals integration over the unit torus.
- Characterization: PASS. These are the actual periodicity, smoothness,
  coordinate derivatives and integration domain, not opaque proxies or
  hypotheses containing the desired estimate.
- Arbitrary choices: PASS. There is no `Classical.choose` or fallback
  definition in this project statement closure. `fderiv` is total, but all
  derivatives evaluated in the statements are justified by smoothness.
  The quotient section and weak-derivative definitions in the same Spec
  file are not used by these statements.

All bundle fields are expanded in the binder table when relevant. No
unmentioned parameter-free proposition is hidden inside a bundle. Inner
lambda/integral variables are real times, Euclidean points or finite
coordinate indices; the table records those scopes too.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` was attempted without `--write`. It exited
before producing warnings: `PermissionError: [Errno 1] Operation not permitted`
opening `~/WorkLocal/lean4mfg/memory.lock`. I did not bypass the
machine memory lock. Therefore this report does NOT claim a successful
coherence run or an empty mechanical warning list. Manual inspection of
all project definitions in the statement closure found no zero-argument
`Prop`, hidden estimate, or disguised theorem hypothesis. Any warnings
from a later successful coherence run remain to be checked mechanically.
The production and challenge signatures were compared directly, not merely
through the generated note excerpt. No build, audit recording, approval,
review command or writing git operation was performed. No other system's
comparison or seeded-test fixture was read.

Known traps: no compact-support/density claim, scalar dual identification,
vector-valued duality theorem, or L1 weak subsequence assertion occurs here.
The quantities are classical finite-dimensional real-valued calculus, so
none of the four section 7 traps is being silently used. Compactness used
below is ordinary compactness of the time interval and spatial cell closure,
not weak compactness of an L1 ball.

## Source versus note; note versus Lean

The formula, factor 1/2, weight m+m0, coupling m F(m), all equations and
quantifier order agree between the note, production and challenge.
In particular C is outside the universal quantification of u,m. This is
an a priori estimate, not the trivial boundedness of one smooth solution.
The note represents the local scalar-coupling case named in its Statement
(F:R->R); it does not encode the chapter's alternative nonlocal operator.
Time-outer versus space-outer integration is equivalent by continuity and
Fubini. There is a minor citation error: Proposition 6.6 is in section 6.2,
not section 6.1 as the note's Fidelity paragraph says. The proposition and
page are correct and identify the mathematical source unambiguously.

Condition (6.4) is a property of F with a uniform constant, not a separate
estimate assumed only for the already-selected solution. This reading is
essential. The universal density binder is not a disguised conclusion or
an added PDE estimate. Continuity in place of smoothness is a genuine
weakening of hypotheses, explicitly disclosed and justified next.

## Independent proof, including weighted absorption

Let A=integral (m+m0)|Du|^2/2 and B=integral m F(m), over space-time.
The multiplier identity in the source gives A+B bounded by fixed-data
terms, integral m0 F(m), and two cross terms involving Dm0 and DuT.
Mass conservation follows by integrating the actual Fokker–Planck equation.
The positive minimum of m0 and Young's inequality absorb at most A/2;
the remaining constants involve epsilon squared times integral |Dm0|^2/m0,
the smooth data norms, and T.

One must NOT infer the needed weighted absorption simply by multiplying
(6.4) by max m0: that would give an unusable coefficient if max m0>1.
Here is an independent justification from its universal hypothesis.
For d>=1, approximate positive two-valued probability densities by smooth
periodic ones, preserving mass and keeping their ranges in a compact
positive interval. Continuity of F permits passing the integral inequality
to the limit. Writing G(s)=(1-s/2)F(s), the limiting condition is
(theta G(a)+(1-theta)G(b))<=CF whenever theta a+(1-theta)b=1.
Fix b=3 and let 0<a<=1: theta=2/(3-a), so the coefficient of F(a) is
bounded below by a positive constant and the F(3) term stays bounded.
Thus F is uniformly bounded above on (0,1]. Fix a=1/2 and take b>=4:
1-theta=1/(2b-1), and (1-theta)(1-b/2) is negative with absolute value
bounded away from zero. This gives a uniform lower bound F(b)>=-K.
These deductions use only continuity at positive arguments and (6.4).

Choose 0<kappa<=min m0 and M>=max(max m0,4). On s<=min(kappa,1),
negative F(s) is harmless since m0>=s/2, and positive F(s) is bounded
above. On the compact middle interval F is bounded. For s>2M, positive
F(s) is harmless since m0<=s/2, and negative F(s) is bounded below by -K.
Consequently (m0(x)-s/2)F(s)<=A0+K0 s uniformly in x,s>0.
Integration at a unit-mass density yields
integral m0 F(m)<=C0+(1/2)integral m F(m).
Combining gives A/2+B/2<=fixed constant, hence A+B<=C.
No nonnegativity or monotonicity of F was inserted in this argument.
For d=0, m0=m=1, all gradients vanish, and the energy is T F(1),
bounded by a positive constant depending on the fixed data.
This supplies the proof sketch for the section 14 generalization.

## Constants, junk values, witnesses and scope

C can depend on d,V,uT,m0,F,CF,epsilon,T and cannot depend on u,m.
That matches the source's uniformity. No unjustified uniformity in epsilon
or F is claimed. The signed coupling term is not advertised as separately
nonnegative. A concrete instance is V=uT=F=u=0, m0=m=1, CF=0 and any
T>0, epsilon>=0; choose C=1. Smoothness and strict positivity on the compact
space-time cylinder put m in a compact subinterval of (0,infinity), so
F(m) and the full integrand are continuous and integrable. Neither inner
nor outer integral defaults to zero. The derivatives are classical, and
the displayed denominator is the nonzero constant 2. The proof's division
by m0 is protected by its positive compact minimum. The full PDE energy
estimate is stated; no scalar inequality or assumed energy bound replaces it.

Verdict: PASS
The local classical estimate, its uniformity and weighted absorption are
sound. The section-number typo is bibliographic, not a change of theorem.
The mechanical coherence limitation is recorded separately above.
