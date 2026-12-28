# Fidelity comparison — Value-Function-Lower-Bound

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

Proposition 6.2, section 6.1, p. 62 assumes a classical solution of (6.2)
and F>=0. It asserts a lower bound for u; its proof states the explicit
pointwise bound u(x,t)>=-||uT||_infinity-(T-t)||V||_infinity for every
x and t in [0,T]. The comparison subsolution is the right-hand side.
Equivalently, for any nonnegative constants U,K majorizing |uT|,|V|,
u(x,t)>=-U-(T-t)K. These constants are data bounds chosen independently
of the solution; there is no solution-dependent existential lower bound.
The argument applies to epsilon>=0, including the deterministic endpoint.


## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : Nat | ruled | plan.md section 14: concrete periodic setting including d=0, checked below. |
| u | source | Classical value function. |
| m | ruled | plan.md section 14: arbitrary positive function is sufficient for the HJ comparison; proof below. |
| V | standing | Smooth periodic datum in GPV p. 61. |
| V.toFun | source | The corresponding real-valued function on the torus, represented by its lift. |
| V.smooth | standing | Chapter 6 assumes all data smooth; this is not a hidden estimate. |
| V.periodic | standing | Unit-torus setting; integer translation invariance. |
| uT | standing | Smooth periodic datum in GPV p. 61. |
| uT.toFun | source | The corresponding real-valued function on the torus, represented by its lift. |
| uT.smooth | standing | Chapter 6 assumes all data smooth; this is not a hidden estimate. |
| uT.periodic | standing | Unit-torus setting; integer translation invariance. |
| F : Real -> Real | ruled | plan.md section 14: no continuity required for this one-sided comparison, proved below. |
| epsilon : Real | source | Viscosity coefficient. |
| T : Real | ruled | plan.md section 14: T=0 and empty T<0 interval are checked below. |
| h_epsilon : 0 <= epsilon | standing | Chapter viscosity convention; sign genuinely used here. |
| hu_smooth | standing | Classical smooth u. |
| hu_per | standing | Spatial torus convention at all relevant times. |
| hm_pos | standing | Positive density, p. 61. |
| hF_nonneg | source | F>=0, Proposition 6.2. |
| s>0 inside hF_nonneg | standing | Coupling evaluated only on the positive density domain. |
| hu_term | source | Terminal datum (6.3). |
| hHJ | source | Hamilton–Jacobi equation of (6.2). |
| t : Real | source | Every time of the bound. |
| ht : t in Icc 0 T | source | Bound throughout the time cylinder. |
| x : EuclideanSpace | source | Pointwise conclusion for every spatial point. |
| y in the two supremum ranges | standing | Full spatial torus, equivalently all points of the periodic lift. |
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

Proposition 6.2, p. 62, and the bound displayed in its proof are correctly
cited. The note, actual production and challenge agree exactly on
-||uT||_infinity-(T-t)||V||_infinity <= u(t,x), with the suprema expressed
as `sSup` of the absolute-value ranges. The norm is not an unbounded-space
integral norm of a periodic lift. It is the genuine finite uniform norm,
equivalently the essential supremum of the continuous function on the torus.
The note expressly drops the unused Fokker–Planck equation, smoothness and
periodicity of m. It also imposes only nonnegativity on F. These extend the
scope without adding a premise or weakening the conclusion.

## Independent proof and generalized scope

Set U=sup |uT| and K=sup |V|. Suppose u(t,x)<-U-(T-t)K.
The terminal condition implies t<T. Choose delta>0 small enough that
w(s,y)=u(s,y)+U+(T-s)K+delta(T-s) is still negative at (t,x).
It is nonnegative at T and attains a negative global minimum on the
compact periodic cylinder. At a minimizing point (s0,y0), s0<T,
Du=0 and Delta u>=0. A right-sided time variation gives w_t>=0,
including if s0=0; hence -u_t<=-K-delta. As epsilon>=0 and V<=K,
the HJ equation gives F(m)<=-delta, contradicting m>0 and F>=0.
This proves the stated generalization under plan.md section 14 without
using any derivatives, measurability or equation for m, or regularity of F.
The HJ identity itself ensures its composed right-hand side agrees with
a smooth function where needed, although even that continuity is unused.

For T=0 the terminal condition alone proves the bound. For T<0 there is
no admissible t; this empty-domain extension is disclosed and does not
replace the genuine positive-time assertion. For d=0 the spatial sums
vanish and the same time-minimum argument, or integration of u_t<=V,
proves the estimate. Endpoint times 0,T and epsilon=0 are included.

## Constants, witnesses, definitions and junk values

There is no existential solution-dependent bound. The floor depends only
on the actual fixed uT,V,T,t, and is uniform in epsilon>=0, F, m and the
solution. Nonemptiness of Euclidean space (also d=0) makes each range
nonempty, and smooth periodic data attain finite maxima on [0,1]^d.
Thus `sSup` is the genuine supremum, never its junk value for an unbounded
or empty range. All HJ derivatives are justified by joint smoothness of u.
There are no integrals in this target and no variable denominator. Values
of F at nonpositive arguments are irrelevant. V=uT=F=u=0, m=1 provides
a concrete witness for every nonnegative epsilon and every T>=0.
The pointwise lower bound is the source comparison estimate itself, not
merely an existential minimum of an individual continuous solution.

Verdict: PASS
The explicit data-only lower bound, signs, endpoints and supremum
semantics match the source. Removing unused density assumptions is sound.
The mechanical coherence limitation is recorded separately above.
