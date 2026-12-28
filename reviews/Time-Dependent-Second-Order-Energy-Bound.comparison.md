# Fidelity comparison — Time-Dependent-Second-Order-Energy-Bound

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

Proposition 6.10, section 6.4.2, p. 65: for classical solutions of (6.2),
with m0,uT,V of class C^2 and local coupling F, there is C>0 independent
of (u,m) such that integral_0^T integral [|D^2u|^2 m+F'(m)|Dm|^2]
<= C+C ||u(.,0)||_L1. This is not an unconditional constant bound.
The proof gives exactly -integral_0^T integral Delta V m
+integral m(T) Delta uT-integral Delta m0 u(0).
Thus C can depend on T and the C^2 data; monotonicity or nonnegativity of
F is not required for this signed identity/upper bound. The result includes
epsilon=0. Smoothness of the solution is the standing classical assumption.


## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : Nat | ruled | plan.md section 14: concrete periodic setting; d=0 checked below. |
| T : Real | source | Time horizon. |
| hT : 0 < T | standing | p. 61. |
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
| hm0_mass | standing | Unit initial mass. |
| Existential C | source | Proposition 6.10 uniform constant, made explicitly independent of epsilon and F by its identity. |
| C > 0 | source | Proposition 6.10. |
| Universal epsilon after C | ruled | plan.md section 14: any real epsilon; cancellation proof below. |
| Universal F after C | source | Any local coupling; the printed identity has data-only coefficients. |
| Universal u after C | source | Every solution value function. |
| Universal m after C | source | Every solution density. |
| ContDiffOn F on Ioi 0 | standing | Local coupling smooth on positive arguments, p. 61. |
| ContDiff uncurry u | standing | Classical smoothness on the cylinder. |
| ContDiff uncurry m | standing | Classical smoothness on the cylinder. |
| Periodicity of u slices | standing | Torus convention. |
| Periodicity of m slices | standing | Torus convention. |
| Positivity of m | standing | Classical positive density. |
| Hamilton–Jacobi equation | source | (6.2). |
| Fokker–Planck equation | source | (6.2). |
| Terminal condition u(T)=uT | source | (6.3). |
| Initial condition m(0)=m0 | source | (6.3). |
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

Proposition 6.10 on p. 65 is correctly identified. The note, production and
challenge have the same squared Hessian sum, factor m, derivative F'(m),
squared density gradient, and right side C+C integral |u(0,x)|.
In particular, the solution-dependent L1 term is NOT dropped or hidden
in the existential constant. The source explicitly requires a local F.
Smooth data in the bundle use the chapter's standing smooth convention;
the explicit C2 wording in Proposition 6.10 states sufficient data
regularity and is not a licence to drop classical solution regularity.
Every solution here has smooth initial/terminal traces in any event.
No initial positivity assumption is lost: positivity of m at t=0 and
the initial condition imply it. If m0 is not positive, there is no solution
in the universally quantified class; this does not affect the nonempty
positive-data cases or make the mathematical estimate vacuous.

The changes are disclosed: all real epsilon and a bound uniform in both
epsilon and F. No monotonicity of F is needed for this signed upper bound.
The note only interprets separate positive energy control when F'>=0.

## Independent proof and constant dependencies

Periodic integration of the Fokker–Planck equation gives mass m(t)=1.
Apply the spatial Laplacian to the Hamilton–Jacobi equation, multiply by m,
and integrate by parts. The diffusion terms cancel for every real epsilon.
With J(t)=integral m Delta u, the identity is
integral [m |D^2u|^2+F'(m)|Dm|^2]=-integral m Delta V+J'(t).
Integrate from 0 to T and use the boundary data and integration by parts
at time zero. The result is precisely
-integral_0^T integral m Delta V+integral m(T) Delta uT
-integral u(0) Delta m0, as in the source.
Let A=T||Delta V||_infinity+||Delta uT||_infinity and
B=||Delta m0||_infinity. Then C=max(1,A,B) is positive and gives
the asserted C+C||u(0)||_1 bound. This C depends only on d,T,V,uT,m0,
not on epsilon,F,u,m. The order of Lean's quantifiers therefore states
a valid strengthening already justified by the source proof. This also
justifies the section 14 extension to negative epsilon; it makes no claim
of existence for a backward-diffusive problem. When d=0 the spatial
energy is zero, so C=1 suffices directly.

## Vacuity, junk values and readability

V=uT=F=u=0, m0=m=1 gives a genuine solution for every epsilon and T>0.
The target is then 0<=C, with C=1. Thus no inconsistent bundle is
responsible for the bound. For general solutions, compact-cylinder strict
positivity and smoothness place m in a compact positive interval; the
ordinary derivative F' is smooth there. All `fderiv` and `deriv` values
are classical. Both integrands and |u(0)| are integrable, and the time
integral is correctly oriented by T>0. There is no variable denominator.
The displayed squared sums are the Hessian and gradient energies, not
unrelated norms or a weakened intermediate scalar inequality. The only
solution-dependent term on the right is the explicitly retained initial
L1 norm. All hypotheses have direct standard PDE meanings.

Verdict: PASS
The full source estimate is retained, including its essential L1 term,
and the stronger constant independence and viscosity range follow from
the exact identity. The mechanical coherence limitation is recorded above.
