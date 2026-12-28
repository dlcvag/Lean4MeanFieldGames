# Fidelity comparison — Hamiltonian-Energy-Conservation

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

Proposition 6.14, section 6.7, p. 67 replaces the quadratic Hamiltonian by
an autonomous H(x,p) and takes an increasing primitive Phi:R->R.
For each smooth periodic solution of (6.15),
-u_t+H(x,Du)=epsilon Delta u+Phi'(m) and
m_t-div(D_p H(x,Du)m)=epsilon Delta m,
the time derivative of integral [H(x,Du)m-Phi(m)+epsilon Du.Dm] is zero.
All solution functions and coefficients have the smoothness needed for the
printed differentiation and integration by parts, under the chapter's
smooth convention. The conclusion holds at every interior time; continuity
then makes energy equal at all pairs of times in [0,T]. There is no uniform
numerical energy bound or externally fixed energy constant. The energy
level may depend on the particular solution.


## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : Nat | ruled | plan.md section 14: concrete periodic Euclidean setting, including d=0; proof below. |
| T : Real | ruled | plan.md section 14: the same concrete cylinder identity; T=0 and T<0 checked below. |
| epsilon : Real | ruled | plan.md section 14: algebraic identity for every real viscosity; proof below. |
| H | source | Autonomous Hamiltonian H(x,p) in (6.15). |
| Phi | ruled | plan.md section 14: drop increasingness, which the identity does not use; proof below. |
| u | source | Value-function trajectory. |
| m | ruled | plan.md section 14: signed, unnormalized densities also satisfy this identity; proof below. |
| hH_smooth | standing | Chapter smooth convention, made joint in (x,p). |
| hH_per | standing | H is defined on the spatial torus. |
| hPhi_smooth | standing | Smooth coefficient under the chapter convention, with Phi defined on R on p. 67. |
| hu_smooth | standing | Classical smooth solution, represented on ambient space-time. |
| hm_smooth | standing | Classical smooth solution, represented on ambient space-time. |
| hu_per | standing | Spatial torus convention for u at every required time. |
| hm_per | standing | Spatial torus convention for m at every required time. |
| hhj | source | First equation (6.15), with the correct signs and Phi derivative. |
| hfp | source | Second equation (6.15), with momentum derivative of H and density in the flux. |
| Conclusion t | source | Arbitrary time of the energy derivative. |
| Conclusion t in Icc 0 T | ruled | plan.md section 14: endpoints admitted under ambient smoothness; proof below. |
| Momentum variable p in hH_per | source | Periodicity for every momentum, not just momenta attained by Du. |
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

The note and both actual Lean signatures agree, including all signs, the
momentum rather than spatial derivative of H in the flux, the positive
viscous cross term, and `HasDerivAt` rather than an unguarded `deriv = 0`.
Proposition 6.14 and equation (6.15) are correctly cited; the rendered
source page 67 was also inspected. The source's increasing Phi, positive
probability density and nonnegative viscosity are omitted explicitly in
Fidelity. Those are valid generalizations, not added assumptions. Global
smooth lifts implement the chapter's smooth classical convention; one may
extend smooth cylinder data locally in time and then smoothly to ambient
time without altering any jet on the cylinder. No boundary condition at
0 or T is needed for this instantaneous conservation law.

## Independent proof and endpoint checks

Write q=Du and b=D_pH(x,q)m. Differentiate the integral under the integral
sign on the compact cell closure. Its derivative is the integral of
(H-Phi'(m))m_t + b.Du_t + epsilon(Du_t.Dm+Du.Dm_t).
Periodic integration by parts gives the integral of
(H-Phi'(m)-epsilon Delta u)m_t
-(div b+epsilon Delta m)u_t. The two PDEs make this u_t m_t-m_t u_t=0.
This proves the claimed generality under plan.md section 14 without sign,
normalization, convexity or monotonicity assumptions.

There is a subtle endpoint issue: periodicity of slices at T=0 alone does
not imply periodicity of time derivatives. Here the PDEs themselves give
u_t=H(x,Du)-epsilon Delta u-Phi'(m) and
m_t=div b+epsilon Delta m at the specified time, so both are periodic even
when T=0. Thus the integrations by parts still work. Smoothness in ambient
time justifies the two-sided `HasDerivAt` at 0 and T. For T<0 the conclusion
has an empty time domain, explicitly acknowledged by the note; it is not
the reason conservation holds for nonempty cylinders. For d=0 all spatial
sums vanish, m_t=0 and u_t=H-Phi'(m); the same chain rule gives zero.

## Constants, vacuity and readability

There is no existential uniform constant or solution witness in the target.
The conserved energy level can depend on H,Phi,epsilon,u,m; the theorem
does not incorrectly assert that all solutions share one energy. The full
spatial integral is differentiated, not an arbitrary energy variable.
Take H=Phi=u=0 and m=1 for a smooth positive mass-one witness in every
dimension and every horizon. The energy is a genuine finite integral for
every real time, because its integrand is continuous on the compact cell
closure. Joint smoothness supplies every time, momentum and spatial
Fréchet derivative. Division by zero does not occur. The statement is a
readable coordinate expansion of the Hamiltonian conservation law, not a
weakened scalar cancellation lemma standing in for it.

Verdict: PASS
The source conservation law is faithfully represented, with explicit,
valid extensions and a non-vacuous differentiability conclusion. The
mechanical coherence limitation is recorded separately above.
