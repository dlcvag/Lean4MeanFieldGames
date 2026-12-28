# Fidelity comparison: Ergodic-LQG-MFG-Isotropic-Exists

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before the note or formalization

This comparison was reconstructed independently from the sources before opening
any note body, generated expression, production Lean, or challenge. Existing
comparison files were not read. A filename inventory under `literature/`
contains neither Bardi's 2012 article (`MR2928378`) nor Bardi–Priuli 2014
(`BP`); the bibliography does contain both correct articles. The primary
sources were therefore inspected online, which identifies the mathematics
but does not satisfy plan.md section 7's local-source requirement.

Bardi 2012, section 4, equations (30)-(35), Theorem 4.1:
[author manuscript](https://cvgmt.sns.it/media/doc/paper/483/bardi_corrected_3.pdf).
The state is one-dimensional. Diffusion nu and control weight R are positive,
A,h,r,beta,gamma,eta are real data, and the limiting displacement coefficient
q obeys 2q+R A^2>0 and 2q+R A^2+beta !=0. Coupling is
q(x-h)^2+beta(x-h)E[Y-r]+gamma(E[Y-r])^2+eta E[(Y-r)^2].
A solution has positive probability density m and satisfies both stationary
HJB and KFP equations on all R. The value is normalized by
min_x(v(x)-R A x^2/2)=0. The theorem gives a unique normalized
quadratic-Gaussian triple; stronger unrestricted uniqueness uses beta>=0.
Large-population convergence additionally assumes nearly identical players
and the coefficient scalings (29). The Gaussian's covariance is positive,
its mean solves a scalar consistency equation, and its normalizer is fixed
by unit mass, not an independent parameter.

Bardi–Priuli 2014, equations (5.2)-(5.11), Theorem 5.1(i), and section 6.1:
[published article](https://www.research.unipd.it/retrieve/e14fb268-6e80-3de1-e053-1705fe0ac030/Bardi_Priuli_sicon_copyright.pdf).
For every finite positive dimension d, diffusion nu, control-cost R and
self-cost Q are symmetric positive-definite matrices. A,H,Delta and the
coupling matrices are data. Candidates are v(x)=x^T Lambda x/2+rho^T x
and normalized Gaussian m with positive-definite precision Sigma and mean mu.
The stationary equations impose Lambda=R(nu Sigma+A),
rho=-R nu Sigma mu, the Riccati equation
Sigma nu R nu Sigma/2=A^T R A/2+Q, a linear mean equation, and a scalar
cost equation. Existence is equivalent to Riccati/Sylvester compatibility
plus mean-system consistency; uniqueness requires invertibility of the
mean matrix. Section 6.1 assumes symmetric A, nu=nu_bar I, R=r I,
nu_bar,r>0 and nonnegative coupling matrix B, and obtains explicit precision
Sigma=nu_bar^(-1)sqrt(2Q/r+A^2). Q itself need not be scalar.
The resulting witnesses depend on all problem data. The source's Gaussian
normalizer depends only on Sigma and d. No isotropic scalar ansatz or
particular centered quadratic coupling is a standing convention of the
general source theorem.

## Verdict and source fidelity

Verdict: FAIL

The explicit solution theorem is true and the Lean matches the note's
Statement. The failure is source fidelity: neither cited article is in
`literature/`, the cited sections concern finite-player systems instead of
the relevant mean-field statements, and the Fidelity paragraph gives an
incorrect matrix identification. In BP notation the required self-cost is
Qhat=((q+kappa)/2)I, not Q=qI; its B is a cost cross-coupling matrix, not
the control matrix claimed in the note, and the stated S notation does not
identify the source's full mean-field cost. Bardi 2012 is explicitly
one-dimensional, so the sentence saying both sources treat general matrix
systems is also inaccurate. The actual mean-field results are Bardi
section 4, Theorem 4.1, and BP section 5, Theorem 5.1; the isotropic
construction can be checked directly by the parameter map below.

Concrete counterexample to the printed source specialization: take d=1,
nu=1, q=-1, kappa=2, x0=0. These data meet every hypothesis of the target.
They give p=1, lambda=1, u(x)=x^2/2 and standard normal m, satisfying
both PDEs. But the note's proposed source matrix Q=qI=-I is not positive
definite and is disallowed by BP hypothesis (5.3). The correct effective
source matrix is Qhat=I/2, which is positive definite. Thus this is a
counterexample to the purported parameter map, not a refutation of the
valid Lean theorem. Fixing citations/local-source availability and spelling
out the correct dictionary would address the identified fidelity failures.

The note does clearly name the isotropic restriction, its smooth
quadratic-Gaussian functions, and the positive-dimension convention. Those
restrictions are acceptable under plan.md section 7's 22 November decision;
this audit does not reject the result merely because the source has more
general matrix data or more conclusions.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : Nat` | source | Finite Euclidean state dimension of BP. |
| `hd : 0 < d` | standing | Source positive-dimension convention, explicitly explained in the note. |
| `nu : Real` | source | Isotropic diffusion coefficient. |
| `q : Real` | source | Scalar anchoring coefficient after the correct source reparameterization. |
| `kappa : Real` | source | Scalar mean-coupling coefficient after that reparameterization. |
| `hnu : 0 < nu` | source | Strict positivity of diffusion. |
| `hqk : 0 < q+kappa` | source | Positive source self-cost Qhat=((q+kappa)/2)I. |
| `x0 : EuclideanSpace Real (Fin d)` | source | Common reference H=Delta=x0. |
| `p := sqrt(q+kappa)` | source | Explicit positive scalar Riccati root. |
| `lam := nu*d*p` | source | Scalar ergodic cost for the centered solution. |
| `mu := (p/(2pi nu))^(d/2)` | source | Unit-mass normalizer of the Gaussian. |
| `u := fun x => (p/2)*norm(x-x0)^2` | ruled | Disclosed isotropic centered value ansatz; plan.md section 7, restricted-statements decision of 22 November 2026. |
| `x` in the definition of u | typing | Point at which the value function is evaluated. |
| `m := fun x => mu*exp(-(p/(2nu))*norm(x-x0)^2)` | ruled | Disclosed isotropic Gaussian ansatz; plan.md section 7, 22 November 2026 decision. |
| `x` in the definition of m | typing | Density evaluation variable. |
| `ContDiff Real infinity u` | source | Gaussian-quadratic solution has this regularity; it implies source C2. |
| `ContDiff Real infinity m` | source | Gaussian smoothness. |
| `forall x, 0 < m x` | source | Strictly positive probability density. |
| `Integrable m volume` | source | Genuine density integrability. |
| `integral m=1` | source | Probability normalization. |
| `Integrable (fun x => m x smul x) volume` | source | Finite first moment; implied by the source Gaussian/P2 carrier. |
| `integral (m x smul x)=x0` | source | Self-consistent mean. |
| `forall x` in the HJB identity | source | Pointwise stationary HJB equation. |
| `y` in the HJB first-moment integral | typing | Dummy integration variable. |
| `forall x` in the Fokker–Planck identity | source | Pointwise stationary forward equation. |
| `y` in the vector field differentiated for divergence | typing | Function argument, distinct from the evaluation point. |

All project-defined bundle fields have been checked: there are no such
bundles in this target. The scalar ansatz is explicit, not hidden in a
hypothesis-bearing solution structure. The table records the valid corrected
source interpretation; the note's incorrect map is the failure above.

## Independent mathematical proof and note-to-Lean comparison

Let p=sqrt(q+kappa)>0. Gaussian integration gives positive density m,
integral m=1, integrable first moment and mean x0. Both u and m are smooth.
The classical formulas are grad u=p(x-x0), Laplacian u=pd and
nu grad m=-m grad u. Hence taking divergence gives
-nu Laplacian m-div(m grad u)=0. The HJB left side is
-nu*d*p+(p^2/2)|x-x0|^2+nu*d*p
= ((q+kappa)/2)|x-x0|^2,
which equals its right side because the mean is x0. This proves the full
claimed explicit PDE solution, including both equations, rather than only
an algebraic necessary condition or a statement assuming its conclusion.

The production target and its independent challenge have identical data,
lets and all nine conjoined claims: smoothness twice, positivity, density
integrability, mass, first-moment integrability, mean, HJB, and FP. The
note does not suppress integrability or replace exact identities by
almost-everywhere ones. All witnesses are explicit functions of the
universally quantified d,nu,q,kappa,x0, not independently chosen parameters.
p depends on q+kappa; lambda on nu,d,p; mu on nu,d,p; u and m additionally
on x0. No forbidden dependence on the later point x is possible.

For d=nu=q=1, kappa=0, x0=0, this is the standard normal density and
u(x)=x^2/2, lambda=1, giving a concrete nonvacuous instance. The result
also holds at d=0, but the note explicitly explains the adopted d>=1 source
convention and does not claim that hd is analytically required. Positivity
of nu and q+kappa excludes degenerate variance and zero denominators.

## The actual relation to the sources

The target coupling is a legitimate special case of the mean-field cost in
Bardi–Priuli section 5, but it requires the following parameter dictionary,
not the one printed in the existence note:

- drift A=0, control weight R=I, diffusion matrix nu=nu_scalar I;
- H=Delta=x0;
- Qhat=((q+kappa)/2)I, Bhat=-kappa I, Chat=0, Dhat=(kappa/2)I.

Indeed, writing a=x-x0 and b=mean(m)-x0 gives
((q+kappa)/2)|a|^2-kappa<a,b>+(kappa/2)|b|^2
= (q/2)|x-x0|^2+(kappa/2)|x-mean(m)|^2.
Thus positive self-cost in the source is exactly q+kappa>0, not q>0.
The mean consistency matrix is (q/2)I. The source precision is (p/nu)I,
where p is the target's value-function curvature. A scalar source precision
must not be confused with the scalar p in the note. These equations also
show why the centered choice c=x0 always works even when q=0.

For the one-dimensional Bardi model the dictionary is A=0, R=1,
q_source=(q+kappa)/2, beta=-kappa, gamma=kappa/2, eta=0, h=r=x0.
Its Theorem 4.1 nonresonance condition then becomes q!=0. Thus its unique
quadratic-Gaussian theorem alone does not cover the q=0 family. The
consistent singular mean equation in Bardi–Priuli Theorem 5.1(i) can cover
that family. The current locators in the notes point to finite-player
sections instead of these mean-field results.

The BP quadratic ansatz is normalized by v(0)=0, whereas the note uses
u(c)=0. The PDE is unchanged by adding a constant, but the functions differ
by p|c|^2/2 when c!=0. For example d=1, nu=p=q=1, kappa=0, c=x0=1 gives
u(0)=1/2 in the note and v(0)=0 in BP. This is an explicit normalization
translation required for a faithful source comparison, not a counterexample
to the displayed PDE.

## Definitions, junk values, and known traps

There are no project-defined bundles or structures in either target.
The functions are explicit lets over the finite-dimensional Euclidean
space; the sole imported notions appearing in the target are standard
Mathlib calculus, integration, norms, powers, and scalar operations.
The Laplacian is the trace of the derivative of the gradient and the
divergence is the trace of the derivative of the vector field, which are
the classical Euclidean definitions on these smooth functions. No fderiv
fallback is used. The positive Gaussian decay coefficient gives actual
integrability of m and of |x|m (indeed of every polynomial moment), so the
first moment is a genuine Bochner integral. Both denominators 2nu and
2pi nu are nonzero, and the real-power base p/(2pi nu) is positive.
There is no arbitrary representative, `Classical.choose`, or assigned
zero fallback in a definition. The carrier R^d and the function bodies are
well defined and characterize the stated scalar ansatz. The model does not
assert uniqueness outside that ansatz or a stochastic verification theorem.
It is readable as a concrete classical stationary MFG result.

The known compact-support/restricted-measure error does not occur on this
whole-space Gaussian model. No dual identification for L-infinity and no
L1 weak compactness inference occurs. Vector-valued integration is over
finite-dimensional Euclidean space, which has all required completeness
and measurability structure. No missing target-space hypothesis is hidden.

## Mechanical warnings and verification boundary

The root auditor ran `python3 tools/mfg.py coherence` without `--write`.
It printed no warning for either LQG target, including no nullary Prop in
the closure. Its exit 1 comes from stale generated book and status editions;
three task-status warnings concern unrelated GPSM notes and the upstream
missing-note count is global. This uses existing exported evidence, not a
new Lean rebuild. I compared production and challenge signatures directly.
No existing comparison or audit fixture was read. No audit, approval or
git-writing command was run.
