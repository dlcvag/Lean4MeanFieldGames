# Fidelity comparison: Ergodic-LQG-MFG-Equilibrium-Iff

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

The Lean equivalence is mathematically correct and matches the note's
Statement, but the source evidence and attribution do not pass the requested
audit. Neither cited article is present under `literature/`, as required by
plan.md section 7. The note cites Bardi 2012 section 3 “Theorem 3.1”; the
inspected author manuscript has Lemma 3.1 (a finite-player symmetry lemma)
and Theorem 3.3 there. Bardi's mean-field theorem is Theorem 4.1 in section 4,
and he treats one-dimensional states, contrary to the note's description
of both sources as general matrix classifications. BP's relevant
mean-field result is section 5, Theorem 5.1, not the cited sections 3–4.
The online papers allow the mathematical comparison below; they do not
repair the missing local source or incorrect locators.

A concrete counterexample to identifying the target with Bardi's
nonresonant classification is d=nu=p=1, q=0, kappa=1, x0=0, c=1, lambda=1.
The note's functions solve its equations, and every real c gives another
solution. Under the actual source parameter dictionary, q_source=1/2,
beta=-1, so 2q_source+beta=0. Bardi Theorem 4.1 explicitly excludes this
case and its conclusion is unique quadratic-Gaussian solvability. The
example does not refute the Lean theorem and does not contradict BP's
more general singular-case theorem; it shows precisely why the cited
Bardi result and the claimed classification cannot be identified without
an explicit extra argument and correct source location.

The isotropic centered restriction is plainly stated, so restriction itself
is not a failure under the 22 November decision in plan.md section 7.
However the nonexistence branch q+kappa<=0 extends beyond the positive
self-cost assumptions of the source mean-field theorem; it is a valid
coefficient-comparison argument, supplied below, rather than something
established by the present citation. The note should distinguish the
source specialization from that additional algebraic classification.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : Nat` | source | Finite Euclidean state dimension in BP. |
| `hd : 0 < d` | standing | Positive state dimension; essential to compare the quadratic coefficient. |
| `nu : Real` | source | Isotropic diffusion coefficient. |
| `hnu : 0 < nu` | source | Positive-definite diffusion in the scalar specialization. |
| `q : Real` | source | Scalar anchoring coefficient after the explicit parameter dictionary below. |
| `kappa : Real` | source | Scalar mean-coupling coefficient after that dictionary. |
| `x0 : EuclideanSpace Real (Fin d)` | source | Common reference position H=Delta=x0. |
| `p : Real` | ruled | Scalar curvature in the explicitly restricted centered ansatz; plan.md section 7, restricted-statements decision of 22 November 2026. |
| `hp : 0 < p` | source | Positive Gaussian precision, essential for normalized density. |
| `c : EuclideanSpace Real (Fin d)` | source | Candidate population mean. |
| `lam : Real` | source | Candidate ergodic value. |
| `mu := (p/(2pi nu))^(d/2)` | source | Required Gaussian normalizer for precision (p/nu)I, not a free witness. |
| `u := fun x => (p/2)*norm(x-c)^2` | ruled | Centered isotropic quadratic restriction, explicitly named; plan.md section 7, 22 November 2026 decision. |
| `x` in the definition of u | typing | Argument of the explicitly defined value function. |
| `m := fun x => mu*exp(-(p/(2nu))*norm(x-c)^2)` | ruled | Isotropic Gaussian restriction; plan.md section 7, 22 November 2026 decision. |
| `x` in the definition of m | typing | Argument of the explicitly defined density. |
| `forall x` in the HJB identity on the left of the iff | source | Equation on all Euclidean space, with no almost-everywhere weakening. |
| `y` in the first-moment integral | typing | Dummy integration variable over all R^d. |
| `0 < q+kappa` in the conclusion | source | Positive self-cost/precision condition after reparameterization. |
| `p=sqrt(q+kappa)` in the conclusion | source | Positive solution of the scalar Riccati equation. |
| `q smul (c-x0)=0` in the conclusion | source | Specialized mean-consistency equation. |
| `lam=nu*d*p` in the conclusion | source | Specialized constant HJB coefficient, with the centered normalization. |

No project bundle fields are omitted: none are used. The source-ruling
rows describe a disclosed restriction, not permission to substitute the
wrong citation or to call Bardi's one-dimensional theorem matrix-valued.

## Independent mathematical proof and note-to-Lean comparison

For positive p and nu, the Gaussian is smooth, positive, has unit mass,
and has mean c. Its covariance is (nu/p)I. The value function is smooth,
with gradient p(x-c) and Laplacian pd. Set z=x-c and a=c-x0. The HJB
identity is exactly the polynomial identity

(lambda-nu*d*p)+(p^2/2)|z|^2
= ((q+kappa)/2)|z|^2 + <z,q*a>+(q/2)|a|^2.

Comparison at z and -z, for example at z=q*a, forces q*a=0. Consequently
q|a|^2=0 and evaluation at z=0 gives lambda=nu*d*p. Since d>0 one may
use a unit coordinate vector to get p^2=q+kappa. The assumption p>0
then gives q+kappa>0 and p=sqrt(q+kappa). Conversely these four conditions
make the identity true at every x. This works for negative, zero and
positive q without importing a source theorem outside its assumptions.
For all candidates the Gaussian satisfies nu grad m+m grad u=0, so the
stationary Fokker–Planck equation and mass normalization really are
automatic; their omission as hypotheses on the iff's left is harmless.

The production declaration and challenge have the same binders, four
right-hand conjuncts, coefficients, quantifier order, and Euclidean
measure. The displayed note Statement says exactly the HJB equivalence,
not a classification of all possible nonquadratic solutions. All constants
are explicitly determined: mu depends only on p,nu,d; the specified lambda
on nu,d,p. Parameters are universally quantified and no existential
witness is covertly allowed to depend on the test point x.
Nonvacuity is witnessed by d=nu=q=p=1, kappa=0, x0=c=0, lambda=1.
The d=0 case really would falsify the claimed iff: both norms vanish and
lambda=0 works irrespective of p^2=q+kappa. The positive-dimension premise
is therefore mathematical, not artificial weakening.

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
