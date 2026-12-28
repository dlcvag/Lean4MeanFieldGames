# Fidelity comparison: Ito-Diffusion-Resolvent-Generator

Auditor: codex. Date: 2026-12-19.

## Source reconstruction, written before opening the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, printed pp. 116–117,
124 and 143–145: Definition 7.1.1, convention (7.1.7), Definition 7.3.1,
Definition 8.1.2, Lemma 8.1.3 and Theorem 8.1.5. I extracted these passages
and visually inspected printed pp. 143–144 before reading the audited note
or Lean. The local PDF is supplied by the main checkout's literature folder.

Fix arbitrary deterministic globally Lipschitz b:R^n->R^n and
sigma:R^n->R^(n*m), and the continuous adapted strong solution X^x of
dX=b(X)dt+sigma(X)dB, for every starting point x. Brownian motion has
dimension m, starts at zero, and lives on a probability space; the natural
Brownian filtration is the standing convention. E^x is expectation for
the law of X^x. Neither ellipticity nor invertibility of sigma is assumed.

For every alpha>0 and every g in C_b(R^n), R_alpha g is the expected
discounted time integral, equivalently the time integral of the discounted
expectation. Lemma 8.1.3 concludes boundedness and continuity on all R^n.
Theorem 8.1.5(a) quantifies over every compactly supported C^2 real-valued
f, every alpha>0 and every x, and says R_alpha(alpha*f-Af)(x)=f(x).
Theorem 8.1.5(b) quantifies over every g in C_b, every alpha>0 and every x,
and says R_alpha g belongs to D_A and A(R_alpha g)(x)=alpha*R_alpha g(x)-g(x).
Here D_A is the pointwise right-generator domain: for all x the limit as
t decreases to zero of (E^x[f(X_t)]-f(x))/t exists. It is not a uniform
operator-domain limit. For C_c^2 tests, A agrees with the differential
operator b dot grad + (1/2)trace(sigma*sigma^T Hessian).

No additional regularity of R_alpha g, compact support of g, uniform bound
on b or sigma, or separate solution of a resolvent PDE is assumed. The
bound ||R_alpha g||_infinity <= ||g||_infinity/alpha follows from the same
absolute-integrability estimate; it is uniform in x and may depend on g
and alpha only. The identities have no existential constants or adjustable
witnesses. Smooth-test compact support makes Af bounded since b,sigma are
continuous and derivatives of f vanish outside its compact support.

## Verdict and source verification

Verdict: PASS

The three challenge targets retain bounded continuity, the full left-inverse
identity on C_c^2, and the pointwise generator-domain/right-inverse identity
on C_b. No resolvent identity is hidden in `IsItoDiffusion`. Its analytic
conditions are the source's globally Lipschitz SDE assumptions and solution
conditions; they also prevent all integral fallbacks in these targets.

The source key `MR2001996` resolves in `bibliography/mfgv10_nn.bib`. The
registered PDF has SHA-256
`5119a3959f32885edb005f6b8f4cd45ae7f9acddb59c48a714cc1ea5345ec2b6`, matching
`paper_registry/Oksendal2003.toml`. The cited lemma/theorem numbers and
printed pp. 143–144 match the PDF. Definition 7.3.1 on p. 124 confirms that
the generator uses a right limit at each point, not uniform convergence.
Theorem 5.2.1, pp. 70–71, supplies adaptedness, path continuity and the
finite expected time integral of the squared solution; these conditions
are explicitly referred to by Definition 7.1.1. No source misprint is being
silently repaired here.

In the subsequent dependency pass I also checked the standing conventions
on printed pp. 8 and 25: the source takes complete probability spaces and
adjoins all null sets to the natural Brownian filtration. The general
filtration/general-measure proof below addresses their absence as literal
Lean assumptions, rather than treating them as absent from the source.

## Source against note, then note against Lean

The note's three numbered statements correspond respectively to Lemma
8.1.3 and the two parts of Theorem 8.1.5. Its explicit bound M/alpha is the
direct quantitative form of the source's boundedness conclusion. Replacing
Af by `diffusionOperator b sigma f` is justified for C_c^2 tests by Theorem
7.3.3; it does not replace the generator of the less regular R_alpha g by
an unjustified classical differential expression. Part 3 uses the genuine
right-generator predicate instead. A common Brownian probability space for
the processes X^y agrees with the source's convention (7.1.7).

I read the actual challenge, including all three signatures:
`Challenges/AnalysisBase/Stochastic/DiffusionResolvent.lean:30`,
`:43` and `:56`. The generated note displays only the first target; that
display is not evidence that the other two have been lost. The JSON names
all three. The proposed production solution module is absent in this tree,
and the targets have `sorry` proofs in the challenge. This PASS certifies
fidelity of the statements only, not implementation or a checked proof.

Part 1 concludes continuity and a bound at every x with the same M.
Part 2 is function equality, hence all starting states at once, with
`ContDiff R 2 f` and global `HasCompactSupport f`. Part 3 takes an arbitrary
x and concludes both fields of `HasGeneratorAt`, with the specified value
alpha*R_alpha g(x)-g(x). Boundedness is existential in its premise, exactly
membership in C_b, and does not become an extra output parameter. None of
the three assumes differentiability, integrability, or a generator limit
of R_alpha g as an input.

## Binder and bundle inventory

Rows marked “common” apply separately to the identical binder in each of
the three declarations. R1, R2 and R3 denote the targets in their order
above. Every project-defined bundle field used by the statements is
expanded below, including the elementary-process bundle inside the SDE
integral. Repeated state/time variables in those definitions are specified
with their ranges; they do not carry additional hidden hypotheses.

| Binder or hypothesis | Classification | Meaning and source |
| --- | --- | --- |
| Common `Omega : Type*` | standing | Arbitrary sample space carrying Brownian motion. |
| Common `mOmega : MeasurableSpace Omega` | ruled (plan.md, section 14) | Ambient sigma algebra, with completeness dispensable as justified below. |
| Common `n : Nat` | source | Dimension of the Euclidean state space. |
| Common `m : Nat` | source | Dimension of Brownian noise. |
| Common `b` | source | Deterministic time-independent drift R^n -> R^n. |
| Common `sigma` | source | Deterministic n-by-m diffusion coefficient. |
| Common `B` | standing | Brownian noise starting at zero. |
| Common `filtration` | ruled (plan.md, section 14) | General Brownian-compatible filtration; justification below. |
| Common `P` | standing | Probability measure, forced by the nested Brownian independence field. |
| Common `X` | source | Family of solutions started at all y, as in (7.1.7). |
| Common `hX` | source | Every X^y is an Ito diffusion with the fixed b,sigma,B. |
| Common bound `y` in `hX` | source | Universal initial state; not a selected or exceptional state. |
| R1 `g` | source | Arbitrary real reward. |
| R1 `hg : Continuous g` | source | Continuous part of C_b. |
| R1 `M : R` | source | Arbitrary uniform bound for the bounded reward. |
| R1 `hgM` | source | For every state y, abs(g(y)) <= M. |
| R1 bound state `y` in `hgM` | source | Bound holds globally in the state variable. |
| R1 `alpha : R` | source | Discount parameter. |
| R1 `halpha : 0 < alpha` | source | Strictly positive discount. |
| R1 conclusion `x` | source | Bound holds at every starting state. |
| R2 `f` | source | Arbitrary real test function. |
| R2 `hf : ContDiff R 2 f` | source | Twice continuously differentiable. |
| R2 `hfc : HasCompactSupport f` | source | Compact support in the whole Euclidean space, meaning C_0^2 here. |
| R2 `alpha : R` | source | Discount parameter. |
| R2 `halpha : 0 < alpha` | source | Strictly positive discount. |
| R2 bound `y` in reward `alpha*f(y)-L f(y)` | source | Evaluation variable in the function identity. |
| R3 `g` | source | Arbitrary real reward. |
| R3 `hg : Continuous g` | source | Continuous part of C_b. |
| R3 `hgb` | source | Existence of a global finite real bound for abs(g). |
| R3 existential `M` in `hgb` | source | May depend on g, but not on the state y. |
| R3 universal `y` in `hgb` | source | Boundedness on all R^n. |
| R3 `alpha : R` | source | Discount parameter. |
| R3 `halpha : 0 < alpha` | source | Strictly positive discount. |
| R3 `x` | source | Arbitrary starting state for the pointwise generator assertion. |
| `IsItoDiffusion` start time `s=0` | standing | The convention X^x=X^(0,x). |
| `IsItoDiffusion` initial point `x=y` | source | Each family member starts at its own parameter. |
| `IsItoDiffusion.exists_lipschitz` | source | The combined Euclidean/Hilbert–Schmidt Lipschitz estimate (7.1.5). |
| Its existential `D : R` | source | One coefficient Lipschitz constant, independent of states. |
| Its universal state `y` | source | First arbitrary coefficient argument. |
| Its universal state `z` | source | Second arbitrary coefficient argument. |
| `IsItoDiffusion.brownian` | standing | Vector Brownian motion for the filtration. |
| `IsItoDiffusion.measurable_brownian` | standing | Joint measurability of the continuous Brownian version. |
| `IsItoDiffusion.ae_continuous_brownian` | standing | Continuous paths almost surely; source Brownian convention. |
| `IsItoDiffusion.measurable` | standing | Jointly measurable solution version of Theorem 5.2.1. |
| `IsItoDiffusion.adapted` | source | Adaptedness (5.2.4), with filtration generalization as above. |
| `IsItoDiffusion.ae_continuousOn` | source | Continuous solution paths on [0,infinity). |
| `IsItoDiffusion.lintegral_sq_lt_top` | source | Finite expected squared norm integrated in time, (5.2.5), on every finite interval. |
| Its universal `T : NNReal` | source | Every finite time horizon. |
| `IsItoDiffusion.ae_eq` | source | Integrated SDE (7.1.4) in every coordinate. |
| Its universal `t : NNReal` | source | Every finite time. |
| Its hypothesis `t >= s` | source | Time after the start, automatic here when s=0. |
| Its universal `i : Fin n` | typing | Coordinate spelling of vector equality. |
| Its sum index `j : Fin m` | typing | Coordinate spelling of matrix stochastic integration. |
| `IsFilteredPreBrownianMotion.toIsPreBrownianMotion` | standing | Inherited coordinate Brownian laws and coordinate independence. |
| `IsFilteredPreBrownianMotion.adapted` | standing | B_t is measurable in the past filtration at t. |
| `IsFilteredPreBrownianMotion.indep_sub` | ruled (plan.md, section 14) | Vector increment independence from the chosen filtration's past; proof below. |
| Its universal `s : NNReal` | standing | Earlier increment time. |
| Its universal `t : NNReal` | standing | Later increment time. |
| Its hypothesis `s <= t` | standing | Chronological order of the increment. |
| `IsPreBrownianMotion.isPreBrownianReal_coord` | ruled (owner decision ST1 in docs/STOCHASTIC_PLAN.md) | Coordinate characterization of vector Brownian laws. |
| Its universal coordinate `i : Fin m` | typing | Every Brownian coordinate. |
| `IsPreBrownianMotion.iIndepFun_coord` | ruled (owner decision ST1 in docs/STOCHASTIC_PLAN.md) | Independence of entire coordinate processes. |
| Upstream `IsPreBrownianReal.hasLaw` | standing | The source Brownian finite-dimensional Gaussian laws. |
| Its universal finite time set `I` | standing | All finite-dimensional marginal distributions. |
| `HasGeneratorAt` process `X x`, measure `P`, function `R_alpha g`, state `x` | source | The four inputs to the source pointwise generator limit. |
| `HasGeneratorAt` value `a=alpha*R_alpha g(x)-g(x)` | source | Specified output value, not an arbitrary witness. |
| `HasGeneratorAt.eventually_integrable` | standing | Expectations exist for all sufficiently small positive times. |
| `HasGeneratorAt.tendsto` | source | Right difference quotient converges to the specified a. |
| Its time variable `t : NNReal` on `nhdsWithin (0,infinity) 0` | source | t decreases to zero through positive times. |
| `ElementaryGen` parameters `S,T` | source | Endpoints of the stochastic integration interval, here 0 and a finite time. |
| `ElementaryGen.a` | source | Left endpoint of an elementary time interval. |
| `ElementaryGen.b` | source | Right endpoint of an elementary time interval. |
| `ElementaryGen.e` | source | Scalar random step coefficient. |
| `ElementaryGen.le_a` | source | S <= a. |
| `ElementaryGen.a_le_b` | source | a <= b. |
| `ElementaryGen.b_le` | source | b <= T. |
| `ElementaryGen.measurable_e` | source | Coefficient known at the left endpoint. |
| `ElementaryGen.bounded_e` | standing | Bounded elementary generators; truncation recovers all square-integrable step coefficients. |
| Its existential `C` | standing | Bound may depend on the elementary coefficient. |
| Its universal `omega` | standing | Pointwise bound for that coefficient. |
| Integral bound variables `omega`, `t`, `r` | typing | Samples and positive time integration variables, with the displayed measures. |

The remaining imported `Submodule`, linear-map and continuous-linear-map
records are upstream algebraic infrastructure, not project bundles imposing
an additional diffusion hypothesis. `itoIntegralW` is a definition, not an
extra assumed existence axiom: its local existential variables are a limit
random variable and a sequence of finite elementary sums; its universal
epsilon>0 is the usual test for convergence in probability. These data are
chosen inside the integral, never supplied by a theorem caller.

## Generalization and proof sketch

The genuine change of setting is a general probability realization and
any filtration for which B is adapted with increments independent of the
past, rather than only the displayed natural Brownian filtration. This is
the general-measure setting permitted by `plan.md`, section 14, with a
concrete use in the same chapter's SDE/semigroup results. It does not
generalize the state-space calculus beyond Euclidean space. The pending
design entry `docs/SPEC_CHANGES.md:1462` is not treated as an approval.

My justification: Picard iteration for globally Lipschitz b,sigma and
deterministic initial state constructs a solution using only the Brownian
past. Ito isometry and the drift Cauchy–Schwarz estimate give Gronwall
uniqueness among solutions adapted to any larger Brownian-compatible
filtration. Thus each supplied X^x has the same law as the natural-filtration
strong solution. The coupled estimate
E||X_t^x-X_t^y||^2 <= C_t||x-y||^2 follows by the same calculation, with
C_t depending on the Lipschitz coefficients and t, not on x or y. For any
bounded continuous g this implies continuity of E[g(X_t^x)] in x by
convergence in probability and boundedness. Discounted dominated convergence
then proves R1, with the bound M/alpha uniform in x.

For R2 let u(t)=E[f(X_t^x)]. Ito/Dynkin gives
u'(t)=E[Lf(X_t^x)], since f and Lf are bounded for f in C_c^2. Integrating
exp(-alpha*t)(alpha*u(t)-u'(t)) yields u(0)=f(x); the boundary term at
infinity vanishes because u is bounded. This proves the whole function
identity.

For R3 the Markov property gives, for r>=0,
E[R_alpha g(X_r^x)] = exp(alpha*r)*(R_alpha g(x)
- integral_0^r exp(-alpha*s)E[g(X_s^x)]ds).
Continuity of paths at zero and bounded g make the right derivative at zero
alpha*R_alpha g(x)-g(x). R1 supplies boundedness and continuity of R_alpha g,
so all expectations exist and both fields of `HasGeneratorAt` hold.
These proofs use no completeness or right-continuity of the filtration
as an extra premise, and no differentiability of g. The measurability of
the family as a function of its initial state need not be assumed:
the coupling estimate gives the needed measurable transition functions
from uniqueness. Arbitrary versions of X^x have the same integrated law.
If the original sample sigma algebra is incomplete, completing it and
augmenting the filtration preserves Brownian independence, all a.e.
identities and all the displayed integrals. Applying the same argument
there therefore gives the identical numerical resolvent and generator
statements on the original space; no new non-null information is adjoined.

Dimensions zero do not create an exception. With n=0 the state space is a
singleton and the identities reduce to scalar integration, Lf=0. With m=0
the SDE is a deterministic globally Lipschitz ODE; the same proof applies.
`iIndepFun_coord` forces P(Omega)=1 even for an empty coordinate family
(the empty finite intersection is the whole sample space). Thus no
zero-measure countermodel is opened by the zero-dimensional boundary.

## Definitions, junk values, and witnesses

`lean/AnalysisBase/Spec/Stochastic/DiffusionResolvent.lean:22` uses the exact
pathwise integral followed by expectation. Here `hX` supplies its missing
analytic domain conditions: g(X_t^x) is jointly measurable and bounded;
its discounted absolute integral is <= M/alpha. The corresponding issue
for the standalone definition note's broader prose does not infect these
targets. Replacing one path version by a measurable modification cannot
change this value, by Tonelli. The state variable need not be jointly
measurable with the family parameter to establish this for each x.

`lean/AnalysisBase/Spec/Stochastic/Generator.lean:44` includes actual local
integrability as well as a limit. Its right-neighborhood filter is
nontrivial and excludes t=0, so division-by-zero totalization cannot prove
the limit. `diffusionOperator` at line 54 has the correct sigma*sigma^T
contraction and factor 1/2; `ContDiff R 2 f` makes both Frechet derivatives
genuine derivatives, not the zero returned at nondifferentiable functions.
Compact support is global, not relative to a restricted measure. Since the
derivatives vanish off the support, continuous b,sigma cannot make Lf
unbounded on that support.

The nested SDE uses `itoIntegralW` in
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:62`. Its zero branch
and `Classical.choose` require scrutiny even though this is a theorem audit.
The Lipschitz estimate implies linear growth of b,sigma. Together with
joint measurability, adaptedness and the finite expected time integral of
||X||^2, it makes every sigma_ij(X) square-integrable in time and probability,
and hence an admissible W-integrand. Elementary adapted approximations
exist; Ito isometry gives an L2 integral and convergence in probability.
Each elementary coefficient is bounded and measurable at its left endpoint,
and Brownian increments have finite second moments, so its elementary
`toLp`/`integral` definitions do not use their zero fallbacks. For this
domain the existential test in `itoIntegralW` is satisfied and all such
probability limits agree almost surely. Changing its chosen representative
cannot change `IsItoDiffusion.ae_eq`, which is itself an a.e. equality.
The drift is also genuinely integrable on finite time intervals by linear
growth and Cauchy–Schwarz. Merely writing an SDE using junk integrals would
not suffice; these bundle fields supply the missing estimates here.

There is no existential witness in the three conclusions. M in R1 is the
input bound and its conclusion is uniform over x. The M witnessing
boundedness in R3 may depend on g only. The coefficient constant D may
depend on b,sigma, and all auxiliary estimates used in the proof may depend
on those coefficients and the finite horizon; none is silently promoted
to a universal conclusion. The integral representatives are unique a.e.,
not extra choices of a function satisfying the desired identity.

For nonvacuity, take independent standard Brownian coordinates on Wiener
space, their natural filtration, b=sigma=0, and X_t^x=x. All nested fields
hold: the squared time norm is T*||x||^2, and the stochastic zero integrals
vanish a.e. Then R_alpha g=g/alpha and both identities can be checked
directly. Taking sigma equal to the identity and X_t^x=x+B_t gives a
nontrivial stochastic example. These are mathematical witnesses, not a
claim that a new Lean witness was compiled in this audit.

## Readability, traps, and mechanical checks

After expanding the bundles the hypotheses say “a globally Lipschitz Ito
diffusion on a probability space.” There is no spectral gap, ellipticity,
bounded-coefficient assumption, fixed proposition without parameters, or
preassumed inverse theorem. No L-infinity dual identification, vector-valued
duality, or L1 compactness assertion is used. All outputs/integrals here
are real-valued; the stochastic state is explicitly finite-dimensional.
The targets assert the full cited inverse identities, not preliminary
estimates masquerading as them.

With the current export checked first, the read-only `mfg.py coherence`
check reports 1839 notes and 0 problems, with no fixed-Prop warning for
any of these three statements. The generic upstream missing-note summary
is not an assumption warning about these targets. No other comparison was
read. No source, note, Lean file, challenge or record was changed. The
completed comparison is checked with `mfg.py audit-form`; this audit makes
no implementation or kernel-check claim for the unsolved challenge.
