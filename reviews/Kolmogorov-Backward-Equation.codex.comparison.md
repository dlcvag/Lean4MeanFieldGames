# Fidelity comparison: Kolmogorov backward equation

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

This section was written after inspecting the source and before opening the note,
its Lean declarations, or its challenge. The source is
`literature/books/foundations/Oksendal2003.pdf`, sixth edition, the held 2013
printing, cited by `MR2001996` (`bibliography/mfgv10_nn.bib:11622`; matching DOI).
I read section 8.1, printed pages 141–143, and the standing definitions in
sections 7.1 and 7.3, printed pages 116–117 and 121–127. The theorem pages were
also rendered and visually inspected.

For arbitrary finite dimensions n and m, X is the time-homogeneous Ito diffusion
on R^n solving dX = b(X) dt + sigma(X) dB, with deterministic starting state x
and an m-dimensional Brownian motion. The coefficient functions b and sigma
are globally Lipschitz, as required by Definition 7.1.1 and (7.1.5). The source
uses the natural Brownian filtration and the common strong-solution family
X^x; E^x is expectation under the law started at x. The infinitesimal generator
A is defined pointwise by the limit as h decreases to zero of
(E^x[g(X_h)] - g(x))/h. Its domain consists of those functions for which that
limit exists at every x. For compactly supported C^2 functions it equals the
differential operator L = b dot grad + (1/2) trace(sigma sigma^T Hessian), by
Theorem 7.3.3. Here C_0^2 means compactly supported C^2, not merely vanishing
at infinity (the source explicitly spells this out before Lemma 7.3.2).

In Theorem 8.1.1, f is an arbitrary compactly supported C^2 real-valued
function on R^n. Set u(t,x) = E^x[f(X_t)] for t >= 0. Part (a), together with
(8.1.1), says that for every starting state x and each positive t, the time
derivative exists and equals E^x[Lf(X_t)]; u(t,.) lies in the generator domain
and its generator equals this same time derivative. Also u(0,x)=f(x) for all x.
The formulas extend to a right derivative at t=0 by the generator definition.

Part (b) quantifies over every bounded w in C^(1,2)(R x R^n) satisfying
partial_t w = A(w(t,.)) at every t>0,x, and w(0,x)=f(x) at every x. It concludes
w(t,x)=E^x[f(X_t)] for every nonnegative time and every state. The proof uses
the backward space-time process (s-r,X_r), stopping on spatial balls, Dynkin's
formula and bounded convergence. Thus neither bounded spatial derivatives nor
a globally bounded generator are required. No free constant or alternative
solution is selected by the conclusion.

## Common binder and hypothesis inventory

The table is expanded through the project bundles actually used. A common
parameter row applies to its repeated occurrences in both target signatures
and their definitions. Rows for `hX` apply to each process in a family, not
just to one preferred starting state.
The arbitrary admissible filtration is a generalization of the natural one;
the proof sketch below justifies this use of `plan.md` section 14.

| Binder or hypothesis | Classification | Meaning and source check |
|---|---|---|
| `Ω : Type*` | ruled (plan.md, section 14, The setting) | Underlying probability space; the omitted source completeness convention is checked below. |
| `mΩ : MeasurableSpace Ω` | typing | Sigma algebra on the underlying space. |
| `n : ℕ` | source | State dimension in Definition 7.1.1. The zero-dimensional endpoint is harmless. |
| `m : ℕ` | source | Noise dimension in Definition 7.1.1. The zero-dimensional endpoint is checked below. |
| `b : ℝⁿ → ℝⁿ` | standing | Autonomous drift (7.1.4). |
| `σ : ℝⁿ → (Fin n → Fin m → ℝ)` | standing | Autonomous diffusion matrix (7.1.4). |
| `B : ℝ≥0 → Ω → ℝᵐ` | standing | Driving Brownian motion. |
| `ℱ : Filtration ℝ≥0 mΩ` | ruled (plan.md, section 14, The setting) | Any filtration for which B is Brownian; contains the source's natural filtration case. |
| `P : Measure Ω` | standing | Probability law; normalization follows from the Brownian bundle, rather than a separate instance. |
| `x : ℝⁿ` in the single-process target | source | Arbitrary deterministic starting state. |
| `X : ℝ≥0 → Ω → ℝⁿ` in the single-process target | source | Diffusion started at x. |
| `hX : IsItoDiffusion X b σ 0 x B ℱ P` | standing | Definition 7.1.1 and the solution convention of Theorem 5.2.1, expanded below. |
| `X : ℝⁿ → ℝ≥0 → Ω → ℝⁿ` in the family target | source | The family X^y used in E^y, explicitly described in (7.1.7). |
| `hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P` | standing | Each initial state has the same coefficients, Brownian motion and law. |
| `y : ℝⁿ` quantified in family `hX` | source | Every deterministic starting state, not an almost-everywhere family. |
| `IsItoDiffusion` start-time parameter `s`, instantiated as `0` | standing | All reviewed targets start at time zero. No assumptions on negative or pre-start times enter. |
| `IsItoDiffusion.exists_lipschitz` | source | The exact combined Lipschitz bound (7.1.5), with the Frobenius norm of σ. |
| `D : ℝ` existential in `exists_lipschitz` | source | The coefficient-dependent Lipschitz constant from (7.1.5). No conclusion fixes it independently. |
| `y : ℝⁿ` in `exists_lipschitz` | source | Arbitrary first comparison point. |
| `z : ℝⁿ` in `exists_lipschitz` | source | Arbitrary second comparison point. |
| `IsItoDiffusion.brownian` | standing | A multidimensional Brownian motion relative to ℱ. |
| `IsFilteredPreBrownianMotion.toIsPreBrownianMotion` | standing | Inherited coordinate Brownian law and independence, expanded in the next two rows. |
| `IsPreBrownianMotion.isPreBrownianReal_coord` | standing | Every coordinate has the real Brownian finite-dimensional laws; the initial vector is zero. |
| `i : Fin m` in `isPreBrownianReal_coord` | typing | Coordinate index. |
| `IsPreBrownianMotion.iIndepFun_coord` | standing | Coordinate processes are mutually independent, (2.2.15). |
| `IsFilteredPreBrownianMotion.adapted` | standing | B_t is measurable with respect to the past at t. |
| `IsFilteredPreBrownianMotion.indep_sub` | standing | The entire vector increment is independent of the past, not merely each coordinate separately. |
| `s : ℝ≥0` in `indep_sub` | standing | Arbitrary earlier time. |
| `t : ℝ≥0` in `indep_sub` | standing | Arbitrary later time. |
| `s ≤ t` in `indep_sub` | standing | Forward-increment convention. |
| `IsItoDiffusion.measurable_brownian` | standing | Jointly measurable continuous-version Brownian process. |
| `IsItoDiffusion.ae_continuous_brownian` | standing | The source's continuous-path convention. |
| `IsItoDiffusion.measurable` | standing | Jointly measurable version of the solution from Theorem 5.2.1. |
| `IsItoDiffusion.adapted` | standing | Condition (5.2.4). |
| `IsItoDiffusion.ae_continuousOn` | standing | Continuous solution paths on [0,∞). |
| `IsItoDiffusion.lintegral_sq_lt_top` | standing | Condition (5.2.5), on every finite horizon. |
| `T : ℝ≥0` in `lintegral_sq_lt_top` | standing | Every finite time horizon, including the trivial horizon zero. |
| `IsItoDiffusion.ae_eq` | source | Coordinatewise integrated SDE (7.1.4), including the initial value at t=0. |
| `t : ℝ≥0` in `ae_eq` | source | Every evaluation time. |
| `t ≥ s` in `ae_eq` | source | Time lies after the start; here s=0. |
| `i : Fin n` in `ae_eq` | typing | State coordinate. |

The following table covers the project structures and auxiliary parameters
inside the definitions of the integral and generator, so their premises are
not hidden by the preceding bundle names. These are construction parameters,
not additional assumptions imposed on the theorem's f or w.

| Binder or hypothesis | Classification | Meaning and source check |
|---|---|---|
| `HasGeneratorAt` carrier `E : Type*` | typing | Instantiated as Euclidean R^n in every target. |
| `HasGeneratorAt` process parameter `X` | source | Process started at the given state. |
| `HasGeneratorAt` measure parameter `P` | standing | The same probability law. |
| `HasGeneratorAt` function parameter `f` | source | Test function, or the time slice u(t,.)/w(t,.). |
| `HasGeneratorAt` state parameter `x` | source | Point at which the generator is evaluated. |
| `HasGeneratorAt` value parameter `a : ℝ` | source | Candidate value of the generator limit. |
| `HasGeneratorAt.eventually_integrable` | standing | The expectations defining A must exist for all sufficiently small positive times. |
| `HasGeneratorAt.tendsto` | source | Definition 7.3.1, the quotient limit as t decreases to zero. |
| `t : ℝ≥0` approaching zero in `HasGeneratorAt` | source | Strictly positive approach, so no division-by-zero value is used. |
| `timeVolume` lower endpoint `S : ℝ≥0` | source | Lower integration endpoint in Chapters 3–4. |
| `timeVolume` upper endpoint `T : ℝ≥0` | source | Upper integration endpoint. Targets use S=0≤T. |
| `ElementaryGen` filtration `ℱ` | standing | Coefficients are measurable at the left endpoint. |
| `ElementaryGen` lower endpoint parameter `S` | source | The fixed integration interval starts at S. |
| `ElementaryGen` upper endpoint parameter `T` | source | The fixed integration interval ends at T. |
| `ElementaryGen.a` | source | Left endpoint of a step interval. |
| `ElementaryGen.b` | source | Right endpoint of a step interval. |
| `ElementaryGen.e` | source | Random step coefficient. |
| `ElementaryGen.le_a` | source | S≤a. |
| `ElementaryGen.a_le_b` | source | a≤b. |
| `ElementaryGen.b_le` | source | b≤T. |
| `ElementaryGen.measurable_e` | source | The step coefficient is ℱ_a-measurable. |
| `ElementaryGen.bounded_e` | source | Bounded elementary coefficients used in the approximation construction. |
| `C : ℝ` in `ElementaryGen.bounded_e` | source | Bound depending on the elementary coefficient. |
| `ω : Ω` in `ElementaryGen.bounded_e` | source | The bound is pointwise for each chosen elementary representative. |
| `itoIntegralW` integrator `B : ℝ≥0 → Ω → ℝ` | source | A scalar coordinate of the Brownian motion. |
| `itoIntegralW` integrand `f : ℝ≥0 → Ω → ℝ` | source | Here σ_ij(X_t); it belongs to W by the estimates below. |
| `itoIntegralW` selected limit `X : Ω → ℝ` | source | A version of the limit in probability in (3.3.1). |
| `itoIntegralW` approximation `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` | source | Finite linear combinations of elementary generators approximating the integrand. |
| `itoIntegralW` threshold `ε : ℝ` | source | Arbitrary positive error tolerance for convergence in probability. |
| `0 < ε` in `itoIntegralW` | source | Standard definition of convergence in probability. |
| `itoIntegralW` convergence of the time-integrated squared error | source | Approximation in the W construction of Section 3.3. |
| `itoIntegralW` convergence in measure of elementary integrals | source | Definition of the stochastic integral in (3.3.1). |

## Definition checks, separately by issue

- **Bodies — PASS.** `HasGeneratorAt` uses the actual expectation difference
  quotient and a strictly positive approach to zero. `diffusionOperator` is
  exactly the drift term plus one half of the sum of sigma-sigma-transpose
  contracted with the Hessian. `IsItoDiffusion` contains the global Lipschitz
  coefficient bound and integrated SDE, with no assumed generator or backward
  equation. `timeVolume` is restricted Lebesgue measure on the nonnegative time
  axis; endpoints have zero measure. Elementary integrals are the finite sums
  e(B_b-B_a), and `itoIntegralW` is their limit in probability.
- **Carriers/types — PASS.** States are finite-dimensional Euclidean real
  vectors, matrices have the stated n-by-m dimensions, expectations are real
  Bochner integrals, and times are nonnegative. The generator is a pointwise
  predicate with an explicitly supplied value, not a norm-generator on C_0.
  This matches the source's pointwise domain D_A(x).
- **Independence of representatives — PASS.** The equation and integral
  identities are almost-sure statements for each time. Replacing a random
  variable by an almost-surely equal representative preserves all expectations
  and the generator predicate. A continuous modification preserves the
  diffusion law. No assertion depends on values of Lp representatives on null
  sets; the selected elementary-integral representative enters convergence in
  measure only.
- **Characterization — PASS in these targets.** The Lipschitz hypotheses
  imply continuous coefficients and linear growth. Their compositions with
  measurable adapted X are measurable and adapted, and continuous paths on a
  finite horizon give integrable drift and square-integrable-in-time diffusion
  coefficients almost surely. The stated second moment condition also gives
  the usual expected square integral bounds. Therefore the SDE field cannot
  be satisfied by a divergent Bochner drift or by the zero fallback of an
  undefined stochastic integral. Conversely, source strong solutions have
  all the bundle fields. `HasGeneratorAt` characterizes the generator value;
  it does not merely impose a consequence compatible with the intended value.
- **Arbitrary choices and junk values — PASS in these targets.**
  `itoIntegralW` uses `Classical.choose` and has a zero fallback in general;
  existence of approximating elementary processes and uniqueness in
  probability remove that ambiguity for these Brownian integrands. A choice
  can change only a null-set representative. The finite-dimensional C²
  assumptions justify both Fréchet derivatives in `diffusionOperator`.
  Where the uniqueness target uses `deriv`, its explicit differentiability
  premise justifies that value; no zero derivative fallback supplies the PDE. The generator limit
  excludes t=0, so division by zero is not involved.

## Common generalization, non-vacuity and traps

The source also imposes completeness of all probability spaces on printed
p. 8; I checked that standing convention in a follow-up source read. These
targets do not impose `IsCompleteMeasure P`. This is a valid measure-space
generalization under `plan.md` section 14. Completing the measure and
filtration preserves Brownian finite-dimensional laws and independence,
the given measurable X and B, and all their expectations. Conversely the
proofs here use only equality almost surely, convergence in measure and
integrals of the already measurable compositions f(X_t) or w(t,X_t); none
asks a selected stochastic-integral representative to be measurable for the
uncompleted sigma algebra. Elementary-integral L² representatives are
a.e. measurable, and a limit in measure of them is a.e. measurable too
(Mathlib `MeasureTheory.TendstoInMeasure.aestronglyMeasurable` in
`Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean`). Thus a null-set
choice cannot change any displayed integral. The source's completed-space
argument transfers back unchanged; this does not assert raw measurability
of every `Classical.choose` representative.

The use of an arbitrary Brownian filtration is sound under `plan.md` section
14: Picard iteration for globally Lipschitz coefficients gives a strong
solution driven by B; the Itô isometry and Gronwall estimate yield pathwise
uniqueness in the displayed square-integrable class. Thus any process in the
bundle agrees with that strong solution, and has the source diffusion law.
Dynkin's formula and the Markov semigroup calculation depend on that law, not
on choosing the natural filtration as the ambient filtration. The extra
joint-measurability requirements describe the source's continuous versions
and do not exclude any diffusion in the source.

The premises have standard nontrivial examples: on Wiener space, n=m=1,
b=0, sigma=1 and X^y_t=y+B_t satisfy the bundle; a smooth compactly supported
bump gives an admissible test function for the first note. Alternatively,
b=sigma=0 gives X^y_t=y on the same Brownian space. These are mathematical
witnesses, not a claim that a new Lean witness was compiled in this audit.

The zero-dimensional endpoint does not admit a zero measure: even for an
empty set of coordinate indices, `iIndepFun_coord` implies P(univ)=1. This was
checked in Mathlib's `ProbabilityTheory.iIndepFun.isProbabilityMeasure`,
`Mathlib/Probability/Independence/Basic.lean:789`, where the proof uses the
empty finite intersection. With m=0 the equation is an ODE; with n=0 it is an
equation on a point and both formulas reduce to constant functions.

There is no restricted-domain support trap: compact support is taken on all
of R^n, exactly as C_0² in the source. There is no L∞ duality or L¹ weak
compactness claim, no infinite-dimensional target without its needed
structure, and no exponent endpoint has been omitted. The hypotheses have
ordinary mathematical readings despite the implementation of stochastic
integration through elementary-process limits.

## Mechanical warnings and scope of verification

`mfg.py coherence` was run read-only on this worktree and reported 1839 notes
and 0 problems, with an informational count of 441 upstream declarations
without notes. It printed no statement-specific warning for these targets,
in particular no argument-free Prop in their closures. Direct inspection
also found no hypothesis naming an unproved theorem in disguise.

The named production solution modules are not present in this checkout.
The requested declarations are currently the target statements in the
challenge modules, with `sorry` proofs, as the notes' generated status says.
This audit checks their mathematical fidelity; it does not certify proofs or
claim a challenge has been solved. No build, audit recording, approval, or
git write was performed.

## Target-specific binders

| Binder or hypothesis | Classification | Meaning and source check |
|---|---|---|
| `f : ℝⁿ → ℝ` in both targets | source | The arbitrary terminal test function of (8.1.1) and Theorem 8.1.1(a). |
| `hf : ContDiff ℝ 2 f` in both targets | source | C² regularity. |
| `hfc : HasCompactSupport f` in both targets | source | Compact support on all of R^n, exactly the source's C_0². |
| `t : ℝ≥0` in the derivative target | source | Arbitrary nonnegative time; the endpoint derivative is justified below. |
| `u : ℝ≥0 → ℝⁿ → ℝ` in the family target | source | u of (8.1.2), supplied as a function rather than selected as a witness. |
| `hu : ∀ t y, u t y = ∫ ω, f (X y t ω) ∂P` | source | Exact definition (8.1.2), with no freedom to choose another function. |
| `t : ℝ≥0` quantified in `hu` | source | Every nonnegative time. |
| `y : ℝⁿ` quantified in `hu` | source | Every initial state. |
| `x : ℝⁿ` quantified in `∀ x, u 0 x = f x` | source | Initial condition at every state, not almost everywhere. |
| `t : ℝ≥0` quantified in the derivative/generator conclusion | source | Every time, with the right derivative at zero. |
| `x : ℝⁿ` quantified in that conclusion | source | Every state, giving membership of the full pointwise generator domain. |
| `s : ℝ` in the derivative expression | typing | Real variable needed by `HasDerivWithinAt`; `s.toNNReal` agrees with s on the specified half-line. |
| `ω : Ω` in expectations | typing | Bound integration variable, not an extra hypothesis. |

## Source against note, then note against Lean

Verdict: PASS

The note reproduces (8.1.1), (8.1.2), the generator-domain conclusion of
Theorem 8.1.1(a), and the initial condition, and explicitly assigns uniqueness
to a different note. Its one strengthened time endpoint, t=0, is stated as a
right derivative and is justified by the same Dynkin calculation. It does
not claim joint C² regularity of u, which the source does not establish under
merely Lipschitz coefficients. The common expectation E^x[Lf(X_t)] appearing
on both sides of the backward equation is additional information already
given by (8.1.1), not a restriction on u.

`Challenges/AnalysisBase/Stochastic/KolmogorovBackward.lean:35` is the
single-start derivative assertion; line 51 is the family statement. The
second target explicitly contains both `HasDerivWithinAt` and
`HasGeneratorAt` with the same value, and includes the initial condition.
Thus it does not replace the backward equation by a lemma about E[Lf] alone.
The two targets match the two numbered parts of the note. All universal
states and times are retained. The value outside the nonnegative time axis
introduced by `toNNReal` cannot affect a derivative within that axis.

An independent proof check is short. Since f is C² with compact support, Lf
is continuous with compact support and hence bounded. Joint measurability
and path continuity of X give continuous t↦E[Lf(X_t)] by dominated
convergence. Dynkin's formula and Fubini yield
E[f(X_t)]=f(x)+∫_0^t E[Lf(X_r)]dr. The fundamental theorem of calculus
gives the asserted derivative, including the right derivative at zero.
For the family, the Markov property gives
E^x[u(t,X_h)]=E^x[f(X_(t+h))]=u(t+h,x). Subtract u(t,x), divide by h>0
and pass to zero. This is precisely `HasGeneratorAt`, whose eventual
integrability follows from boundedness and measurability of u(t,.). Those
properties follow from the Feller/strong-solution construction for globally
Lipschitz coefficients and bounded continuous f; an arbitrarily represented
family has the same expectations at every starting state by pathwise
uniqueness. At t=0 the same argument gives the usual generator formula.

There are no existential conclusion constants. Every derivative and generator
value depends only on the diffusion law, b, sigma, f, x and the indicated t.
Although u is universally supplied, `hu` fixes it pointwise; it is not an
unconstrained witness that could make the claim weak. No invalid integral
can vanish by convention: both f and Lf are bounded measurable, P is a
probability measure, and u(t,.) is bounded measurable.

## Form check

The requested `mfg.py audit-form` check was run from this worktree using
the specified tools. It reported: "the form is right (PASS)."
