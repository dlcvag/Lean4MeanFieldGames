# Fidelity audit: Periodic second-order HJB comparison

Auditor: codex. Scope: the requested note, production theorem, and independent challenge.
No other system's comparison was read.

## Source premises and quantifiers (recorded before opening Lean or challenge)

Source: bibliography key `GPV`, Gomes, Pimentel and Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016),
`literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 3, section 3.1,
Proposition 3.1, printed p. 19. The worktree lacks `literature/`; the shared
repository copy was read. The proposition page was also rendered and inspected.
Citation discovery in the notes exposed their source/restriction paragraphs;
this reconstruction precedes reading their complete Statements or any Lean.

The preface (printed p. 3) works with classical, sufficiently regular solutions.
Chapter 1 (printed p. 9) defines the standard torus as R^d/Z^d and fixes a
nonnegative diffusion coefficient epsilon. Chapter 3, equation (3.1), retains
epsilon; Proposition 3.1 is **not** restricted to diffusion coefficient one.
For any spatial dimension d, positive finite time horizon T, and common
Hamiltonian H(x,p), take any real-valued classical supersolution u and
subsolution v on the torus times [0,T]. The hypotheses are pointwise:

- for every x and every 0 <= t < T,
  -u_t + H(x,Du) - epsilon Delta u >= 0;
- for every x and every 0 <= t < T,
  -v_t + H(x,Dv) - epsilon Delta v <= 0;
- for every x, u(x,T) >= v(x,T).

The conclusion is u(x,t) >= v(x,t) for every x and 0 <= t < T;
the terminal inequality is already assumed. The source does not require a
second time derivative or global extensions outside the closed time cylinder.
Classical C^1 time and C^2 space regularity suffices for the argument. It does
not impose convexity or monotonicity of H in this proposition; both functions
use the same Hamiltonian and its gradient arguments coincide at an extremum.
No estimate constant or existential witness occurs in the conclusion.

The printed proof uses u + delta/t. This is undefined at t=0, and its text
also minimizes on a half-open interval while discussing a terminal minimum.
These proof-text defects do not invalidate the stated comparison principle:
u + delta(T-t), minimized against v on the compact closed cylinder, gives a
smooth strict supersolution. At a negative minimum not at T, the spatial
Laplacian of the difference is nonnegative and the right time derivative is
nonnegative (zero at an interior time); the strict residual is therefore
nonpositive, a contradiction. Let delta decrease to zero.

For comparison, the formal subsolution should correspond to source v, and
the formal supersolution to source u. The orientation is terminal order
propagating backwards in time, with the negative time derivative in the PDE.

## Binder and hypothesis classification

Every top-level binder and nested hypothesis binder is listed below. The
shared definition binders are listed once per definition, applying to every
occurrence. There are no project bundle fields to omit.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | source | Spatial dimension; the harmless zero-dimensional case is checked below. |
| `T : ℝ` | standing | Finite terminal time of the source cylinder. |
| `ν : ℝ` | standing | Source diffusion parameter epsilon, renamed. |
| `hT : 0 < T` | standing | Nondegenerate forward time interval ending at terminal time T. |
| `hν : 0 ≤ ν` | standing | Chapter 1 fixes epsilon >= 0; Chapter 3 retains it. |
| `H : ℝ → ℝ^d → ℝ^d → ℝ` | ruled (plan.md section 14, The setting) | Concrete HJB generalization to time dependence and arbitrary coefficient functions; proof below. |
| `u₁ : ℝ → ℝ^d → ℝ` | source | First classical unknown, represented as a periodic Euclidean lift; global regularity restriction classified below. |
| `u₂ : ℝ → ℝ^d → ℝ` | source | Second classical unknown, with the same representation. |
| `hu₁_per` | standing | The first function is defined on the standard torus, expressed by integer periodicity on the cylinder. |
| `t` inside `hu₁_per` | source | Every time in the source cylinder. |
| `t ∈ Icc 0 T` inside `hu₁_per` | source | The closed cylinder includes both time endpoints. |
| `hu₂_per` | standing | The second function has the same torus convention. |
| `t` inside `hu₂_per` | source | Every time in the source cylinder. |
| `t ∈ Icc 0 T` inside `hu₂_per` | source | The same closed interval. |
| `hu₁_reg : ContDiff ℝ 2 (Function.uncurry u₁)` | ruled (plan.md section 7, Restricted statements and project lemmas) | Explicitly disclosed global joint C^2 restriction in Statement and Fidelity. |
| `hu₂_reg : ContDiff ℝ 2 (Function.uncurry u₂)` | ruled (plan.md section 7, Restricted statements and project lemmas) | The identical disclosed restriction for the second unknown. |
| `hsub` | ruled (plan.md section 14, The setting) | Residual-order form generalizing the printed sub/supersolution signs; independent maximum proof below. |
| `t` inside `hsub` | source | Every time in the PDE cylinder. |
| `t ∈ Ico 0 T` inside `hsub` | source | Exactly [0,T) in source equations (3.3)-(3.4). |
| `x` inside `hsub` | source | Every spatial point. |
| `hT_le` | source | Terminal order, with u1=source v and u2=source u. |
| `x` inside `hT_le` | source | Every spatial point at terminal time. |
| Conclusion binder `t : ℝ` | source | Every evaluation time. |
| Conclusion premise `t ∈ Icc 0 T` | source | Source interior conclusion together with the already assumed terminal relation. |
| Conclusion binder `x : ℝ^d` | source | Every spatial representative. |
| `IsPeriodic`: implicit `d` | typing | The already fixed spatial dimension. |
| `IsPeriodic`: implicit codomain `E` | typing | Instantiated with real scalars; no arbitrary Banach-space theorem is asserted. |
| `IsPeriodic`: argument `f` | typing | The spatial slice supplied by either periodicity hypothesis. |
| `IsPeriodic`: quantified `k : Fin d → ℤ` | standing | Every integer-lattice translation, in each use of periodicity. |
| `IsPeriodic`: quantified `x : ℝ^d` | standing | Every representative, in each use of periodicity. |
| `partialDeriv`: implicit `d` | typing | Coordinate dimension, instantiated with the theorem dimension. |
| `partialDeriv`: `i : Fin d` | typing | Coordinate index of the standard basis. |
| `partialDeriv`: `f : ℝ^d → ℝ` | typing | Scalar function being differentiated. |
| `partialDeriv`: `x : ℝ^d` | typing | Evaluation point. |
| `spatialGrad`: implicit `d` | typing | The same Euclidean dimension. |
| `spatialGrad`: argument `u : ℝ^d → ℝ` | typing | Spatial slice being differentiated. |
| `spatialGrad`: `x : ℝ^d` | typing | Evaluation point. |
| `spatialGrad`: lambda coordinate `i : Fin d` | typing | Assembles every coordinate derivative into the gradient. |
| `spatialLaplacian`: implicit `d` | typing | The same Euclidean dimension. |
| `spatialLaplacian`: argument `u : ℝ^d → ℝ` | typing | Spatial slice being differentiated twice. |
| `spatialLaplacian`: `x : ℝ^d` | typing | Evaluation point. |
| `spatialLaplacian`: summed `i : Fin d` | typing | Sum of every diagonal second derivative. |
| Lambda time `s` in each `deriv (fun s => uₖ s x)` | typing | Dummy variable defining the time slice; evaluated at the universally quantified t. |

## Source against note; note against Lean

The note's mathematical Statement agrees with
`lean/MFG/Uniqueness/TimeDependentComparison.lean:231` and
`Challenges/MFG/Uniqueness/TimeDependentComparison.lean:64`. It correctly
uses residual order, periodicity on [0,T], global joint C^2, the PDE on
[0,T), and terminal order, concluding order everywhere on the closed cylinder.
The sub/supersolution orientation is exactly u1=source v and u2=source u.
The generated signature's final binder formatting changes no quantifier.

There is a factual editorial error in the Fidelity paragraph: it says the
source has nu=1. The inspected source has epsilon multiplying Delta in both
(3.3) and (3.4), under epsilon>=0. A concrete counterexample to that description
of the source's scope is epsilon=2, H=0, v=-1 and u=0: this is already an
instance of the printed proposition. Replace “from autonomous H(x,p) and
nu=1” with “from autonomous H(x,p)”; nonnegative viscosity is already in GPV.
This correction does not change any mathematical assumption, admitted data,
or conclusion of the note or Lean theorem. It is recorded as a nonblocking
citation-description correction, rather than a counterexample to the audited
statement. The time-dependent and residual-order extensions are justified
independently below.

## Definitions, hidden assumptions, and junk values

The statement closure uses `IsPeriodic` and `partialDeriv` from
`lean/AnalysisBase/Spec/Domains/Torus.lean:27` and
`lean/AnalysisBase/Spec/Domains/Torus.lean:31`, and `spatialLaplacian` and
`spatialGrad` from `lean/MFG/Spec/Uniqueness/Basic.lean:48` and
`lean/MFG/Spec/Uniqueness/Basic.lean:54`. No project-defined structure or
bundle occurs in these two theorem signatures. In particular, neither
`SmoothPeriodic` nor `C1PeriodicTest` is an assumed bundle here; importing a
file containing them does not add their fields as hypotheses. The link label
“Smooth-Periodic-Function” does not secretly impose C-infinity regularity:
the actual predicate used is the unbundled `IsPeriodic`.

Separate checks of the definitions as used here:

| Definition | Body | Carrier/type | Independence of representatives | Characterizes intended object | Arbitrary choice/fallback |
|---|---|---|---|---|---|
| `IsPeriodic` | PASS: equality under every integer translate | PASS: scalar Euclidean lifts | PASS: precisely invariance under the equivalence relation for R^d/Z^d | PASS: both necessary and sufficient for descending as a function to the torus | PASS: no selected representative or choice |
| `partialDeriv` | PASS: Frechet differential applied to coordinate unit vector | PASS: real finite-dimensional calculus | PASS: differentiating the translation identity gives identical derivatives on translated representatives | PASS on the stated smooth class: the ordinary coordinate derivative | PASS here: C^2 excludes the nondifferentiable zero fallback |
| `spatialGrad` | PASS: vector of coordinate derivatives | PASS: EuclideanSpace with its l2 geometry, not a dual-space identification for an arbitrary norm | PASS: coordinate derivatives inherit periodicity | PASS: the Euclidean gradient | PASS: `WithLp.toLp 2` is a deterministic type equivalence, not `Classical.choose` |
| `spatialLaplacian` | PASS: sum of repeated same-coordinate partial derivatives | PASS: real trace of the Hessian | PASS: second derivatives inherit periodicity | PASS: positive-sign classical Laplacian Delta, with minus viscosity times Delta in the PDE | PASS here: C^2 gives differentiability of the first derivative functions |

These checks concern the definitions under the theorem hypotheses, not a
claim that totalized derivatives characterize classical derivatives on all
functions. Global joint C^2 restricts to C^2 spatial slices and C^1 time slices.
The spatial Frechet derivative is C^1, so its coordinate evaluations can be
differentiated again. Thus neither the inner nor the outer `fderiv`, nor
`deriv` in time, uses a junk zero. No integral occurs. There is no division in
the target. The proof's delta = epsilon / (2(T+1)) has strictly positive
denominator because hT gives T > 0. No representative chosen by a torus
section enters the target or its second-order proof.

## Independent proof of the generalized comparison

Write L_H u = -u_t - nu Delta u + H(t,x,Du). Suppose L_H u1 <= L_H u2,
with terminal order, and u1-u2 is positive somewhere. Choose a small delta > 0
so w = u1-u2-delta(T-t) remains positive there. Continuity and integer
periodicity give a positive global maximum on [0,T] times a compact unit
cell; periodicity transfers the maximum to all spatial representatives.
Terminal order forces the maximizing time t0 < T. At the maximum,
D u1 = D u2 and Delta(u1-u2) <= 0. The right time slope is nonpositive,
including when t0=0, so (u1-u2)_t + delta <= 0. Consequently
L_H u1-L_H u2 >= delta > 0, contradicting the hypothesis.

This proves the generalized statement without continuity, convexity,
periodicity, or any momentum derivative of H: its two values cancel at the
same (t0,x0,p0). This is why allowing arbitrary H on the Euclidean lift does
not introduce an unspoken periodicity assumption. The argument also needs
only the inequality between residuals, not separate signs relative to zero.
The concrete generality serves the value-function uniqueness step in the
periodic MFG system, as identified in the note, and falls under plan.md
section 14. For uniqueness, equal equations with the same V give this
residual order in both directions; antisymmetry yields the claimed equality.
Equivalently the common forcing is absorbed into H(t,x,p)-V(t,x).

The source's equation sign, the direction of comparison, and the terminal
rather than initial data are all preserved. The endpoint t=0 is part of the
PDE hypothesis; t=T needs only the terminal condition. Viscosity zero remains
included and the same proof works. Dimension zero gives a one-point spatial
space, empty Laplacian sum and unique empty gradient, so the proof becomes
the corresponding one-variable terminal comparison, with no contradiction.
T=0 would give the terminal assertion alone; T>0 is the ordinary nondegenerate
source-cylinder convention, not loss of a PDE estimate endpoint.

## Scope, regularity restriction, and readability

The Statement explicitly names C^2 on all of real time times R^d, and Fidelity
explicitly says that this is less than the source's classical parabolic
regularity. This meets the restricted-case ruling in plan.md section 7:
the restriction is in the Statement (it need not also appear in the title).
It is not full coverage of GPV's comparison principle or of all classical
parabolic solutions, and is not a viscosity-solution theorem.

The note's example showing the genuine regularity loss is correct. With
T=nu=1 and H=0, sum over n>=1 of
n^(-4) exp(-4 pi^2 n^2 (1-t)) cos(2 pi n x) has uniformly convergent value,
time-derivative and second spatial-derivative series on the closed cylinder,
since the differentiated coefficients are O(n^(-2)). It solves
-u_t-Delta u=0. At x=0, its second time derivative for t<1 is
16 pi^4 times the sum of exp(-4 pi^2 n^2 (1-t)), which diverges as t increases
to 1. It cannot have a joint C^2 extension. This is a counterexample to
identifying the restricted class with the source's whole classical class,
not a counterexample to either theorem; the notes acknowledge this distinction.

All hypotheses have standard mathematical readings. Finite-dimensional
Euclidean spaces, natural dimension, real time, periodicity, classical
derivatives and terminal values serve the stated PDE application. There is
no abstract normed-ring generality and no conclusion smuggled in as a premise.
The targets give actual pointwise comparison/equality on the whole closed
cylinder rather than an auxiliary energy identity or equality of only a
gradient. They assert nothing about values at times outside that cylinder.

No numerical bound, existential constant, solution existence, or witness is
claimed in either conclusion. The pointwise conclusion holds for every
choice of the listed data satisfying the premises. Proof-only delta and the
maximizer may depend on the candidate violation, functions and horizon;
there is no source demand for their uniform dependence. The same H and, for
uniqueness, the same V are fixed before both solutions and all evaluation
points, so the forcing cannot vary with the solution index.

## Vacuity and known traps

For every dimension, T=1, nu=0, H=0 and u1=u2=0 satisfy all assumptions
(and V=0 for uniqueness). For comparison there are strictly ordered examples:
u1=-1 and u2=0. The class is also spatially nontrivial: in dimension one,
nu=T=1 and H=V=0, taking both functions equal to
exp(4 pi^2 t) cos(2 pi x) gives a globally smooth periodic solution of
-u_t-Delta u=0. These explicit mathematical witnesses exclude vacuity;
no new Lean witness file was created under the two-file edit restriction.

None of the section 7 traps involving compact support in a restricted
measure, L-infinity duality, weak compactness of L1, or unspecified
vector-valued Banach geometry is present. The target is scalar-valued;
the gradient space is explicitly finite-dimensional Euclidean space.
No hidden proposition with no arguments was found in the definitions above.

## Mechanical checks and limits

`mfg.py coherence` completed with exit status 0:
`coherence: 1078 notes, 0 problems`. It printed no statement-specific warning,
in particular no argument-free Prop warning. Its one informational notice
said 426 upstream declarations across the project have no note yet; that
project-wide inventory notice is not an extra premise or a finding on these
two statements. Direct inspection of the local statement definitions above
also found no fixed theorem disguised as a proposition assumption.

The local GPV PDF SHA-256 is
`fdfa8cb3064de5942af3262db40b466c7c8ed1515c4c8c7acc75b9d6cccbe1e9`,
matching `paper_registry/GomesPimentelVoskanyan2016.toml`.
Production and challenge signatures were compared directly as text and are
identical for the target. `Challenges/MFG/Uniqueness/TimeDependentComparison.json`
includes the target with the correct solution module. The challenge imports
Mathlib and Spec modules, not the solution. No build, kernel replay, or audit
recording command was run; this is a fidelity audit, not a fresh proof check.
The existing coherence result is supplemented by the direct signature and
definition inspection, not used as proof of mathematical fidelity.

The source proof's delta/t and half-open minimum issues are already discussed
in the comparison note and production module, but not in
`paper_registry/misprints/GomesPimentelVoskanyan2016.md`. They should be added
to that list separately. No source theorem premise is changed by using the
linear barrier. Under the requested edit scope, that registry was left alone.

## Verdict

Verdict: PASS

The mathematical statement, its fully explicit restricted regularity class,
and the Lean contract agree. Every hypothesis is sourced, a source convention,
a typing parameter, or a justified generalization/restriction under the cited
ruling. The independent maximum argument verifies the generalized statement,
including boundary times and zero viscosity; no vacuity, hidden hypothesis,
or junk-value dependence was found. This pass covers the stated global C^2
result, not the full classical-parabolic or viscosity-solution result.
The incorrect “nu=1 in the source” description should be corrected as specified above.

Form validation: `mfg.py audit-form` accepted this comparison with PASS.
