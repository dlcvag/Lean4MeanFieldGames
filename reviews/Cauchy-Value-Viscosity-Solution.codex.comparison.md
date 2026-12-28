# Cauchy value viscosity solution — Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter2-HJ.tex:688–758` and `:816–824`;
viscosity conventions: `literature/books/Tran2021/chapter1-HJ.tex:307–329`.
The state and momentum lie in finite-dimensional real Euclidean space. H is
C2 jointly, convex in momentum at every state, and bounded uniformly
continuous on every cylinder consisting of all states and a bounded momentum
ball. The coercivity is uniformly superlinear: for every arbitrarily large
slope A there is one radius beyond which H(x,p)/|p| exceeds A for all states.
The initial datum is bounded uniformly continuous. L is the full Legendre
transform sup_p(p dot v-H(x,p)). For every x and t>=0 the value is the infimum
over absolutely continuous paths ending at x at t of their action plus the
initial datum at their starting point; velocity is L1. Nonintegrable actions
are positive infinite, not zero. The theorem concludes the Cauchy equation
u_t+H(x,Du)=0 for t>0 together with u(x,0)=u0(x), in the source's continuous
viscosity sense (bounded uniform continuity on each finite time strip in its
original definition). C1 test functions and every positive-time touching point
are universally quantified. Initial continuity, the dynamic programming
principle, and the viscosity inequalities are conclusions to establish, not
extra input assumptions. All constants controlling the hypotheses may depend
on the fixed H, dimension, radius, and initial datum; cylinder constants and
superlinear radii must be uniform in the state variable.

## Verdict and scope

Verdict: PASS

This passes as the expressly restricted theorem about the two interior
viscosity inequalities and the exact time-zero value. It does not pass as full
coverage of Tran's Theorem 2.25. The title says “continuity not included,” the
Statement says exactly which inequalities are proved and explicitly excludes
continuity, and Fidelity states that the source's full theorem remains open.
Those are precisely the three disclosure conditions of `plan.md`, section 7,
“Restricted statements and project lemmas.” The separate source regularity
conclusion cannot be inferred just from the word `IsViscositySolution`.

The bibliography key resolves in `bibliography/mfgv10_nn.bib:16356`, and the
source belongs to the author's version recorded in `paper_registry/Tran2021.toml`.
The appendix citation was also checked directly:
`literature/books/Tran2021/appendix-HJ-problems.tex:522–603` proves the initial
identity and the two tests by DPP. The reconstruction above was written before
reading the note, its production Lean, or its challenge. No other comparison
of this note was consulted.

## Binder and hypothesis table

All three targets share the same hypotheses. The following also expands the
project predicates in their conclusions. There is no project structure with
unlisted fields: `CauchyAdmissible` and each solution predicate are explicit
conjunctions or quantified formulas.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | standing | Real Euclidean dimension; n=0 is an innocuous one-state case. |
| `H : ℝⁿ → ℝⁿ → ℝ` | source | Curried real Hamiltonian, state first and momentum second. |
| `u₀ : ℝⁿ → ℝ` | source | Initial datum, pointwise rather than an almost-everywhere class. |
| `hH_bdd` | source | Boundedness on every whole-state, bounded-momentum cylinder. |
| `R : ℝ` in `hH_bdd` | source | Every cylinder radius. |
| `0 < R` in `hH_bdd` | source | Positive radius, as in the source. |
| `M : ℝ` in `hH_bdd` | source | A bound chosen after H and R, before x and p. |
| `x` in `hH_bdd` | source | Every state, so the bound is uniform in x. |
| `p` in `hH_bdd` | source | Every momentum in the indicated ball. |
| `norm(p) < R` in `hH_bdd` | source | Open momentum ball exactly as printed. |
| `hH_uc` | source | Joint uniform continuity on the same cylinders. |
| `R : ℝ` in `hH_uc` | source | Every cylinder radius. |
| `0 < R` in `hH_uc` | source | Positive-radius premise. |
| `hH_conv` | source | Convexity of the momentum section at every state. |
| `x` in `hH_conv` | source | Every state separately. |
| `hH_sup` | source | Uniform superlinearity, in quantified rather than limit form. |
| `K : ℝ` in `hH_sup` | source | Every requested linear slope. |
| `R : ℝ` in `hH_sup` | source | Threshold chosen before either state or momentum. |
| `x` in `hH_sup` | source | Every state; one threshold works for all x. |
| `p` in `hH_sup` | source | Every sufficiently large momentum. |
| `R ≤ norm(p)` in `hH_sup` | source | Outside the chosen ball; the threshold can always be increased to be positive. |
| `hu₀_bdd` | source | The boundedness component of the source's BUC datum, retained without its continuity component. |
| `M₀ : ℝ` in `hu₀_bdd` | source | One bound independent of the state. |
| `z` in `hu₀_bdd` | source | Every state. |
| `x` in the final `∀ x, cauchyValue ... x 0 = u₀ x` | source | Initial equality for every state, not only almost everywhere. |
| Momentum `p` in `lagrangianOfHamiltonian`'s conjugate (bound variable `x` in `conjugate`) | source | Supremum over the whole momentum space. |
| `E : Type*` in `AnalysisBase.Convex.conjugate` | typing | Instantiated by the already fixed real Euclidean momentum space. |
| `[NormedAddCommGroup E]` in `conjugate` | typing | Canonical Euclidean additive norm structure, not an additional hypothesis. |
| `[NormedSpace ℝ E]` in `conjugate` | typing | Canonical real scalar structure. |
| `f : E → EReal` in `conjugate` | source | The finite-valued section `p ↦ H x p`, embedded into EReal. |
| `p : StrongDual ℝ E` in `conjugate` | source | Here `innerSL ℝ v`, the pairing with the velocity v. |
| Velocity `v` in `lagrangianOfHamiltonian H x v` | source | Arbitrary velocity dual to momentum. |
| `L` supplied to `CauchyAdmissible`, `cauchyAction`, and `cauchyValue` | source | Fixed to the Legendre transform of H, not an arbitrary unrelated Lagrangian. |
| `x` in `cauchyValue` | source | Every terminal state. |
| `t` in `cauchyValue` | source | Every nonnegative time in the statement; the PDE uses t>0 and the initial clause t=0. |
| `ω : ℝ → ℝⁿ` in the infimum | source | Velocity of an arbitrary absolutely continuous endpoint-constrained path. |
| `CauchyAdmissible`: `IntervalIntegrable ω volume 0 t` | source | The source L1 velocity requirement. |
| `CauchyAdmissible`: interval integrability of `L(path,ω)` | standing | Keeps precisely the finite-action competitors; positive-infinite actions cannot lower an already finite infimum. |
| `r : ℝ` in the value's set | typing | Variable of the comprehension of attainable real actions. |
| `r = cauchyAction ...` in the value's set | typing | Identifies r with the action of this competitor. |
| Evaluation time `s` in `path x t ω s` | source | The path at each time, reconstructed by the fundamental theorem of calculus from its endpoint. |
| Integration variable `σ` in `path` | typing | Dummy variable in the interval integral from t to s. |
| `φ : ℝ × ℝⁿ → ℝ` in each viscosity test | source | Arbitrary test function, with time placed first. |
| `ContDiff ℝ 1 φ` | source | C1 testing; global extension does not restrict local tests at positive time. |
| `t₀ : ℝ` in each viscosity test | source | Every test time. |
| `t₀ ∈ Ioi 0` | source | Positive time, the open PDE domain. |
| `x₀ : ℝⁿ` in each viscosity test | source | Every spatial touching point. |
| `IsLocalMaxOn (u-φ) ((Ioi 0) ×ˢ univ) (t₀,x₀)` | source | The subsolution touching premise; strictness and equality of values can be imposed by harmless normalization. |
| `IsLocalMinOn (u-φ) ((Ioi 0) ×ˢ univ) (t₀,x₀)` | source | The supersolution touching premise. |
| `IsViscositySolution`'s subsolution conjunct | source | Requires every upper test inequality. |
| `IsViscositySolution`'s supersolution conjunct | source | Requires every lower test inequality. |
| Retaining only interior tests and time-zero equality, with continuity outside the conclusion | ruled (plan.md, section 7, Restricted statements and project lemmas) | Explicitly disclosed stepping stone; it is not the complete source theorem and may not count as such in coverage. |

Spatial derivatives in the predicate use only Mathlib `fderiv`,
`ContinuousLinearMap.comp`, and `ContinuousLinearMap.inr`; no project-defined
derivative helper or bundle introduces an additional premise. The Riesz
inverse applied to the spatial continuous linear functional is a
type-correct identification with the source vector gradient, not an extra
hypothesis. The `UniformContinuousOn` quantifiers use a delta independent of
both state variables and both bounded momenta. Convexity is on the entire
Euclidean momentum space, including all convex combinations. No hypothesis
assumes the DPP, the viscosity tests, an optimizer, or continuity of the value.
There is no `excess` row.

## Source against note and the disclosed generalizations

The source requires C2 regularity of H and BUC of u₀; the note explicitly
states only cylinder BUC, convexity, uniform superlinearity of H and boundedness
of u₀. The retained test inequalities do hold under these weaker assumptions.
Here is an independent proof sketch, including the issue that prevents treating
this as the source's full conclusion.

Convexity, continuity and superlinearity make the Legendre transform finite
and give biconjugacy. Cylinder BUC and uniform superlinearity give L continuous
on bounded velocity cylinders and uniformly superlinear. In particular L has
a global lower bound, while L(x,0) has a global upper bound. Constant paths and
the lower bounds on L,u₀ bound u on every finite time strip. The action infimum
is genuine and satisfies DPP without requiring continuity of u₀.

At an upper touching point, use a straight terminal path of arbitrary constant
velocity v over a short interval. DPP and the touching inequality imply
φ_t + Dφ·v <= L(x,v) in the short-time limit. Taking the supremum over v gives
φ_t+H(x,Dφ)<=0. At a lower touching point, choose finite-action competitors
within epsilon of the value. Their actions are uniformly bounded. Uniform
superlinearity bounds the integral of their high-speed part, and the
bounded-speed part moves at most M times the elapsed time. Thus all such
terminal pieces stay in the touching neighborhood for a sufficiently short
interval independent of the chosen nearly optimal path. Apply the chain rule
along the absolutely continuous path and Fenchel's inequality, use continuity
of φ_t+H(x,Dφ), and let the optimization and continuity errors tend to zero.
This gives the reverse test. Neither argument uses derivatives of H or
continuity of u₀. At t=0 every path's starting point is x and its action
integral is zero, so the initial identity is exact.

The tests are local: a C1 function defined on the source open cylinder can be
multiplied by a smooth cutoff equal to one near the touching point and extended
globally. Adding a constant enforces equality at that point without changing
any derivative. A small positive squared distance makes an upper contact
strict, and its negative does the same for a lower contact; their first
derivatives vanish at the point. These operations justify the test-function
representation differences without assuming continuity of u itself.

**Concrete limitation of the weakened conclusion.** In dimension one set
H(x,p)=p²/2 and u₀(x)=1 for x=0 and 0 otherwise. All Lean hypotheses hold:
H is even C-infinity, convex and uniformly superlinear, and u₀ is bounded by 1.
The Legendre transform is L(x,v)=v²/2. For t>0 all actions are nonnegative.
For x≠0 the constant path has action zero. For x=0, straight paths from y≠0
have action y²/(2t), tending to zero as y tends to zero. Hence u(x,t)=0 for
all positive times, while u(0,0)=1. Both interior viscosity tests and the exact
initial identity hold, but u is not continuous at (0,0). This is not a
counterexample to the honestly stated restricted note, nor to Tran's theorem
whose BUC datum excludes this u₀. It demonstrates why no source-level
continuity or full-Theorem-2.25 coverage may be inferred from these targets.

## Note against Lean and challenge

The targets occur at `lean/PDEBase/HamiltonJacobi/CauchyValueViscosity.lean:473`,
`:650`, and `:896`; their challenge copies occur at
`Challenges/PDEBase/HamiltonJacobi/CauchyValueViscosity.lean:33`, `:51`, and `:72`.
I compared the complete signatures after whitespace normalization: all three
match exactly. The challenge imports the Spec definitions, not its solution.
This is a source and statement audit, not a new build or kernel replay.

The order `(t,x)` and conversion of the spatial derivative match the note.
The initial clause is present in the combined theorem, while the separate
subsolution and supersolution theorems assert only their respective tests.
The definition in `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean` really
omits both regularity and initial conditions. The combined theorem restores
the initial condition, but has no extra conjunct supplying regularity.
Accordingly the current note's title and explicit qualification are necessary;
the unqualified module/theorem docstrings calling this “Theorem 2.25” should
be understood as naming its test-inequality portion, not evidence of complete
coverage. The note does not hide this limitation.

## Definitions, nonvacuity, junk values, and witness dependencies

For the definitions used under these theorem hypotheses:

- Body verdict: PASS. L is the full conjugate with the sign p·v-H; the endpoint
  path is x+integral from t to s of ω; action is integral L plus u₀ at time zero;
  the value is the infimum of all finite-action admissible velocities.
- Carrier/type verdict: PASS on t>=0 and these hypotheses. L and the infimum
  are finite real values, and all gradients act on explicit finite-dimensional
  real Euclidean spaces.
- Representative independence verdict: PASS. Equal velocities almost
  everywhere on the time interval give the same reconstructed path at every
  time and the same Lagrangian integral. Initial data are actual pointwise
  functions, so no unjustified evaluation of an Lp equivalence class occurs.
- Characterization verdict: PASS for the stated test-only conclusion. Every
  absolutely continuous path ending at x is reconstructed from its L1
  derivative; conversely the integral construction is absolutely continuous.
  Excluding infinite-action paths preserves the finite infimum. The PDE
  predicates characterize the announced inequalities, not source continuity.
- Arbitrary-choice verdict: PASS within this scope. The definitions take no
  arbitrarily chosen minimizer. The `EReal.toReal` in L and the conditional
  real `sInf` are protected by finiteness, nonemptiness, and lower bounds.

In detail, evaluating the conjugate at p=0 gives L(x,v)>=-H(x,0), bounded
below uniformly in x by the cylinder hypothesis. Uniform superlinearity of H
makes each conjugate finite, so `toReal` never converts infinity to zero.
The velocity ω=0 is admissible, with constant path x and constant integrand
L(x,0). For t>=0 the action set is nonempty and bounded below by -M*t-M₀.
The two integrability conjuncts in `CauchyAdmissible` rule out the nonintegrable
Bochner-integral fallback. At t=0 the zero action is the genuine integral over
an empty-length interval. There is no division by time in the target;
short-time quotients in the proof have strictly positive denominators.
`fderiv` is taken only on C1 test functions, never on the value or a merely L1
velocity. The supremum/infimum at infinity and division-by-zero traps do not
invalidate these statements.

A nonvacuous source-class example is H(x,p)=norm(p)²/2 with u₀=0 in any positive
dimension. The transform is norm(v)²/2 and u=0, so both tests apply to a
well-defined solution. In dimension zero the same argument has one state and
one momentum; for a constant H=h the value is u₀-th and satisfies the scalar
time equation. Thus no contradictory dimension hypothesis hides vacuity.

All numerical witnesses in the assumptions have the correct order: the
cylinder bound M and uniform-continuity modulus may depend on H,n,R but not
x,p inside the cylinder; the superlinear threshold depends on H,n,K but not
x or p; M₀ depends on u₀, not z. The conclusion adds no independent numerical
constant. Nearly optimal paths in the proof may depend on x,t and epsilon.
The high-speed cutoff and terminal time interval may depend on H,u₀,the fixed
horizon,test function,touching point and tolerance, but must work uniformly
for the nearly optimal paths. The source proof and the formal proof use this
same dependency pattern.

## Mechanical warnings and known traps

`mfg.py coherence` reported one problem, an out-of-date `docs/ledger.csv`, and
an informational count of 436 upstream declarations without notes. It printed
no target-specific mechanical warning here. Inspection of the project
predicates in the statement found no argument-free Prop or bundled unproved
solution theorem. The generated ledger was not changed and the global check
is not represented as passing.

There is no assertion of weak compactness from L1 boundedness: the proof uses
an explicit high-speed tail bound from superlinearity. The L1 chain-rule
argument is approximation of velocities and does not identify the dual of
L-infinity with L1. No density assertion on an open spatial domain is made
from `HasCompactSupport` alone. The spaces are concrete Euclidean spaces, not
an unsupported vector-valued extension. The restricted conclusion is readable
and useful as a stepping stone; its omission of continuity is allowed only
with the current explicit disclosures and cannot be counted as the full book
result.

The test-gradient reading follows the already recorded misprint 1 in
`paper_registry/misprints/Tran2021.md`: the source's Definition 1.5 prints Du
where the surrounding derivation uses the gradient of the test function.
The Lean uses the latter, correct reading.

Validation: `mfg.py audit-form` was run on this comparison. Only the two assigned
comparison files were written; no source, note, Lean, challenge, or audit
record was changed.
