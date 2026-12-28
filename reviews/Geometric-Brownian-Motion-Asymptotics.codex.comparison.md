# Fidelity comparison: Geometric-Brownian-Motion-Asymptotics

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source inspected: `literature/books/foundations/Oksendal2003.pdf`, Chapter 5,
with the conventions in Sections 2.2, 3.3 and Definition 4.1.1. The source
works on a complete probability space; time ranges over the nonnegative
reals. Brownian motion is real, starts at zero, has continuous paths (a
continuous version), independent centered Gaussian increments of variance
the elapsed time, and is compatible with the filtration used for integration.
Stochastic integrals denote continuous versions. Ito processes have adapted
measurable coefficients, locally pathwise integrable drift and locally
pathwise square-integrable diffusion; their equations hold almost surely.
These source premises were written before opening the audited notes,
implementation files, or challenges. No other auditor's comparison was read.

Example 5.1.1, p. 67, cases (i)-(iii), using (5.1.5): for positive initial
population N0, constant real r and alpha, the process tends to +infinity
almost surely if r > alpha^2/2, and tends to zero if r < alpha^2/2.
At equality it is claimed to visit arbitrarily large and arbitrarily small
positive levels at arbitrarily late times, almost surely. The printed case
(iii) omits alpha != 0: at alpha = r = 0, N(t) = N0 is constant, a direct
counterexample to its literal wording. Any correction needs a recorded reason.
Each pathwise assertion must hold on one probability-one event; time and level
thresholds are quantified inside that event. No bounded deterministic upper
or positive lower level is fixed in advance.

## Source against note and Lean

The source and bibliography entry `MR2001996` were checked locally. The three
conclusions appear at printed p. 67 and refer to (5.1.5). The note distinguishes
positive initial data for growth and oscillation from arbitrary signed data for
decay, and discloses the pathwise extension to random initial values without
measurability or independence. All three explicit challenge signatures,
`Challenges/AnalysisBase/Stochastic/GeometricBrownianMotionAsymptotics.lean:40`,
:50 and :61, match these clauses, including the direction of each drift inequality.

The missing alpha != 0 condition is recorded as row 3 in
`paper_registry/misprints/Oksendal2003.md` and as the source-error finding
`OKS-GBM-FLUCTUATION-NOISE` in `paper_registry/Oksendal2003.toml`. The note
explicitly explains the correction. It is not an unannounced weakening to make
a proof work: r=alpha=0 and N₀=1 gives N(t)=1, so the printed claim of visits
above 2 and below 1/2 fails at every time. The corrected restriction is also
an explicitly disclosed restricted case allowed by plan.md section 7's
restricted-statements ruling. This audit does not claim that the literal
uncorrected source sentence is true or that its recorded finding is closed.

The phrase in the Statement identifying N as the population solution is read
with its explicit formula and the Fidelity explanation: these targets concern
pathwise asymptotics. An arbitrary anticipative N₀ need not produce an adapted
SDE solution. The separate Geometric-Brownian-Motion note has the necessary
time-zero measurability for that claim; it is not an assumption needed here.

## Binder inventory

Each shared row applies to all three theorems where it occurs.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `Ω : Type*` | standing | Arbitrary sample space. |
| `mΩ : MeasurableSpace Ω` | typing | Encodes the source sigma-algebra. |
| `P : Measure Ω` | ruled (plan.md section 14) | General measure-space representation; the Brownian law forces probability mass one. Completeness is not needed; justification below. |
| `B` with nonnegative real time and real values (or `EuclideanSpace ℝ (Fin 1)`) | source | One standard real Brownian driver; the vector representation has exactly one coordinate. |
| `hB : IsBrownianReal B P` | source | Brownian motion in the source's argument. |
| `hB.toIsPreBrownianReal` | source | The whole family of Brownian laws. |
| `IsPreBrownianReal.hasLaw`, every finite set I | source | Centered Gaussian laws with covariance min(s,t). |
| `hB.cont`, a.e. continuous path | standing | The source's Brownian version convention. |
| `hBm : ∀ t, Measurable (B t)` | standing | Values are random variables. |
| `r : ℝ` | source | Constant drift. |
| `α : ℝ` | source | Constant volatility. |
| `hr : α²/2 < r`, first theorem | source | Supercritical drift, case (i). |
| `hr : r < α²/2`, second theorem | source | Subcritical drift, case (ii). |
| `hr : r = α²/2`, third theorem | source | Critical drift, case (iii). |
| `hα : α ≠ 0`, third theorem | ruled (plan.md section 7, restricted statements; paper_registry/misprints/Oksendal2003.md, row 3) | Explicitly disclosed correction, with the counterexample above and recorded finding. |
| `N₀ : Ω → ℝ` | ruled (plan.md section 14) | Arbitrary finite real pathwise initial factor; generalization checked below. |
| `hN₀ : ∀ᵐ ω, 0 < N₀ ω`, first and third theorems | standing | Positive population and the source's log derivation; essential to these two conclusions. |
| `N : ℝ≥0 → Ω → ℝ` | source | The process in (5.1.5). |
| `hN : ∀ t ω, N t ω = N₀ ω * exp(...)` | source | Defines the explicit process, not its asymptotic conclusion. |
| Sample variable ω in the conclusion | source | One full-probability event. |
| Limit variable `t : ℝ≥0` | source | Continuous, arbitrarily late time. |
| `C : ℝ`, universally quantified inside the a.e. event | source | Arbitrarily high levels; nonpositive C are harmless. |
| `c : ℝ`, universally quantified inside the same event | source | Arbitrarily small positive levels. |
| `0 < c` | source | Small positive values, not nonpositive levels of a positive population. |
| Time witnesses in each `∃ᶠ t in atTop` | source | For every time threshold a later visit, separately for high and low levels. |

## Generalization proof sketch, witnesses and quantifiers

On the full-probability event furnished by the LIL for B and -B,
B(t)/t tends to zero. Set d=r-alpha²/2. If d>0, the exponent
t(d+alpha B(t)/t) tends to +infinity; multiplication by each positive finite
N₀(ω) preserves divergence to +infinity. If d<0 it tends to -infinity,
and multiplication by any finite real N₀(ω) preserves convergence to zero.
This uses no independence or measurability of N₀ and justifies the generalization
under plan.md section 14. It also covers negative and zero N₀ in the decay case.

At d=0 the LIL for both signs supplies unbounded positive and negative B values
at arbitrarily late times, on one event. Multiplication by any nonzero alpha
preserves both directions, with the directions exchanged when alpha<0.
For positive N₀(ω), compare alpha B(t) with log(C/N₀(ω)) when C>0 and
with log(c/N₀(ω)) when c>0. These finite thresholds give both frequent visits.
For C≤0 the upper inequality holds everywhere. Thus witnesses may depend on
ω, alpha, N₀(ω), the requested level and the requested time threshold; the
probability-one event does not depend on either level. No deterministic
uniform hitting-time bound is asserted. `Frequently` at `atTop` is exactly
arbitrarily late occurrence, not merely existence of one visit. The two
visits need not happen at the same time.

A canonical Brownian driver and N₀=1 witness every case: (r,alpha)=(1,0)
for growth, (-1,0) for decay, and (1/2,1) for oscillation. The excluded boundaries
are necessary: at N₀=0 growth and oscillation fail; at N₀<0 growth is toward
negative infinity; at alpha=0 and critical drift the path is constant.

## Definition and junk-value checks

The Mathlib Brownian bundle at
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75`
and :302 has the actual joint laws and a.e. continuity; there is no project
bundle concealing an additional theorem. Body: PASS. Carrier: PASS (finite real
N₀, real paths, nonnegative real time). Representative independence: PASS for
indistinguishable continuous Brownian versions; changing N₀ on a null set
also changes no a.e. conclusion. Characterization: PASS; `Tendsto` to real
`atTop` means actual divergence, and `Frequently` has the required tail meaning.
Arbitrary choice: PASS; the formula uses only exp and real arithmetic, with
no selected witness or exceptional fallback in a conclusion.

There are no integrals, derivatives, logarithms or variable denominators in
these targets; division is by 2 only. The logarithms in the proof sketch are
applied only to positive numbers. Probability mass one follows from the
Brownian laws, precluding zero-measure vacuity. Completeness of the probability
space can be dropped because the full Brownian path event transfers from the
completion; the pathwise reasoning above works for every finite initial value
on that event, even when N₀ is not measurable. This supplies the remaining
plan.md section 14 justification. All three cases, including negative alpha,
are present. No helper lemma substitutes for a claimed case. The four named
functional-analysis traps do not arise.

Verdict: PASS
The three challenge targets faithfully state the note's disclosed pathwise
version of the source, with the necessary and already recorded zero-noise
correction. The counterexample to the literal source is excluded explicitly.

## Mechanical checks and scope of verdict

`mfg.py coherence` was run without `--write`. It printed no statement-specific
warnings and no warning about a zero-argument `Prop` in these declarations'
closures. Its two failures were the already out-of-date built book and status
editions; it also reported 430 upstream declarations without notes project-wide.
These are not hypotheses of this theorem and were not repaired during this audit.
The local specification closure was inspected directly, including nested fields.
There is no assumed proposition that simply restates the target.

This is a fidelity verdict on the statements, not a proof or implementation
certification. In this checkout these declarations are present in challenges
with `sorry`; the configured production modules are absent, and the production
export does not contain them. No compilation, audit recording, approval,
review record, or commit was performed. No other comparison was consulted.
The comparison was checked with `mfg.py audit-form`.
