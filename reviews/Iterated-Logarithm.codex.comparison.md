# Fidelity comparison: Iterated-Logarithm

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

Theorem 5.1.2, p. 68: for one-dimensional standard Brownian motion,
limsup as t tends to infinity of B(t)/sqrt(2 t log(log t)) equals 1 almost
surely. The quantification is over real continuous time, not just integer
times, and a single full-probability event supports the pathwise limsup.
The normalization is positive for t > e; its early-time values have no
bearing on a tail limit. The result asserts an actual finite limsup, not
a conditional assertion assuming the ratio is bounded. The source refers
to Lamperti (1977), section 22 for proof, but states the theorem itself here.

## Comparison and binder inventory

The local sixth-edition PDF and `MR2001996` in `bibliography/mfgv10_nn.bib`
agree with the citation. The formula on printed p. 68 was also checked visually:
the denominator is sqrt(2 t log log t), and the right-hand side is 1.
The note's mathematical Statement and
`Challenges/AnalysisBase/Stochastic/IteratedLogarithm.lean:29` agree exactly.
The source's referral to Lamperti is not a claim that this audit checked
Lamperti's proof. Øksendal itself prints the full theorem being audited.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `Ω : Type*` | standing | Arbitrary sample space. |
| `mΩ : MeasurableSpace Ω` | typing | Encodes the source sigma-algebra. |
| `P : Measure Ω` | ruled (plan.md section 14) | General measure-space representation; the Brownian law forces probability mass one. Completeness is not needed; justification below. |
| `B` with nonnegative real time and real values (or `EuclideanSpace ℝ (Fin 1)`) | source | One standard real Brownian driver; the vector representation has exactly one coordinate. |
| `hB : IsBrownianReal B P` | source | Standard real Brownian motion of Theorem 5.1.2. |
| `hB.toIsPreBrownianReal` | source | Genuine finite-dimensional Brownian laws. |
| `IsPreBrownianReal.hasLaw`, every finite time set I | source | The centered Gaussian covariance min(s,t), including start at zero. |
| `hB.cont : ∀ᵐ ω, Continuous (B · ω)` | standing | Continuous Brownian version, essential for continuous-time rather than integer-time behavior. |
| `hBm : ∀ t, Measurable (B t)` | standing | Each coordinate is a random variable in the source's sense. |
| Sample variable `ω` under `∀ᵐ` | source | One full-probability event for the whole pathwise limsup. |
| `t : ℝ≥0` bound inside limsup | source | All nonnegative real times tending to infinity. |
| Every ε > 0 in the equivalent prose formulation | source | Arbitrarily small positive error, quantified inside the probability-one event. |

## Definitions and exceptional values

There are no project-defined bundles in this statement's closure beyond the
target itself. Mathlib's definitions were checked in
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75` and :302.
Body: PASS (joint laws, not marginal laws alone). Carrier: PASS (real paths,
nonnegative real time). Representative independence: PASS for the a.s.
continuous versions specified; arbitrary coordinatewise modifications without
path continuity would not suffice, which is why the `cont` field matters.
Characterization: PASS (standard Brownian motion). Arbitrary choice: PASS
(no selected sample path or claimed law used as a premise). `HasLaw` also forces
P to have total mass one, so zero-measure vacuity is impossible.

`Filter.limsup` in
`.lake/packages/mathlib/Mathlib/Order/LiminfLimsup.lean:71` is the infimum of
the set U of eventual upper bounds. The real sInf conventions were checked in
`.lake/packages/mathlib/Mathlib/Algebra/Order/Archimedean/Real/Basic.lean`:
sInf of an empty set or a set unbounded below is zero. Since the asserted
value is 1, neither junk case can make the conclusion true. U is nonempty
and bounded below. For every ε>0 there is an eventual upper bound below
1+ε, giving the eventual upper estimate. If the ratio were eventually below
1-ε, then 1-ε would belong to U, contradicting inf U=1. Hence it is frequently
at least 1-ε. Conversely those two estimates imply that U is nonempty,
bounded below and has infimum 1. The note's equivalence is therefore valid.
This checks the body, real carrier, characterization and choice behavior of
the limsup separately; it is not relying on completeness of the real order
outside the bounded nonempty domain.

For t>e, log(log t)>0 and the square-root denominator is strictly positive.
Every questionable log, square root and division value at earlier times can
be changed arbitrarily without changing the atTop filter. No division by zero
enters the tail assertion. No derivative or integral occurs in the target.

Dropping completeness of the probability space is permitted by plan.md section
14: complete P, use the same coordinate laws and continuous paths, and transfer
the resulting a.e. event back. No distribution or event probability changes.
The normalization and limiting constant are fixed universal values. Starting
at zero is the convention of the surrounding example; even an arbitrary fixed
starting point adds x/sqrt(2t log log t), which tends to zero.

## Non-vacuity, quantifiers and strength

Canonical real Wiener space is a mathematical witness. The normal law at each
positive time prevents substituting the deterministic zero process. The single
a.e. quantifier outside limsup expresses a continuous-time path property; no
ε-dependent exceptional events are being interchanged without justification.
The equivalent estimates can first be obtained on positive rational ε and
then extended to all ε by monotonicity on one countable intersection.

There are no existential constants or random witnesses to hide a dependence.
The target is the exact limsup theorem and does not assume eventual boundedness
or one half of the LIL. The note's proof sketch describes upper and lower bounds;
these are not extra binders. The listed functional-analysis traps do not occur.

Verdict: PASS
The Lean target says the source's LIL, including continuous time and one
probability-one event. The real limsup's zero fallback cannot masquerade as
the asserted value 1, and all early-time normalization issues are outside the tail.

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
