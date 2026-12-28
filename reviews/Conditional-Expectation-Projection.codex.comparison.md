# Fidelity audit: Conditional expectation as orthogonal projection

Auditor: codex. Date: 2026-12-19.

## Source premises reconstructed before opening the note or Lean

This section was written first, directly from
`literature/books/foundations/Oksendal2003.pdf`, printed pp. 85–87 and
319–321, before opening the audited note or its Lean/challenge.

The standing setting in §6.1 is a probability space `(Ω,F,P)` supporting the
Brownian drivers for a state `X_t ∈ R^n` and observations `Z_s`. At a fixed
time `t ≥ 0`, `G_t = σ(Z_s : 0 ≤ s ≤ t)` is a sub-σ-algebra of `F`.
Admissible estimators are all `G_t`-measurable `R^n`-valued random variables
`Y` in `L²(P)`, and their loss is `E[|X_t-Y|²]`.

Lemma 6.1.1, p. 87, quantifies over each sub-σ-algebra `H ⊆ F` and each
`F`-measurable `X ∈ L²(P)`. The closed subspace is
`N = {Y ∈ L²(P) : Y is H-measurable}`. Its orthogonal projection `P_N`
satisfies `P_N X = E[X|H]`; equality is of `L²` classes, equivalently almost
sure equality of representatives. The proof states the scalar case and uses
all `H`-measurable indicator functions as tests. Appendix B, Definition B.1,
p. 319 defines conditional expectation for integrable `R^n`-valued random
variables by `H`-measurability and equality of integrals on every `H`-measurable
set, unique almost surely. Thus its vector version is coordinatewise.

Theorem 6.1.2, p. 87 identifies the optimal estimator of (6.1.8)–(6.1.9):
`Xhat_t = P_{K_t} X_t = E[X_t|G_t]`. It uses the Hilbert-space nearest-point
property, so for every admissible `Y`, the conditional expectation has no
larger mean squared error, and any minimizer equals it almost surely. The
state equations and observation dynamics motivate `X_t` and `G_t`; this
projection argument itself requires only `X_t ∈ L²` and `G_t ⊆ F`.
There are no unknown constants and no estimator dependence on information
outside `G_t`; the unique equivalence class depends only on `X_t`, `G_t`,
and `P`.

## Verdict and correspondence

Verdict: PASS

The note states the scalar projection identity in Lemma 6.1.1 without an
extra mathematical hypothesis or a weakened conclusion. The almost sure
formulation correctly expresses equality of the source's `L²` elements.
This is a fidelity verdict on the statement, not a proof certificate: the
named declaration presently occurs at
`Challenges/AnalysisBase/Stochastic/ConditionalExpectationProjection.lean:39`
with a target `sorry`; no production declaration with this name was found.

The citation `MR2001996` resolves in `bibliography/mfgv10_nn.bib:11622` to
Øksendal's sixth edition and the DOI of the supplied book. Printed p. 87
was checked both as extracted text and as a rendered page. The source
paragraph, the note's Statement at
`vault/AnalysisBase/Stochastic/Conditional-Expectation-Projection.md:16`,
and the challenge at lines 39–43 have the same scalar, probability-space,
sub-σ-algebra, square-integrability, and projection conclusion.

The note's Fidelity section accurately explains the two representations:
`MemLp` allows an almost everywhere measurable representative, whereas the
book works with a measurable representative of an `L²` class; `lpMeas`
likewise asks that a class have an `H`-measurable representative. Replacing
one representative by another changes neither the projection nor the
conditional expectation as equivalence classes. It is not a new restriction
or a change from almost sure to pointwise uniqueness.

## Binder and hypothesis table

Every explicit or implicit mathematical binder of the target is listed.
There is no project-defined structure or bundled hypothesis in its closure;
the challenge imports only Mathlib. The `Fact` introduced in the conclusion
is an already-proved instance, not a new premise.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `Ω : Type*` | typing | A carrier for the source probability space; its universe has no mathematical effect. |
| `H : MeasurableSpace Ω` | source | The arbitrary conditioning σ-algebra in Lemma 6.1.1. |
| `mΩ : MeasurableSpace Ω` | standing | The ambient σ-algebra `F`. |
| `P : Measure Ω` | ruled (plan.md, section 14, measure theory and functional analysis settings) | Any probability law; the source chapter uses the Brownian-system probability space, but the independent proof below validates this generality. |
| `[IsProbabilityMeasure P]` | standing | `P(Ω)=1`, as in §6.1 and Appendix B. |
| `hH : H ≤ mΩ` | source | The inclusion `H ⊆ F`; equality is allowed by the source's sub-σ-algebra convention. |
| `X : Ω → ℝ` | source | The real random variable of the scalar lemma. |
| `hX : MemLp X 2 P` | source | Membership in `L²(P)`, including almost everywhere measurability and finite second moment. |
| Local `Fact (H ≤ mΩ) := ⟨hH⟩` | typing | Repackages `hH` so Mathlib can construct the complete subspace and its projection; adds no assumption. |

## Definitions and quotient checks

The following are upstream definitions, not project bundles. Their relevant
bodies and their types were inspected in the pinned local Mathlib sources.

- **Bodies: PASS.** `MemLp` is finite `eLpNorm`, which also entails almost
  everywhere strong measurability at exponent 2
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:154`).
  `MemLp.toLp` constructs the corresponding `L²` class
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean:109`).
  The carrier of `lpMeas` is exactly the classes with an almost everywhere
  `H`-strongly measurable representative, with the usual linear operations
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/AEMeasurable.lean:88`).
  For real targets, strong and ordinary measurability agree. The
  `starProjection` is inclusion composed with orthogonal projection onto
  that submodule
  (`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean:131`).
- **Carriers/types: PASS.** The ambient space is the real Hilbert space
  `L²(P;ℝ)`, not a space with a different norm or exponent. `lpMeas` is a
  complete subspace under `hH`, as the instances at
  `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/AEMeasurable.lean:297`
  show; the projection's existence is derived rather than assumed.
- **Independence of representatives: PASS.** `MemLp.toLp_congr` and
  `MemLp.coeFn_toLp` identify almost everywhere equal functions with the
  same class. The left side is converted back to a representative only for
  an almost everywhere equality. `condExp_congr_ae` gives the same invariance
  on the right. No conclusion requires an arbitrary representative's value
  at an individual exceptional point.
- **Characterization: PASS.** The subspace equals the source's `N`, not
  merely a subspace of it. Orthogonal projection is the unique nearest
  point. Mathlib's `condExpL2` is that projection into the subtype, and
  `MemLp.condExpL2_ae_eq_condExp` identifies it with conditional expectation
  for every `MemLp` input on a finite measure space
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondexpL2.lean:68`
  and `Basic.lean:399` in that directory). This proves the claimed meaning
  rather than only consistency with it.
- **Arbitrary choices and junk branches: PASS.** The representative choices
  in `Lp` and `condExp` cannot affect an almost everywhere identity.
  `condExp` has a zero fallback for a non-sub-σ-algebra, a non-σ-finite
  trimmed measure, or a nonintegrable input
  (`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean:101`).
  Here `hH` gives the inclusion, the trimmed probability measure is finite,
  and `L² ⊆ L¹` on a probability space gives integrability. None of those
  fallback conditions can hold.

## Mathematical validity, scope, and failure-mode checks

An independent proof follows the source: the projection residual is
orthogonal to every element of `N`, especially each `1_A` for `A ∈ H`.
Indicators belong to `L²` because `P` is finite. Thus the projection has the
same integral as `X` on all such sets and is `H`-measurable up to choice of
representative. The defining uniqueness of conditional expectation yields
the almost sure identity. Using a different measurable representative of
`X` preserves every step. This argument also confirms that arbitrary
probability spaces are legitimate under `plan.md` §14; no Brownian dynamics
enter the lemma, and the identified use is the filtering projection.

The assumptions are satisfiable. For example, take a fair two-point
probability space, the trivial `H`, and `X` with values 0 and 2. Both the
projection and the conditional expectation are the constant 1, so the
statement is substantive even when `X` is not `H`-measurable. The zero
random variable and `H=F` supply the degenerate and full-information cases.
An empty probability space cannot satisfy probability mass one, so there
is no unintended empty-space argument.

There are no existential constants or unrestricted witnesses. The
projection class depends only on `X`, `P`, and `H`, just as in the source;
null-set representative choices do not affect the conclusion. The target
is the full scalar identity, not merely a property of a particular
projection, a conditional result assuming the identity, or a helper lemma.
All hypotheses have their usual probability-theory reading. The exponent
2 is intrinsic to the Hilbert-space statement; this is not an unjustified
omission of an `L^p` endpoint.

There is no `fderiv`, division, compact-support condition, scalar-duality
claim, or weak-compactness claim. The target is scalar, so no missing
vector-target completeness or geometry assumption arises. The only
integral fallback at issue is inside conditional expectation, already
excluded above. No source misprint affecting this statement was found.

## Mechanical checks and limits

The read-only `mfg.py coherence` run reported `coherence: 1839 notes,
0 problems`, with no `warning:` lines. Its informational count of 441
upstream declarations without notes is project-wide, not a warning about
this target. Direct closure inspection found no project-defined
argument-free `Prop`, hidden structure field, or assumption encoding the
conclusion. This target reaches Mathlib definitions directly and no local
predicate bundle.

`mfg.py audit-form` was run on this comparison and accepted its verdict and
binder table. No proof build, audit recording, approval, or git write was
performed.
