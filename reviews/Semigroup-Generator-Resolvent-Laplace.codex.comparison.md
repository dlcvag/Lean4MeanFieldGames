# Semigroup generator and the Laplace resolvent

## Source premises, reconstructed before reading the note and Lean

Evans, *Partial Differential Equations*, second edition, §7.4.1, pp. 434–439,
fixes a real Banach space X and a strongly continuous contraction semigroup S.
For each nonnegative time, S(t) is bounded and linear on all X. S(0) is the
identity, S(t+s) = S(t)S(s), every orbit is norm-continuous on the half-line
and the operator norm of each S(t) is at most 1. Equations (8)–(9) define the
generator A on exactly the vectors with a norm right derivative at zero,
with value that derivative. Closedness and dense domain follow from Theorem 2.
On p. 437, membership of a real λ in ρ(A) means λI−A maps D(A) bijectively
onto X, and its inverse Rλ is viewed as a bounded operator on X.
Theorem 3(ii), p. 438, asserts for every real λ>0 that λ belongs to ρ(A),
that for every u in X equation (14) identifies Rλu with the norm integral of
exp(−λt)S(t)u over nonnegative times, and that ‖Rλ‖ ≤ 1/λ. Neither λ>0
nor u∈X requires an assumed inverse, orbit integrability, or u∈D(A).

The bibliography entry `evansPartialDifferentialEquations2010` in
`bibliography/mfgv10_nn.bib` identifies the 2010 second edition. The local copy is
`literature/books/foundations/Evans2010.pdf`.
Printed pp. 434–439 correspond to PDF pages 448–453 (one-based).
The resolvent definitions are on PDF page 451 and Theorem 3 is on PDF page 452.

## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| Universe of `X` | typing |
| `X : Type*` | standing (§7.4.1, p. 434) |
| `[NormedAddCommGroup X]` | standing (additive and norm structure) |
| `[NormedSpace ℝ X]` | standing (real scalars) |
| `[CompleteSpace X]` | standing (Banach space) |
| `S : ℝ → X →L[ℝ] X` | source (bounded linear operators for nonnegative times, pp. 434–435) |
| Values of `S` at negative real times | typing (arbitrary extension of the time carrier) |
| `hS : IsContractionSemigroup S` | standing (contraction semigroup fixed on p. 435) |
| `hS.toIsC0Semigroup` | source (semigroup underlying Definition (ii), p. 435) |
| `map_zero` | source (identity (4)) |
| `map_add` | source (composition law (5)) |
| `t : ℝ` in `map_add` | source (first time in (5)) |
| `s : ℝ` in `map_add` | source (second time in (5)) |
| `0 ≤ t` in `map_add` | source (first time lies in the half-line) |
| `0 ≤ s` in `map_add` | source (second time lies in the half-line) |
| `strong_continuous` | source (orbit continuity on the closed half-line, (6)) |
| `u : X` in `strong_continuous` | source (every initial vector in (6)) |
| Orbit argument `t` in `strong_continuous` | source (time in (6)) |
| `norm_le_one` | source (operator norm bound (7)) |
| `t : ℝ` in `norm_le_one` | source (time in (7)) |
| `0 ≤ t` in `norm_le_one` | source (contraction for all nonnegative times) |
| `l : ℝ` | source (real resolvent parameter on p. 438) |
| `hl : 0 < l` | source (strict positivity, Theorem 3(ii)) |
| `u : X` in the integrability conclusion | source (all u, proof step 2 on p. 438) |
| `t : ℝ` in the integrability conclusion | source (positive-time variable of (14)) |
| `u : X` in the integral equality | source (all u, (14)) |
| `t : ℝ` in the integral equality | source (integration variable in (14)) |

## Source, note and formal target

The note, the independent challenge and the production declaration
`AnalysisBase.TimeSpaces.semigroupGenerator_unboundedResolvent` all give positive
resolvent membership, Bochner integrability for every initial vector, the
pointwise Laplace formula, and the operator norm bound. Evans establishes
integrability in the first sentence of proof step 2. Isolating it in the
conclusion makes that part of the proof explicit. Lebesgue measure gives zero
mass to the endpoint, so integrating over `Ioi 0` gives (14). The semigroup is
strongly continuous including at zero. Every family on the source half-line
extends to ℝ, e.g. by the zero operator at negative times, and those extra
values enter neither the right-hand generator limit nor the conclusion.

## Fields of the constructed operators

The following fields construct the generator and the resolvent from S and λ.
Every proof field is supplied by the implementation.

| Binder or hypothesis | Classification |
|---|---|
| Generator `domain` | source (D(A) in (8)) |
| Generator domain's `carrier` | source (vectors whose right quotient has a norm limit) |
| Generator domain's `zero_mem'` | typing (the zero orbit has right quotient zero) |
| Generator domain's `add_mem'` | typing (add two convergent difference quotients) |
| Generator domain's `smul_mem'` | typing (multiply a convergent quotient by a fixed real scalar) |
| Generator `toFun` linear map from D(A) to X | source (A in (9)) |
| Generator linear map's `toFun` | source (value is the right quotient limit) |
| Generator linear map's `map_add'` | typing (uniqueness identifies the limit of a sum) |
| Generator linear map's `map_smul'` | typing (uniqueness identifies the limit of a scalar multiple) |
| Resolvent `toLinearMap` | source (bounded inverse considered as a linear map into X, p. 437) |
| Resolvent linear map's `toFun` | source (unique shift preimage embedded in X) |
| Resolvent linear map's `map_add'` | typing (linearity of the inverse and inclusion gives the proof) |
| Resolvent linear map's `map_smul'` | typing (preservation of real scalars follows in the same way) |
| Resolvent `cont` | source (continuity derived by closed graph, p. 437) |

## Definitions used by the theorem

- **Bodies — pass.** The four semigroup laws above exhaust the fields in
  `AnalysisBase.Spec.TimeSpaces.Semigroup`. Interchanging t and s yields the
  second composition order in (5). The generator acts by the limit of the
  forward difference quotient. The resolvent set tests bijectivity of the
  shift on the actual domain. The resolvent takes the inverse of that shift,
  followed by the domain inclusion, and equips it with continuity by closed graph.
- **Carriers — pass.** Each S(t) acts boundedly on X. The generator is a
  `LinearPMap` with submodule of existence of the right limit as domain. Its
  codomain is X. The real resolvent set and bounded X-endomorphism Rλ give the
  norm and the action in (14). The norm integral takes values in complete X.
- **Representatives — pass.** Generator domain elements have proof-irrelevant
  membership evidence. Its graph and limit on the positive side are invariant
  under any change to S on negative times. The two inverse laws determine the
  same X-valued output for all proofs of membership. Integration on the
  positive half-line is invariant under almost-everywhere equality there.
- **Characterization — passes.** Existence of a norm limit over `𝓝[>] 0`
  gives exactly (8), with value (9). For a closed A and λ∈ρ(A),
  `unboundedResolvent_spec` identifies Rλx with the unique y∈D(A)
  satisfying λy−Ay=x. Here `semigroupGenerator_dense_and_isClosed hS`
  gives closedness and the first conjunct supplies membership.
- **Choice — passes.** The right-hand filter is nontrivial, and X is
  Hausdorff, so the generator's chosen limit is unique. Bijectivity gives a
  unique inverse. The bounded operator depends on S and λ. The integral also
  depends on u, while its operator norm bound 1/λ is uniform in S, X and u.

## Nonvacuity, endpoints and mechanical checks

On X=ℝ set S(t)=I. The generator is zero with full domain. For λ=2 the
resolvent is ½I and the integral is u/2, so the asserted norm bound is attained.
At λ=0 the shift for this semigroup is zero and fails to be bijective.
For positive λ the continuous orbit has norm majorant exp(−λt)‖u‖ in the
Laplace integral, with integral ‖u‖/λ. In particular the Bochner integral is
genuine even for an arbitrary Banach target. The division in the generator
quotient only enters a limit along strictly positive times, and the bound
uses the reciprocal of a strictly positive number. No totalized derivative
is invoked. There is no support, duality or weak compactness assumption.

Writing B for the bounded Laplace operator, shifting its integral by h>0
and taking the right quotient gives Bu∈D(A) and ABu=λBu−u. The semigroup
law gives S(h)B=BS(h), and passage to the generator limit gives ABu=BAu
for u∈D(A). Hence B(λI−A)u=u there, establishing bijectivity and identifying
B with the genuine inverse. This checks both directions of the inverse and
rules out reaching the resolvent's fallback zero branch. The independence
of λ from u also matters for the operator norm conclusion.

The challenge imports Mathlib and the common specification, and its JSON
points to the production target in `AnalysisBase.TimeSpaces.SemigroupGenerator`.
This is the full necessity result in Theorem 3(ii). The read-only coherence
check reported 1,069 notes and 0 problems. Its warnings included a generic
count of 426 missing upstream declarations and unrelated paper warnings.
None named this note or flagged an argument-free proposition.

Verdict: PASS

Every positive real parameter is covered. The formal statement identifies the
bounded inverse on all X with an integrable orbit transform and retains the
source's uniform norm estimate.
