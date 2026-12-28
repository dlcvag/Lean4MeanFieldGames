# Panel audits, 21 and 22 November 2026: what they found

A working summary of the first panel audits under the rule of 21 November (section 7 of `plan.md`). It is written by the session's main agent from the auditors' reports. The comparisons themselves are under `reviews/`. Nothing here is a recorded verdict: a recorded audit is in `reviews/<Note>.json`.

**Status of the audits.** Codex's run of 21 November is recorded (15 passes; its 5 failures are not recorded, since `main` had no way to record an objection). The Claude-seat audits below, by Sonnet subagents, are written as comparison files and NOT recorded: recording them in one step needs the branch `feat/audit-batch`, which is not on `main`.

## Counts

| Auditor | Notes | Pass | Fail | Passes held by the main agent |
|---|---:|---:|---:|---:|
| Codex, run of 21 November | 20 | 15 | 5 | 0 |
| Claude (Sonnet), batches 1 to 13, 16, 17 | 161 | 128 | 25 | 8 |

By area, for the Claude seat: functional analysis and convexity pass at about 95%; Sobolev and bounded variation at about half.

## Open policy questions

1. **Stepping stones.** Many Sobolev and bounded-variation notes prove a restricted case of a book's theorem (C¹ functions, bounded intervals, coordinate boxes, bounded operators, finite exponents) and say so. The auditors were told to fail these. A ruling is needed on whether such a note may be approved when its title, Statement and Fidelity section all say plainly what it covers.
2. **Results with no printed source** (decision 13 in `pending_decisions.md`, open since 1 November).
3. **Endpoints.** Section 14 of the plan asks for endpoints unless the result fails there. Several notes omit `p = ∞` where the result holds.

## Failures and holds

### Statement true only by a Lean convention

- `Finite-Dimensional-Dual-Iff` (held): "finrank(E') = finrank(E) in all cases" is false for cardinal dimension; true only because `finrank` is 0 in infinite dimension.
- `Preannihilator-Dimension-Codimension` (failed): the same defect; Brezis asserts the equality only in the finite case.
- Codex's five on the ranking paper (`ABGU-BV-Rectangle`, `ABGU-Rectangle`, `ABGU-Partial-Derivatives`, `ABGU-Perspective-Function`, `ABGU-Signed-Integral`): degenerate `T ≤ 0`, a supremum and an integral with junk values. The ranking session judged all five correct and reworded the Statements on `feat/abgu-audit-fixes`.

### Restriction of the source's class

- Bounded operators where Brezis has closed, densely defined ones: `Closed-Range-Theorem` (held), `Adjoint-Surjective-Iff-Bounded-Below` (held), `Surjective-Iff-Adjoint-Bounded-Below` (failed). `docs/UNBOUNDED_OPERATORS_PLAN.md` calls the bounded form a first stage.
- `Conjugate-Extended-Integral` (held): real-valued Carathéodory integrands where Ekeland–Témam IX.2.1 has extended-valued normal integrands.
- `Box-Even-Reflection` (failed): C¹ near a closed box where Brezis Lemma 9.2 has all of `W^{1,p}`; the note calls the lemma "the source".
- `Ball-Poincare-C1`, `Box-C1-Poincare-Wirtinger`, `Cylinder-Poincare-Wirtinger`, `Box-Rellich-Totally-Bounded`, `Box-Rellich-Subsequence` (failed): C¹ and `p < ∞` where Evans and Brezis have `W^{1,p}` and `p ≤ ∞`; each is true at `p = ∞`.
- `BV-Box-Compactness` (failed): coordinate boxes where Evans–Gariepy 5.5 has bounded Lipschitz domains; `docs/BV_PLAN.md` plans the general version.
- Interval Sobolev notes, bounded intervals where Brezis Chapter 8 has any open interval (failed): `Interval-Sobolev-Chain-Rule`, `-Density` (also C¹ approximants where Brezis has smooth ones), `-Duality-Characterization`, `-Extension` (also no linear operator), `-Product-Rule`, `-Zero-Boundary`.
- `Lusin-Theorem`, `Lusin-Continuous-Approximation` (failed): locally finite measure, Borel `f` and Borel `A` where Evans–Gariepy 1.14 and 1.15 have a Borel regular measure and μ-measurable `f` and `A`; the notes say "exact match". The challenge has the same signature.
- `Endpoint-Sequence-Spaces-Not-Reflexive` (failed): Brezis 11.21 lists four spaces; the note omits `c`.
- `Convolution-Support-Subset` (failed): pointwise support where Brezis uses the essential support.

### Other defects

- `Torus-Sobolev-Embedding-One-Dimensional` (failed): the constant is chosen after `p`, so it may depend on `p`; Brezis 8.8 has a constant independent of `p`, and the note claims uniformity.
- `Torus-Sobolev-Exponent-Monotonicity` (failed): cites Brezis p. 264 for an inclusion that is not there.
- `Interval-Sobolev-Cutoff-Product` (failed): misdescribes Brezis Lemma 8.3.
- `Torus-Sobolev-Embedding-Critical-Supercritical` (failed): assumes `d ≥ 2` without need.
- `BV-Derivative-Uniqueness` (failed): cites Evans–Gariepy 5.1 for uniqueness, which that theorem does not assert.

### Held pending decision 13 (not printed in the source; the notes say so)

`Fderiv-StrictMono-Of-StrictConvexOn`, `Gradient-StrictMono-Inner-Of-StrictConvexOn`, `Gradient-StrictMono-DotProduct-Of-StrictConvexOn`, `Gateaux-Strict-Convex-Iff-Strictly-Monotone-Derivative`.

## Notes that are Mathlib restatements without `restates_mathlib`

| Note | Mathlib |
|---|---|
| `Ascoli-Arzela` | `BoundedContinuousFunction.arzela_ascoli₂` |
| `Closed-Convex-Bounded-Weakly-Compact` | `NormedSpace.isCompact_closure_of_isBounded`, `Convex.toWeakSpace_closure` |
| `Convolution-Support-Subset` | `MeasureTheory.support_convolution_subset`, `HasCompactSupport.convolution` |
| `Lax-Milgram-Complex-Coercive-Modulus` | `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` |
| `Limit-Of-Finite-Rank-Is-Compact` | `isCompactOperator_of_tendsto` |
| `Norm-As-Maximum-Over-Dual-Ball`, `Norming-Functional` | `exists_dual_vector''` |
| `Riesz-Compact-Ball-Theorem` | `FiniteDimensional.of_isCompact_closedBall₀`, `isCompact_closedBall` |
| `Saddle-Point-Set-Eq-Prod` | `IsSaddlePointOn.swap_left` |
| `Spectral-Mapping-Spectrum` | `spectrum.map_polynomial_aeval` |
| `Weak-Neighborhood-Basis`, `Weak-Star-Neighborhood-Basis` | `WithSeminorms.hasBasis_ball`, `LinearMap.weakBilin_withSeminorms` |
| `Weak-Topology-Basis` | `TopologicalSpace.IsTopologicalBasis.induced`, `isTopologicalBasis_pi` |
| `Lebesgue-Besicovitch-Closed-Balls` | `VitaliFamily.ae_tendsto_average` |
| `Prokhorov-Theorem` (project audit of 21 November) | `isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_of_isCompact_closure` |

## Suspected errata in the sources

None has been put to an author. Each should become a `[[finding]]` in the registry.

**Ekeland and Témam**
- Proposition I.6.1 (Bishop–Phelps) is false for the empty set.
- Proposition I.5.5 prints "for all u₁, u₂ in V" where the convex set is meant.
- Proposition VI.1.5 prints the set without its subscript.
- Equation (VI.1.20) has the wrong partial derivative.
- Equations (VI.1.23) and (VI.1.24) are misprinted.
- Equation (VII.1.36) lacks a factor 1/2.
- Condition (VII.2.56) omits the bound `c₃ < 2/c₁`, without which Lemma VII.2.4 is false (`J = x²`, step 1).
- Equation (III.5.36) prints "for all p ≥ 0", against the sign convention of the footnote on p. 68.
- The printed header of Proposition III.5.2 omits hypothesis (5.12).

**Brezis**
- Proposition 11.32, formula (21), is false for a constant polynomial (the right shift on ℓ²).

**Evans and Gariepy**
- Theorem 5.9(i) is false as printed when the domain has infinite measure.

**Gomes, Pimentel and Voskanyan** (project audit of 21 November)
- Lemma 4.24 needs the section's standing assumptions `p > 1` and `θ ≥ 0`.

## Errors in notes' Fidelity sections

- `Cone-Constraint-Sets-Closed-Convex`: says the book assumes reflexive Banach spaces on p. 63; it does not.
- `Hilbert-Basis-Countable`: says Brezis extends Theorem 5.11 to complex scalars on p. 364; he does not state it.
- `Finite-Dimensional-Subspace-Complemented`: Proposition 11.4 is on p. 350, not 349–350.
- `Convolution-Uniform-Convergence-On-Compacts`, `Essential-Support`, `Kolmogorov-Riesz-Local`: each misdescribes what Brezis assumes.
- `Box-C1-Poincare-Wirtinger`: misreports the range of exponents in Evans's theorem.
- `Cylinder-Fundamental-Lemma`: calls a larger test class a weaker hypothesis.
- `Nonnegative-Function-Indicator-Series`: wrong claim about what the book's measurability covers.
- `Lusin-Theorem`, `Lusin-Continuous-Approximation`: "exact match" is wrong.
- `lean/AnalysisBase/Lp/JacobianAdjoint.lean`: the module docstring calls the polar decomposition "Theorem 3.3"; the book's number is 3.5.
- The two projected-gradient notes present an abstraction as Lemmas VII.2.3 and VII.2.4 themselves.

## Statements with undefined symbols or terms

The book of results prints only the Statement.

`Closed-Range-Theorem`, `Adjoint-Surjective-Iff-Bounded-Below` (`N(A)`, `R(A)`, `N(A)^⊥`); `Closed-Sum-Iff-Annihilator-Sum-Closed` (`G^⊥`); `Complemented-Iff-Continuous-Projection` (`R(P)`); `Compact-Operator-Spectrum` (`σ(T)`); `Convex-Coercive-Minimizer-Exists` (script P); `Fredholm-Alternative` (`⊥` as annihilator); `Finite-Codimensional-Closed-Complemented`, `Finite-Dimensional-Subspace-Complemented` ("topological complement"); `Hilbert-Uniformly-Convex-Reflexive`, `Uniformly-Convex-Quotient` ("uniformly convex"); the convolution notes (`f ⋆ g`, `tsupport`, "measure support"); `Weak-Topology-Basis` (`σ(E,E')`); `Spectral-Mapping-Spectrum` (`Q(T)`); the Hausdorff notes (no formula for `H^s`, and the convention `0^0 = 1`); two cone notes (`K*`); "pointed cone" in the book's older sense; `Lp-Sequences-Separable` ("p ∈ [0, ∞] with 1 ≤ p").

## What the audits did not do

- No auditor read the long Lean proofs. Where a statement is more general than its source, its truth rests on the auditor's own sketch and on the kernel-checked proof.
- The Sonnet auditors' passes were not independently verified. In the first four batches they passed four notes that should have failed, which the main agent held; the instructions were tightened after each.
- Codex's seat and the Gemini seat have not audited these notes, so none of them is approved yet.
