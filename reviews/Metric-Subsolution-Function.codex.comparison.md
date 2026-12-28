# The two-point metric subsolution function

## Premises reconstructed from Tran

In literature/books/Tran2021/chapter2-HJ.tex:1464–1469 the Hamiltonian on Euclidean position and momentum space is bounded and uniformly continuous on each positive-radius momentum strip, convex in momentum for every position, and coercive uniformly in position. Lines 1472–1484 define the critical value as the infimum of the real levels admitting a globally Lipschitz subsolution with value zero at zero and the subsolution inequality off zero. Lines 1526–1532 identify admissibility with existence of a global Lipschitz subsolution. At any real level at or above that critical value, and for every ordered pair of positions, take the supremum over all global Lipschitz viscosity subsolutions at that same level of the value at the first position minus the value at the second (lines 1621–1631). No competitor is required to vanish at either point. The second position is the vertex. Chapter 1, lines 403–406 and 468–480, identifies the test as the upper-contact inequality at every position for every upper test gradient.

## Binder comparison

Here `E` denotes real Euclidean space of dimension `n`. The last four rows give the source context used for the correspondence.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | source (Euclidean dimension in chapter 2, line 1623, with the singleton extension below) |
| `H` | source (chapter 2, lines 1464–1469, 1529) |
| `μ : ℝ` | source (chapter 2, line 1622, with the extension to all real levels in the Statement) |
| Evaluation point `x : E` | source (chapter 2, lines 1623–1625) |
| Vertex `y : E` | source (chapter 2, lines 1623–1625) |
| `μ ≥ μ_*` in the printed definition | source (line 1622, a domain condition for Tran's real supremum) |
| Competitor `v : E → ℝ` | source (chapter 2, lines 1526–1532 and 1625) |
| Lipschitz witness `K : ℝ≥0` for this competitor | source (the meaning of global Lipschitz continuity in line 1625) |
| `LipschitzWith K v` | source (line 1625, one constant for every pair of points in the space) |
| Global viscosity subsolution condition for `v` | source (lines 1526–1532) |
| Test position `z : E` | source (chapter 1, lines 477–480) |
| `z ∈ Set.univ` | source (chapter 2, line 1529, every position is tested) |
| Momentum `p : E` at the test position | source (chapter 1, lines 477–480) |
| `p ∈ frechetSuperdiffWithin Set.univ v z` | source (chapter 1, lines 392–399 and 477–480) |
| Test tolerance `ε : ℝ` | typing (epsilon formulation of the upper limit in chapter 1, line 396) |
| `0 < ε` | typing (positive tolerance for that upper limit) |
| Nearby position in the eventual inequality | source (variable tending to the test position in chapter 1, line 396) |
| Scalar state slot of `fun z _ p => H z p - μ` | typing (the general static operator takes a state value, absent from this equation) |
| Euclidean normed additive group instance for the relative superdifferential | typing (canonical on `E = EuclideanSpace ℝ (Fin n)`) |
| Real inner product instance for the relative superdifferential | typing (the Euclidean dot product in chapter 1, line 396) |
| `bdd_ball` in the source regime | standing (chapter 2, line 1467, bounded range on every positive-radius strip) |
| `uc_ball` in the source regime | standing (chapter 2, line 1467, uniform continuity on each strip) |
| `coercive` in the source regime | standing (chapter 2, line 1469, uniform growth in momentum) |
| Convexity of each momentum slice in the source regime | standing (chapter 2, line 1468) |

The relative superdifferential on the whole space uses the ordinary neighborhood filter. Its upper bound holds for every positive tolerance at all sufficiently nearby points. At the contact point itself both increments vanish, so including that point leaves Tran's upper-limit test unchanged. The static predicate tests the operator at each such supergradient, and subtracting the level gives exactly the required inequality. Lipschitz continuity supplies the continuity required in Chapter 1. See `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49` and line 73. No project structure is an input to these definitions. The contextual hypothesis on the Hamiltonian, when used in supporting results, has fields `bdd_ball`, `uc_ball`, and `coercive` (same file, line 111). Convexity is a separate assumption.

## Definition verdicts

**Body — pass.** At `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:59`, the set image is taken by a single map sending each competitor to its value at the first point minus its value at the second. Both evaluations use the same competitor. Its domain is the whole competitor set from line 38, without a prescribed value at the vertex.

**Carrier — pass.** The result is a real, with the convention for an empty or unbounded image explicitly in the Statement at lines 14–18. The positions are vectors in the same finite-dimensional Euclidean space. For dimension zero the two positions coincide and the formula always gives zero, including when the family is empty.

**Representatives — pass.** The inputs are pointwise functions. Adding any constant preserves the viscosity test and the Lipschitz property and leaves the pointwise difference unchanged.

**Characterization — pass.** Definition 2.44 uses this exact image and order of arguments. When the level is admissible and the section's coercivity holds, the image is nonempty and each element is at most a common Lipschitz constant times the distance between the two points (chapter 2, lines 1504–1517, and `lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean:239`). The real supremum then exists uniquely. For the norm Hamiltonian at level one this gives Euclidean distance: every competitor is 1-Lipschitz, and distance from the vertex realizes the bound. At the critical endpoint the definition still uses the same formula. The note's Fidelity distinguishes its definition from library results requiring admissibility. In Tran's positive-dimensional setting, one can justify endpoint admissibility by taking levels decreasing to the infimum, normalizing their subsolutions at zero, using a common Lipschitz bound at the largest level to extract a locally uniformly convergent subsequence, and applying stability of the viscosity inequality.

**Arbitrary choice and junk — pass.** No maximizing function is selected. Mathlib's `Real.sSup_empty` and `Real.sSup_of_not_bddAbove` give the two zero defaults in the Statement. Both matter in the stated larger domain. At negative levels for the norm Hamiltonian no Lipschitz competitor exists. For the identically zero Hamiltonian on the line at level zero, all affine functions are competitors, so their values at 1 minus their values at 0 are unbounded above. Nothing in the Statement treats the number returned in either case as an actual least upper bound. There is no use of `fderiv`, division or integration.

The current-export coherence check reported 1,129 notes, zero problems and no argument-free proposition warnings. Manual inspection of the definitions above found parameterized predicates throughout. The specification move is recorded in `docs/SPEC_CHANGES.md:771`.

Verdict: PASS
