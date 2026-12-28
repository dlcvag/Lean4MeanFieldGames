# Admissible subsolution levels

## Premises reconstructed from Tran

In literature/books/Tran2021/chapter2-HJ.tex:1464–1484, fix a Hamiltonian on pairs of Euclidean vectors. For every positive radius it is bounded and uniformly continuous on the entire space of positions times the open momentum ball, for each position it is convex in momentum, and it tends to positive infinity in momentum uniformly over positions. A real level is admissible if there exists a globally Lipschitz real function on the whole space, zero at the origin, which satisfies the viscosity subsolution inequality off the origin. Take the infimum of all such real levels. Lines 1526–1532 give the equivalent global criterion: every such normalized subsolution is global, and any global Lipschitz subsolution becomes normalized by subtracting its value at zero. No bound on the value or prescribed Lipschitz constant is imposed. At every position, every upper test gradient must satisfy the subsolution inequality (chapter1-HJ.tex:403–406, 468–480).

## Binder comparison

Here `E` denotes real Euclidean space of dimension `n`. The last four rows give the source context used for the correspondence.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` in `globalLipschitzSubsolutions` | source (the Euclidean dimension in chapter 2, line 1529, with the zero-dimensional extension discussed below) |
| `H` in `globalLipschitzSubsolutions` | source (chapter 2, lines 1464–1469, 1529) |
| `μ : ℝ` in `globalLipschitzSubsolutions` | source (chapter 2, lines 1479, 1529) |
| `n : ℕ` in `admissibleSubsolutionLevels` | source (same Euclidean dimension, line 1482) |
| `H` in `admissibleSubsolutionLevels` | source (same Hamiltonian, lines 1475, 1482) |
| Level `μ` in the defining set comprehension | source (real level quantified in line 1482) |
| Nonemptiness of the competitor set at that level | source (existence in line 1482, using lines 1526–1532) |
| `n : ℕ` in `criticalSubsolutionLevel` | source (same Euclidean dimension, line 1482) |
| `H` in `criticalSubsolutionLevel` | source (same Hamiltonian, lines 1475, 1482) |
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

**Bodies — pass for all three.** In `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:38` membership is precisely global Lipschitz continuity together with the upper test described above. Line 46 takes the nonempty fibers of this family, and line 52 applies real `sInf` to that set of levels. The three items of the note's Statement at lines 14–18 distinguish the quantifiers correctly. In particular, the Lipschitz witness may depend on the candidate and the existence witness may depend on the level.

**Carriers — pass for all three.** The outputs are a set of pointwise real functions, a set of reals, and a real. Currying the two Euclidean arguments of the Hamiltonian preserves their roles. The definitions make sense as written also for arbitrary Hamiltonians and in dimension zero. On the singleton space the only upper gradient is zero, so the global admissible levels are exactly the reals at least `H 0 0`. Puncturing that space removes every point, so the source's equivalence of the two admissibility tests must be confined to positive dimension, as indicated by the qualification in Fidelity, line 32.

**Representatives — pass for all three.** The functions are actual pointwise functions. The admissible set uses existential membership, and the infimum depends only on that set.

**Characterization — pass for all three.** The global competitor set is exactly the one in the remark. For the source's convex coercive Hamiltonians in positive dimension the remark gives both directions of the equivalence with the pointed existence test. Subtracting the value at the origin preserves upper gradients and the Lipschitz bound. Conversely, a Lipschitz subsolution off the origin extends its inequality across the point under these assumptions (the precise library result is `lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean:185`). Hence the sets of real levels, and their infima, coincide in Tran's setting. The note defines the global family over its larger domain without asserting existence at the infimum. The Euclidean extension requires no geometric abstraction.

**Choice and junk — pass for all three.** Neither set chooses a Lipschitz constant or a particular competitor. For the real infimum the Statement explicitly records zero in both exceptional cases, in agreement with `Real.sInf_empty` and `Real.sInf_of_not_bddBelow`. Under the section assumptions a sufficiently high level admits a constant function, and all admissible levels have a common lower bound (same solution file, lines 117 and 133). For example, with the norm Hamiltonian, all nonnegative levels admit the zero function, and at a differentiability point of a Lipschitz competitor its gradient must have norm at most the level, excluding negative levels. This gives a genuine critical value of zero. The definitions use no integral, derivative operator or division.

The current-export coherence check reported 1,129 notes, zero problems and no argument-free proposition warnings. Manual inspection of the definitions above found parameterized predicates throughout. The specification move is recorded in `docs/SPEC_CHANGES.md:771`.

Verdict: PASS
