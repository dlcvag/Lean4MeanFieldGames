# Fidelity comparison: Isoperimetric-Inequality

Auditor: codex. Date: 2026-11-24.

## Source premises reconstructed before reading the note body or Lean

Source checked: `literature/books/foundations/EvansGariepy2015.pdf`, Definition 5.1, printed p. 194, and Theorems 5.10(i), 5.11(i), printed pp. 216–218. The bibliography key `evansgariepy2015` resolves to the revised 2015 Evans–Gariepy book. Section 5.1 fixes an open subset U of Euclidean R^n. A BV function is an L1(U) function whose supremum of ∫ f div φ over compactly supported C1 vector fields φ with pointwise Euclidean norm at most 1 is finite. Functions are not identified modulo almost-everywhere equality in the source, though this supremum is invariant under such equality. A Lebesgue measurable set has finite perimeter when its indicator is BV. The total variation measure's mass is the corresponding supremum.

Theorem 5.11 assumes a bounded set E of finite perimeter in R^n. Its part (i) asserts |E|^(1−1/n) ≤ C1 ‖∂E‖(R^n). The constant is the dimensional Sobolev constant in Theorem 5.10(i), ultimately Theorem 4.8; it is chosen before E and cannot depend on E. The exponent n/(n−1) in those antecedents gives the standing range n ≥ 2. All eligible E are universally quantified; boundedness, finite perimeter and Lebesgue measurability are premises, and there is no assumption of smooth boundary, connectedness or positive measure. The empty set must be included. Part (ii), the relative inequality on balls, is a separate statement and is not required of part (i).

## Comparison after the source-first record

Verdict: PASS

The source theorem, the note, and the Lean/challenge agree on the global isoperimetric inequality in dimension d ≥ 2, with a constant chosen uniformly before the set. The Borel representative convention is disclosed and loses no bounded Lebesgue-measurable set modulo null sets. The perimeter definition has the correct Euclidean test-field bound, genuine differentiability and integrable pairings on this theorem's domain.

### Binder and hypothesis inventory

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Euclidean ambient dimension in Evans–Gariepy. |
| `hd : 2 ≤ d` | standing | Theorem 4.8 assumes 1 ≤ p < d; using p=1 in Theorem 5.10(i) gives d≥2. |
| Existential `C₁ : ℝ` | source | The dimensional Sobolev constant, selected before all sets. |
| `0 < C₁` | source | A positive Sobolev constant can be chosen, and Theorem 4.8's bound is dimensional. |
| Universal `S : Set (E d)` | source | The arbitrary bounded finite-perimeter set E of Theorem 5.11(i). |
| `MeasurableSet S` | ruled | Borel representatives instead of completed-Lebesgue measurable sets: the owner's restriction decision in plan.md section 7 (22 November 2026), explicitly named in the note's Statement and Fidelity; equivalence on this domain is proved below. |
| `Bornology.IsBounded S` | source | Explicit boundedness premise of Theorem 5.11. |
| `variation univ (S.indicator 1) < ⊤` | source | Finite perimeter from Definition 5.1; L1 integrability follows from the preceding two hypotheses. |
| `x : E d` in the characteristic function | typing | The point argument of the constant-one function and its indicator. |
| `φ : UnitField d univ` in `variation` | source | All compactly supported C1 vector test fields with pointwise norm ≤1 in Definition 5.1. |
| `UnitField.val : E d → E d` | source | Euclidean vector-valued test field. |
| `UnitField.regular : ContDiff ℝ 1 val` | source | C1 regularity of the test. |
| `UnitField.compact : HasCompactSupport val` | source | Compact support. |
| `UnitField.inside : tsupport val ⊆ univ` | typing | Automatic on the whole-space domain; for a general open domain this is the Cc containment condition. |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | source | Pointwise Euclidean norm bound in the variational definition. |
| `x : E d` in that bound | source | Every point, not merely almost every point, for continuous tests. |
| `x : E d` in the divergence pairing integral | typing | Integration variable. |
| `i : Fin d` in `div` | standing | All d Cartesian directions in the Euclidean divergence. |
| `y : E d` in each coordinate function of `div` | typing | Argument of the component function whose derivative is taken. |

`E d` is the abbreviation `EuclideanSpace ℝ (Fin d)`, with its Euclidean norm and canonical Lebesgue measure. There is no field saying the desired inequality already holds. `ScalarTest`, `MemBV`, and `HasBVGradient` are not bundles assumed by this target; `UnitField` is its only project-defined bundle and all five fields are listed above. The dimension/domain parameters of UnitField are the existing d and fixed `univ`, not additional hypotheses.

### Source against note and representative convention

Theorem 5.11(i) gives exactly the power 1−1/d and whole-space perimeter; the note makes the antecedent dimension requirement explicit. Theorem 4.8 (printed p.162) says the Sobolev constant depends only on p and d, so setting p=1 gives only d-dependence. The theorem's quantifier order `∀ d, 2≤d → ∃ C₁>0, ∀ S, ...` enforces this; it cannot choose C₁ after seeing S, its diameter, mass, or perimeter. No sharp numerical constant is claimed.

The source uses Lebesgue measurable sets whereas the note explicitly says bounded Borel measurable sets and explains the convention in Fidelity. For any bounded Lebesgue measurable S, choose a Borel representative T equal to S a.e., then intersect T with a closed ball containing S. This yields a bounded Borel representative with unchanged measure and characteristic function a.e. Every test pairing, and hence its supremum, is unchanged. Therefore the Borel formulation recovers the source inequality for every original set. This verifies rather than assumes the note's explanation. There is no unsupported extension to arbitrary outer-measurable sets.

The source's relative inequality is part (ii); its omission from this explicitly global part (i) is not a weak-target substitution. No smooth-boundary premise is added.

### Note against Lean and semantic checks

The target at `Challenges/AnalysisBase/BoundedVariation/IsoperimetricInequalities.lean` and theorem at `lean/AnalysisBase/BoundedVariation/IsoperimetricInequalities.lean` have identical signatures. The note correctly says the inequality is in [0,∞]. `ENNReal.ofReal C₁` represents a strictly positive finite real constant, so it cannot be zero by truncation or infinite. The exponent is the real number `1 - 1 / (d : ℝ)`, not natural-number subtraction or integer division. Since d≥2, its denominator is nonzero and its exponent is strictly positive. The proof obtains C₁ from the BV Sobolev inequality, then introduces S and establishes integrability of its indicator before applying it.

For the definitions used here: **body PASS** (variation is the supremum of the correct divergence pairings); **carrier PASS** (Euclidean fields, not a coordinate sup-norm substitute, and extended nonnegative values); **representative independence PASS** (a.e.-equal indicators give equal integrals for every test and equal suprema); **characterization PASS on this theorem's domain** (the signed supremum equals the nonnegative supremum because the zero test is allowed and −φ is allowed; `ofReal` truncation cannot alter it); **arbitrary-choice independence PASS** (no chosen optimizer, `Classical.choose`, finite-dimension fallback or zero fallback for an infinite supremum). The supremum is taken in ENNReal, a complete lattice, so it really is ∞ when unbounded. These are semantic checks of the definitions used, not a standalone approval of their behavior outside the theorem's domain.

### Vacuity, junk values, readability and known traps

The empty set satisfies every hypothesis and gives 0≤0; a Euclidean ball gives a nontrivial positive-volume finite-perimeter instance. Bounded Borel sets have finite volume, so their indicator belongs to L1. For every admitted C1 compactly supported test field, divergence is continuous and compactly supported, thus bounded; multiplying by the indicator is integrable. Therefore the Bochner integral's zero fallback does not manufacture a perimeter here. C1 regularity ensures every `fderiv` in `coordDeriv` is genuine. The `tsupport ⊆ Ω` condition is explicitly present in UnitField, and Ω is univ, so there is no confusion between compact support in an ambient space and support contained in a proper open domain.

The condition of finite variation rules out ∞ on the right; finite volume rules out ∞ on the left. There is no division by zero or ∞−∞ convention. d=1 is intentionally outside the Sobolev exponent used in the source; an endpoint is not silently dropped from this source theorem. The real scalar indicator involves no unstated vector-target assumption. Nothing asserts L∞ duality or weak compactness of bounded L1 sets. All hypotheses admit the ordinary mathematical reading given in the note.

### Mechanical checks and scope

Read-only `python3 tools/mfg.py coherence` reported no warning for this statement or its definition closure, including no zero-argument Prop warning. Its only failures were stale generated book editions, and its three open-task warnings concerned other notes. I checked the cited PDF text and visually inspected printed p.217; the source identity, exponent, and boundedness premise agree. No other system's comparison was read. No build or new kernel check was run; this is a fidelity audit against the inspected files.
