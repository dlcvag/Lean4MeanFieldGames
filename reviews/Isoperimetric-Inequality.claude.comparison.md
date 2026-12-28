# Isoperimetric-Inequality: Claude comparison

Verdict: PASS. The Lean statement is Evans-Gariepy Theorem 5.11(i) for Borel representatives in dimension d >= 2, with the constant chosen before the set, so it depends only on d. The perimeter is the source's variational supremum with C^1_c unit fields, so no junk value enters, and the hypotheses are satisfiable (any closed ball).

## Premises (from the source)

Source: Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. 2015, `literature/books/foundations/EvansGariepy2015.pdf`, Theorem 5.11(i), printed p. 217.

- E is a bounded set of finite perimeter in R^n. By Definition 5.1(ii) (p. 198) this means E is L^n-measurable and chi_E in BV(R^n): chi_E in L^1 and sup { int chi_E div phi : phi in C^1_c(R^n; R^n), |phi| <= 1 } < infinity. This supremum is ||dE||(R^n).
- Conclusion: L^n(E)^{1 - 1/n} <= C_1 ||dE||(R^n).
- C_1 is the constant of Theorem 5.10(i) and of Theorem 4.8 (Gagliardo-Nirenberg-Sobolev with p = 1). Theorem 4.8 assumes 1 <= p < n, so p = 1 needs n >= 2, and 1* = n/(n-1) is only defined then. C_1 depends only on n (p = 1 fixed). It is quantified before E.
- Quantification: there exists C_1 (depending on n) such that for every bounded set E of finite perimeter the inequality holds.

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/BoundedVariation/IsoperimetricInequalities.lean`, line 61) and challenge (`Challenges/AnalysisBase/BoundedVariation/IsoperimetricInequalities.lean`, line 24) are character-for-character the same statement:

`∃ C₁ : ℝ, 0 < C₁ ∧ ∀ S : Set (E d), MeasurableSet S → Bornology.IsBounded S → variation univ (S.indicator 1) < ⊤ → volume S ^ (1 - 1 / (d : ℝ)) ≤ ENNReal.ofReal C₁ * variation univ (S.indicator 1)`.

- `E d = EuclideanSpace ℝ (Fin d)`, whose `volume` is Lebesgue measure and whose norm is Euclidean, so `UnitField`'s bound `‖φ x‖ ≤ 1` is the source's |phi| <= 1.
- `variation univ u = ⨆ φ : UnitField d univ, ofReal (∫ u * div φ)`. `UnitField` requires `ContDiff ℝ 1`, `HasCompactSupport`, `tsupport ⊆ univ` (trivial) and the bound: exactly C^1_c(R^n; R^n), |phi| <= 1. `div` is the sum of coordinate derivatives via `fderiv`, which is genuine since the field is C^1. The `ofReal` truncation does not change the supremum: phi = 0 gives 0, and phi -> -phi flips the sign, so the supremum of ofReal equals ofReal of the source's supremum.
- Junk integrals: for S bounded and measurable, chi_S * div phi is bounded, measurable and compactly supported, hence integrable, so `∫` is the genuine integral.
- The exponent `1 - 1/(d:ℝ)` is a real exponent in (0, 1) for d >= 2, and `volume S < ⊤` because S is bounded, so the ENNReal power is the ordinary one. The right side is in [0, ⊤) by the finite-perimeter hypothesis. No division by zero (d >= 2).
- Integrability of chi_S, part of "chi_E in BV", is not a hypothesis, but it follows from boundedness and measurability, so nothing is lost.
- Borel versus Lebesgue measurability: Mathlib's `MeasurableSet` on `E d` is Borel. Any Lebesgue measurable E differs from a Borel set S by a null set; `volume`, the integrals defining `variation`, and boundedness (take S a Borel subset of E with E \ S null, which is bounded because E is) are unchanged, so the Borel statement implies the source's. The note records this.
- Constants: C₁ is existential before S, depending only on d, as in the source. Naming it as "the" C_1 of Theorem 4.8 is replaced by existence, which is the same mathematical content. Requiring 0 < C₁ is harmless (enlarge C₁).
- Note against Lean: the note's Statement says exactly this, with d >= 2, Borel sets, V_E(1_S) < infinity, inequality in [0, infinity]. Fidelity cites the source and lists the three differences honestly. The Statement is true as mathematics without relying on Lean conventions.
- Vacuity: S = closed unit ball is bounded, Borel, with finite perimeter (the divergence theorem gives variation = surface area), so the hypotheses are satisfiable.
- Weak target: this is the full Theorem 5.11(i), not a weaker lemma.

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `d : ℕ` | source | the dimension n |
| `hd : 2 ≤ d` | standing | Theorem 4.8 and Definition 4.7 assume 1 <= p < n, here p = 1; 1* = n/(n-1) needs n >= 2 |
| `C₁ : ℝ` with `0 < C₁` (existential) | source | the constant C_1, depending only on n |
| `S : Set (E d)` | source | the set E |
| `MeasurableSet S` | source | Definition 5.1(ii): E is L^n-measurable; Borel representative, equivalent as argued above |
| `Bornology.IsBounded S` | source | "bounded set" |
| `variation univ (S.indicator 1) < ⊤` | source | "finite perimeter", Definition 5.1(ii) |
| `UnitField.val` | source | phi in C^1_c(R^n; R^n) |
| `UnitField.regular : ContDiff ℝ 1` | source | C^1 |
| `UnitField.compact : HasCompactSupport` | source | compact support |
| `UnitField.inside : tsupport ⊆ univ` | typing | trivial for U = R^n |
| `UnitField.bound : ‖val x‖ ≤ 1` | source | ‖phi‖ <= 1 |

## Constants and witnesses

C₁ may depend on d only; it is chosen before S. This matches the source.

## Mechanical warnings

No `Prop`-valued definition with no arguments appears in the closure.
