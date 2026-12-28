# Fidelity comparison: Box-Even-Reflection

Auditor: claude (Anthropic family), 2026-11-22.

## What changed since the earlier audit

The earlier FAIL was that the Lean proves only the C^1 case on a closed coordinate box while the Fidelity section presented Brezis Lemma 9.2 (for all of W^{1,p}(Q_+)) as what is formalized. The Fidelity section now says plainly that Lemma 9.2 "is not the formalized statement: the formalization covers only the C^1 case on closed boxes ... not the lemma for all of W^{1,p}", describes the lemma's domain, hypothesis and conclusion correctly, and lists the differences (box, face, C^1, explicit weak identity against C^1 tests, exact equalities, exponents including 0 ≤ p < 1, the p = 0 convention). The title and the Statement name the restriction (a box, u of class C^1 near the box). With the ruling of 22 November the objection no longer stands.

## Source premises, reconstructed before reading the Lean

Source read: Brezis (2011), Section 9.2, Lemma 9.2, printed p. 273, with the notation of Q and Q_+ on p. 272 (PDF 288, 287; text layer; PDF = printed + 15; page 273 re-opened today). Q = the set of x = (x', x_N) with norm x' < 1 and abs x_N < 1; Q_+ = Q with x_N > 0. Hypothesis: u in W^{1,p}(Q_+), 1 ≤ p ≤ infinity (weak derivatives in L^p against C_c^1 test functions). Conclusion: the reflected ũ (u(x', x_N) for x_N > 0, u(x', -x_N) for x_N < 0) lies in W^{1,p}(Q), with ‖ũ‖_{L^p(Q)} ≤ 2‖u‖_{L^p(Q_+)} and ‖ũ‖_{W^{1,p}(Q)} ≤ 2‖u‖_{W^{1,p}(Q_+)}. The proof shows that the tangential derivatives of ũ are the even reflections and the normal derivative is the odd reflection (formulas (7), (8)). So the printed result is about every W^{1,p}(Q_+) function, with factor-2 bounds.

## Statement and Lean

The Statement (a box Q = product of [a_k, b_k], a face i, a' with a'_i = 2a_i - b_i, Q' the doubled box, U its interior, u of class C^1 near each point of Q, w the even reflection, g_j the reflected derivative with sign σ_ij) gives (A) the weak identity against every φ of class C^1 near Q' with compact topological support inside U, and (B) the exact seminorm identities for every p in [0, infinity] with the stated conventions (0 at p = 0, essential supremum at infinity, factor 2^{1/p} for 0 < p < infinity, factor 1 at p = 0 and p = infinity). The Lean `box_even_reflection` agrees binder by binder: `Function.update` is the reflection, `fderiv ℝ u … (Pi.single j 1)` is the coordinate derivative, the factor is `2 ^ (1 / p.toReal)` (1 at p = 0 and p = infinity because toReal is 0 and 1/0 = 0), and the seminorms are `eLpNorm` for the restricted Lebesgue measure on closed boxes.

My proof that the Statement is true: w is continuous across x_i = a_i and equals u on the upper half and u∘R on the lower half, both of class C^1 up to the face because u is C^1 near every point of Q. Substituting y = Rx on the lower half (volume preserving) gives the integral over U of w ∂_jφ as the integral over Q of u ∂_jΘ with Θ = φ - φ∘R for j = i and Θ = φ + φ∘R for j ≠ i. Integrating by parts on Q: for j = i the boundary term at x_i = a_i vanishes since Θ = 0 there; the other boundary terms vanish by the compact support in U. So the integral of u ∂_jΘ equals minus the integral of ∂_j u Θ, which unfolds to minus the integral of g_j φ. For (B): the face is null and R preserves volume, so the integral over Q' of abs w to the power s is twice that over Q for 0 < s < infinity; for p = infinity the essential suprema over the two halves are equal; p = 0 is the displayed convention 0 = 0; for degenerate boxes both sides are 0. w and g_j are piecewise continuous, hence measurable, so eLpNorm is the honest seminorm.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n, a b with a ≤ b (closed coordinate box, possibly degenerate) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): a coordinate box where the source has the half-cylinder Q_+; named in the title and Statement, and said not to be the source's domain in the Fidelity section. |
| i : Fin n (any lower face) | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): part of the same box restriction; the choice of coordinate is a symmetry. |
| u with hu : u is C^1 near every point of Icc a b | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): C^1 functions where the source has W^{1,p}(Q_+); the Fidelity section says the lemma is for all of W^{1,p}. |
| p : ℝ≥0∞ over all of [0, infinity] | ruled | plan.md section 14 (The setting), exponents: more general than 1 ≤ p ≤ infinity; true by the argument above; the p = 0 case is a displayed convention. |
| a', w, g as let definitions | source | The reflection and derivative fields of formulas (7) and (8). |
| φ with C^1 near each point of Icc a' b | ruled | decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas): the weak identity is stated against C^1 test functions on U, which are the printed tests (Brezis p. 264, Remark 1) in the restricted setting. |
| HasCompactSupport φ and tsupport φ ⊆ interior of Icc a' b | source | φ in C_c^1(U), with the correct topological-support formulation. |
| j : Fin n | source | Index of the derivative. |
| Conclusion (A): weak identity on the interior of the doubled box | source | Formulas (7) and (8) in weak form. |
| Conclusion (B): exact identities for w and each g_j | ruled | plan.md section 14 (The setting): equalities are stronger than the printed bounds by 2; proved above. |

## Constants and witnesses

The factor 2^{1/p} is explicit and the same as the printed 2 for p = 1 and smaller than it for 1 < p ≤ infinity (equal to 1 at infinity); no other constants.

## Traps

- Junk values: fderiv of u is the true derivative at every point where it is evaluated (u is C^1 near Q), and likewise for φ near Q'; the p = 0 clause is a displayed convention (a zero seminorm), not a classical L^0 norm; the Statement states it. No integral is of a non-integrable function.
- Vacuity: satisfiable (u = 1). For a degenerate box, int Q' is empty, (A) is vacuous and (B) reads 0 = 0; the Statement says "degenerate boxes are allowed".
- Per the ruling this restricted case does not count as Lemma 9.2 for coverage, and the inventory row of Lemma 9.2 stays open. The Statement does not claim Lemma 9.2.
- Mathlib restatement: no.
- Readability: all objects are defined in the Statement; all mathematics in LaTeX; 'topological support' is defined as the closure of the nonzero set.

Verdict: PASS

Reasons: stepping stone: the restrictions (a box, C^1 near the box) are named in the title and the Statement; the Statement is true as written (proof above); the Fidelity section says what Lemma 9.2 states and that the formalization proves less. The extra exponents and exact equalities are true strengthenings.
