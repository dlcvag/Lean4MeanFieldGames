# Hopf-Lax-Value-Function: Claude fidelity audit

Verdict: PASS. The Lean statement is Evans's Theorem 4 of §3.3.2 (equations (17) and (21)), stated for curves in C¹([0, t]; ℝⁿ), with the infimum shown to be attained and the interval integrability of every running cost made explicit. Dropping Evans's standing smoothness of L is a true generalization (the proof uses only convexity and superlinearity, as Evans's own proof does). No binder is excess, and no junk value can enter.

## Premises, from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.3.1–3.3.2, printed pp. 115–124.

- Standing in §3.3.1 (p. 115): L is a given smooth function (there on ℝⁿ × ℝⁿ; from §3.3.2 on, L = L(v)).
- §3.3.2 (11), (12), p. 120: L : ℝⁿ → ℝ is convex and L(v)/|v| → +∞ as |v| → ∞. Evans notes that convexity implies continuity.
- (19), p. 123: "Recall we are assuming H is smooth", H convex and superlinear (H = L*). (20): g : ℝⁿ → ℝ is Lipschitz continuous.
- (17), p. 123: u(x, t) := inf { ∫₀ᵗ L(ẇ(s)) ds + g(w(0)) : w(t) = x }, the infimum over all C¹ functions w.
- Theorem 4, p. 123: for x ∈ ℝⁿ and t > 0, u(x, t) = min_{y ∈ ℝⁿ} { t L((x − y)/t) + g(y) }. The proof (p. 124) uses straight lines for one inequality and Jensen for the other, and leaves attainment of the min to the reader.
- Quantifiers: x ∈ ℝⁿ and t > 0 fixed, n ≥ 1 implicitly. The conclusion depends on nothing but L, g, x, t.

## Comparison of source and note

The note states the set 𝒜(x, t) of augmented actions over C¹ curves on [0, t] ending at x, and claims (a) every running cost L(ẇ) is interval integrable, (b) the Hopf–Lax value is the least element of 𝒜(x, t), (c) inf 𝒜 = u. (b) is Evans's (17) = (21) together with attainment of the infimum in (17) by a straight line, which Evans's step 1 provides once the y-minimum exists; (c) is (17) = (21) itself. The Fidelity section discloses the dropped smoothness of L and the case n = 0. Nothing is restricted or lost; the note is stronger than Evans (attainment, explicit integrability).

The note says Evans's §3.3.2 standing assumptions make L smooth. Evans states L smooth in §3.3.1 and H smooth in (19); either way the Lean drops a smoothness hypothesis, so the disclosed direction is right.

## Comparison of note and Lean

`hopfLax_value_function` (in `lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean`) uses `hopfLax` and `Superlinear` from `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean`:

- `hopfLax L g x t = if 0 < t then ⨅ y, t * L (t⁻¹ • (x - y)) + g y else g x`. Under `0 < t` this is the real `iInf` of Evans's (21). A real `iInf` of a set unbounded below is junk (0), but the conclusion `IsLeast … (hopfLax L g x t)` asserts that this value is itself an action value and a lower bound of all of them, so it is pinned to the true minimum whatever the junk convention.
- `Superlinear L := Tendsto (fun q => L q / ‖q‖) (comap norm atTop) atTop`, which is Evans's (12). For n = 0, `comap norm atTop = ⊥` and the hypothesis is vacuous, but the conclusion is still true (one point, constant curves), as the note says.
- Curves are `w : ℝ → EuclideanSpace ℝ (Fin n)` with `ContDiffOn ℝ 1 w (Icc 0 t)` and `w t = x`; the velocity is `derivWithin w (Icc 0 t) s`. With t > 0, `Icc 0 t` has unique derivatives, so this is the genuine one-sided/two-sided derivative and depends only on w on [0, t]. Values of w off [0, t] are irrelevant to the action. This matches "C¹ functions w(·)" on [0, t].
- The interval integral `∫ s in 0..t, L (derivWithin w (Icc 0 t) s)` could be junk 0 for a non-integrable integrand, but the first conjunct proves integrability for every admissible curve (L is continuous, being convex on finite-dimensional space, and the derivative is continuous on [0, t]). The `sInf` of the set is not junk because the `IsLeast` conjunct shows the set is nonempty and bounded below.

Vacuity: L(q) = ‖q‖²/2, g = 0, K = 0 satisfy every hypothesis for any n.

## Binders

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `n : ℕ` | standing | Evans's dimension; n = 0 allowed and harmless |
| `L : EuclideanSpace ℝ (Fin n) → ℝ` | source | (11)–(12) |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source | (20) |
| `K : NNReal` | typing | Lipschitz constant needed to state `LipschitzWith` |
| `hL : ConvexOn ℝ Set.univ L` | source | (11) |
| `hs : Superlinear L` | source | (12) |
| `hg : LipschitzWith K g` | source | (20) |
| `x : EuclideanSpace ℝ (Fin n)` | source | Theorem 4, x ∈ ℝⁿ |
| `t : ℝ` | source | Theorem 4 |
| `ht : 0 < t` | source | Theorem 4, t > 0 |

Dropped hypotheses: smoothness of L (standing in §3.3.1) and of H ((19)). Dropping them generalizes; the proof sketch is the note's (continuity from convexity gives integrability; Jensen plus the fundamental theorem of calculus gives the lower bound; existence of a y-minimizer from superlinearity and Lipschitz g, and the straight line through it, gives attainment), and none of it uses smoothness. Evans's own proof uses none either.

## Constants and witnesses

The conclusion concerns the single number `hopfLax L g x t`, depending only on L, g, x, t; the minimizing curve is existential inside `IsLeast`. This matches the source.

## Readability and known traps

Every hypothesis is standard mathematical language. No `fderiv` junk (derivatives are `derivWithin` on a set with unique derivatives), no division by zero (`t⁻¹` with t > 0), no `Classical.choose` in the statement. No challenge exists (none is expected, per the task).
