# Hopf-Lax-Ae-Solution: Claude fidelity audit

Verdict: PASS. The Lean states Evans §3.3.2 Theorem 6 in full. The Hopf–Lax function u is Lipschitz on ℝⁿ × [0, ∞). At a.e. (x, t) with t > 0 it is Fréchet differentiable with gradient p and time derivative u_t satisfying u_t + H(p) = 0. And u = g at t = 0. The hypotheses are Evans's standing ones (19)–(20), minus smoothness of H, which the result does not need. The pair (H, L) is parametrized from H, which is equivalent by Evans's Theorem 3. No hypothesis is excess and no junk value enters.

Auditor: Claude (Anthropic seat). Declaration: `PDEBase.HamiltonJacobi.hopfLax_ae_solution` (`lean/PDEBase/HamiltonJacobi/HopfLaxSolution.lean:436`). No challenge.

## Premises from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.3.2, printed pp. 120–128 (text extraction).

- Standing assumptions. (11)–(12): L : ℝⁿ → ℝ is convex and superlinear, L(v)/|v| → +∞. (13)–(14): H = L*. Theorem 3: H is then convex and superlinear, and L = H*. (19), p. 123: "H is smooth, H is convex and lim H(p)/|p| = +∞". (20): g : ℝⁿ → ℝ is Lipschitz. Here n ≥ 1.
- (21) Hopf–Lax formula: u(x, t) = min_y { tL((x − y)/t) + g(y) } for t > 0.
- Lemma 2 (p. 126): u is Lipschitz on ℝⁿ × [0, ∞) and u = g on t = 0.
- Theorem 6 (p. 128): u defined by (21) is Lipschitz continuous, differentiable a.e. in ℝⁿ × (0, ∞), and solves u_t + H(Du) = 0 a.e. in ℝⁿ × (0, ∞) and u = g on t = 0.
- Quantifiers: for all H, g satisfying the standing hypotheses, there is a Lipschitz constant (depending on H and g), and for a.e. (x, t) the equation holds.

## Source against note

The note gives H as primitive and L as H's Fenchel conjugate. By Evans's Theorem 3, the pairs (L, H = L*) with L convex and superlinear are exactly the pairs (H, L = H*) with H convex and superlinear, so nothing is lost. The note drops "H smooth". Theorem 6 follows from Lemma 2, Rademacher and Theorem 5, and none of them uses smoothness of H. The Lean proof confirms this generalization, so it is true. The three conclusions match Theorem 6. The note's added remark that Lipschitz continuity on the closed half-space, together with u(·, 0) = g, encodes continuous attainment of the data is correct.

## Note against Lean

The Lean conclusion is:

- `∃ C, LipschitzOnWith C (fun z => hopfLax L g z.1 z.2) {z | 0 ≤ z.2}`;
- `∀ᵐ z, 0 < z.2 → ∃ p ut, HasFDerivAt (…) ((innerSL ℝ p).coprod (ut • id)) z ∧ ut + H p = 0`;
- `∀ x, hopfLax L g x 0 = g x`.

Here L is `fun q => (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal`. The derivative `(v, τ) ↦ ⟪p, v⟫ + ut τ` says Du = p and u_t = ut. The `volume` on `EuclideanSpace ℝ (Fin n) × ℝ` is the product Lebesgue measure. The Lipschitz constant uses the product (max) metric, which is equivalent to the Euclidean metric on ℝⁿ⁺¹ up to a factor √2, so "∃ C" means the same thing.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | ℝⁿ. n = 0 is admitted, and the statement is still true there (u(0, t) = g(0) − tH(0)) |
| `H : EuclideanSpace ℝ (Fin n) → ℝ` | source | Evans's H, real-valued |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source | the initial datum |
| `K : NNReal` | typing | the Lipschitz constant that "g Lipschitz" asserts exists |
| `hH : ConvexOn ℝ univ H` | standing | (19), and Theorem 3 (i) |
| `hs : Superlinear H` | standing | (19). `Superlinear` is `Tendsto (fun q => H q / ‖q‖) (comap norm atTop) atTop`, which is exactly lim_{|p|→∞} H(p)/|p| = +∞ |
| `hg : LipschitzWith K g` | standing | (20) |
| `L := (conjugate H ∘ innerSL).toReal` (let-binding) | standing | L = H* (Theorem 3 (ii), (15)). It is finite under hH and hs, so `toReal` returns the true value |

Definitions used:
- `hopfLax L g x t` is `if 0 < t then ⨅ y, t * L (t⁻¹ • (x − y)) + g y else g x`. For t > 0 this is (21), with `iInf` in place of min. The infimum is bounded below and attained (Hopf-Lax-Minimizer-Exists), so the real `iInf` is the true minimum. The t ≤ 0 branch is only the initial condition at t = 0 (values at t < 0 enter nothing in the statement). It is not a choice that the conclusion relies on vacuously, because the Lipschitz claim on {t ≥ 0} ties it to the t > 0 values.
- `conjugate f p = ⨆ x, (p x : EReal) − f x`, which is the Fenchel/Legendre transform (13) in EReal.

## Constants and witnesses

C depends on H and g (through K, and L's growth), as in Lemma 2. The witnesses p and ut depend on the point z. They are the derivative, so they are unique.

## Vacuity and junk values

There is no bare `fderiv` or `deriv`: `HasFDerivAt` asserts differentiability. `EReal.toReal` would return 0 at ±∞, but the conjugate is finite here (it is > −∞ since H is real, and < +∞ by superlinearity). The real `iInf` would be 0 if unbounded below, but it is bounded below. {t > 0} has positive measure. The hypotheses are satisfiable (H = ½|p|², g = 0). The target is the full theorem, not a weaker lemma.
