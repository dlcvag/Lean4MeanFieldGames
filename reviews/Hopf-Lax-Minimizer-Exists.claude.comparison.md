# Hopf-Lax-Minimizer-Exists: Claude fidelity audit

Verdict: PASS. The Lean states that for t > 0 the Hopf–Lax value is the least element of {tL((x − y)/t) + g(y) : y ∈ ℝⁿ}, so the infimum is a minimum. That is the claim Evans leaves as an exercise at the end of Theorem 4 (step 3), and that (21) writes as "min". The hypotheses are Evans's standing (11), (12) and (20). Nothing is excess and the real `iInf` is never junk.

Auditor: Claude (Anthropic seat). Declaration: `PDEBase.HamiltonJacobi.hopfLax_isLeast` (`lean/PDEBase/HamiltonJacobi/HopfLaxValue.lean:121`). No challenge.

## Premises from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.3.2, printed pp. 120–124 (text extraction).

- Standing: (11) L : ℝⁿ → ℝ convex, (12) L(v)/|v| → +∞ as |v| → ∞, and "convexity implies L is continuous". (19) concerns H (smooth, convex, superlinear) and is not involved in this claim. (20) g is Lipschitz. n ≥ 1.
- Theorem 4 (p. 123): for x ∈ ℝⁿ and t > 0, u(x, t) = min_y { tL((x − y)/t) + g(y) } (21). Step 3 of the proof (p. 124): "leave it as an exercise to prove that the infimum above is really a minimum".
- Quantifiers: for all L, g as above, all x, and all t > 0, there is a minimizer y₀.

## Source against note

The note states the min claim for L convex and superlinear and g K-Lipschitz, which is Evans's exact setting for this claim. The note's Fidelity remark that Evans "assume[s] L is smooth" is slightly off: Evans's standing smoothness is on H (19), and for L he assumes only (11)–(12). This does not change the statement, since the Lean assumes neither. The coercivity proof idea is correct.

## Note against Lean

```lean
theorem hopfLax_isLeast {n} {L g} {K : NNReal}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g)
    (x) {t : ℝ} (ht : 0 < t) :
    IsLeast (Set.range fun y => t * L (t⁻¹ • (x - y)) + g y) (hopfLax L g x t)
```

`IsLeast S a` means a ∈ S and a is a lower bound of S. So this says both the attainment and the lower bound, which is the meaning of "u(x, t) = min_y …". Since t > 0, `hopfLax L g x t` is the `iInf` branch.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | ℝⁿ. n = 0 is harmless, since the range is a singleton |
| `L : EuclideanSpace ℝ (Fin n) → ℝ` | source | the Lagrangian |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source | the initial datum |
| `K : NNReal` | typing | the Lipschitz constant whose existence (20) asserts |
| `hL : ConvexOn ℝ Set.univ L` | standing | (11) |
| `hs : Superlinear L` | standing | (12). The filter `comap norm atTop` is |q| → ∞ |
| `hg : LipschitzWith K g` | standing | (20) |
| `x : EuclideanSpace ℝ (Fin n)` | source | "x ∈ ℝⁿ" |
| `t : ℝ`, `ht : 0 < t` | source | "t > 0" |

Definitions: `hopfLax` (Spec, `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean`) is (21) with `iInf` for t > 0. `Superlinear` is (12). Both are faithful.

## Constants and witnesses

The minimizer y₀ depends on L, g, x and t, as in the source. No constant appears in the conclusion.

## Vacuity and junk values

`t⁻¹` is a true reciprocal since t > 0. The `IsLeast` conclusion certifies that the `iInf` equals an attained value, so a junk value 0 is impossible. In `Superlinear`, the division by ‖q‖ = 0 is excluded eventually along the filter. The hypotheses are satisfiable (L = ½|q|², g = 0).
