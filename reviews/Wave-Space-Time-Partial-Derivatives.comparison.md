# Audit comparison: `Wave-Space-Time-Partial-Derivatives`

Verdict: PASS

## Source reconstruction

From Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §2.4.3, pp. 82–84:

For a classical $C^2$ solution $u(x, t)$ of the 1D wave equation on a space-time domain $s \subseteq \mathbb{R} \times \mathbb{R}$ (such as a closed rectangle $[a, b] \times [0, T]$ or the upper half-plane $\mathbb{R} \times [0, \infty)$), $u_x(x, t)$ and $u_t(x, t)$ denote the spatial and temporal partial derivatives (one-sided in time at $t = 0$, or along the boundary of the rectangle).

## Definition verdicts

1. **Body:** PASS. `waveDx u s p := fderivWithin ℝ u s p (1, 0)` and `waveDt u s p := fderivWithin ℝ u s p (0, 1)`. Whenever `u` is differentiable within `s` at `p` and `UniqueDiffWithinAt ℝ s p` holds, these are the exact spatial and temporal partial derivatives $u_x(p)$ and $u_t(p)$ (one-sided at the boundary of $s$).
2. **Carrier or type:** PASS. `(u : ℝ × ℝ → ℝ) → (s : Set (ℝ × ℝ)) → (p : ℝ × ℝ) → ℝ`, matching the 1D space-time setting `(x, t) ∈ ℝ × ℝ`.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear.
4. **Characterization vs. consistency:** PASS. Exact definition of classical partial derivatives within a domain $s$ in Evans §2.4.3 on every domain with unique derivatives (such as closed rectangles with nonempty interior or the half-plane $\mathbb{R} \times [0, \infty)$).
5. **Arbitrary choice / junk values:** PASS. `fderivWithin` returns `0` where `u` is not differentiable within `s` at `p`, and chooses an arbitrary derivative via `Classical.choose` where `UniqueDiffWithinAt ℝ s p` fails (e.g., on a 1D line $s = \{(x, 0)\}$). Both behaviors are standard for Mathlib's `fderivWithin`, are explicitly and honestly documented in the note (including the line counterexample), and never occur in the library's wave theorems, which assume $C^2$ regularity on domains with `UniqueDiffOn` ($[a, b] \times [0, T]$ with $a < b, T > 0$, or $\mathbb{R} \times [0, \infty)$).

## Fidelity and sanity checks

- **Note vs. Lean:** The note matches `PDEBase.Hyperbolic.waveDx` and `PDEBase.Hyperbolic.waveDt` in `PDEBase.Spec.Hyperbolic.Wave` accurately.
- **Mechanical warnings:** None reported for `Wave-Space-Time-Partial-Derivatives`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(u : ℝ × ℝ → ℝ)` | source | Space-time function $u(x, t)$ in Evans §2.4.3. |
| `(s : Set (ℝ × ℝ))` | source | Space-time domain $s \subseteq \mathbb{R} \times \mathbb{R}$ within which the derivative is taken (enabling boundary derivatives on closed rectangles and $\mathbb{R} \times [0, \infty)$). |
| `(p : ℝ × ℝ)` | source | Space-time evaluation point $p = (x, t)$. |
