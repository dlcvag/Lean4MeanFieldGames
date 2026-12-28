# Fidelity comparison: Global-Cauchy-Lipschitz

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Brezis Theorem 7.3: for `F` Lipschitz on a real Banach space and every `u_0`, there is a `C^1` solution on `[0, ∞)` of `u' = F(u)`, `u(0) = u_0`, and it is unique. Uniqueness is stated among all functions that are merely differentiable (within `[0,∞)`) and solve the equation, a class larger than the source's `C^1([0,∞);E)`, so the Lean is at least as strong. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §7.2, Theorem 7.3 (Cauchy, Lipschitz, Picard), printed p. 184:

- `E` a Banach space (real, Brezis's standing convention), `F : E → E` Lipschitz: `‖Fu − Fv‖ ≤ L‖u − v‖` for all `u, v`.
- Then for any `u_0 ∈ E` there exists a unique `u ∈ C^1([0,+∞); E)` with `du/dt(t) = Fu(t)` on `[0,+∞)` and `u(0) = u_0`.
- Quantifiers: `∀ F Lipschitz, ∀ u_0, ∃! u ∈ C^1([0,∞);E)`. Derivative at `t = 0` is one-sided.

## Note against source

States existence of `u : ℝ → E`, `C^1` on `[0,∞)`, `u(0) = u_0`, `u'(t) = F(u(t))` within `[0,∞)` for `t ≥ 0`, and uniqueness on `[0,∞)` among `v` with `v(0) = u_0` and the same derivative condition. Values on `t < 0` are irrelevant, handled by `EqOn … (Ici 0)`.

## Lean against note

Identical to the challenge `Challenges.AnalysisBase.TimeSpaces.CauchyLipschitz` (checked).

- `ContDiffOn ℝ 1 u (Ici 0)`: `C^1` on the closed half-line in Mathlib's within-set sense, i.e. `C^1([0,∞);E)`.
- `HasDerivWithinAt u (F (u t)) (Ici 0) t` for `t ≥ 0`: right derivative at 0, two-sided for `t > 0`; a genuine derivative, not `deriv`.
- Uniqueness: any `v : ℝ → E` with `v 0 = u₀` and the derivative condition agrees with `u` on `[0,∞)`. Such a `v` is continuous on `[0,∞)`, so `v' = F∘v` is continuous and `v ∈ C^1([0,∞);E)` anyway; the Lean uniqueness class equals the source's.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | source | real normed space |
| `[CompleteSpace E]` | source | Banach |
| `F : E → E` | source | the map `F` |
| `L : ℝ≥0` | source | Lipschitz constant |
| `hF : LipschitzWith L F` | source | `‖Fu − Fv‖ ≤ L‖u − v‖` |
| `u₀ : E` | source | initial datum |
| uniqueness binder `v : ℝ → E` | source | competitor solution |
| `v 0 = u₀` | source | initial condition |
| `∀ t ∈ Ici 0, HasDerivWithinAt v (F (v t)) (Ici 0) t` | source | the equation on `[0,∞)`; weaker than requiring `v ∈ C^1`, so the uniqueness claim is at least the source's |

## Vacuity and junk values

No `deriv`, `fderiv`, integral or division is used; derivatives are `HasDerivWithinAt`. Satisfiable (e.g. `F = 0`, `F` a bounded linear operator).

## Constants and witnesses

The witness `u` depends on `F` and `u₀`; no quantitative constant is claimed. Matches the source.
