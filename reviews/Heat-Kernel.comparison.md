Verdict: PASS

# Audit Comparison: Heat-Kernel

- **Note:** `vault/PDEBase/Parabolic/Heat-Kernel.md`
- **Lean declaration:** `PDEBase.Parabolic.heatKernel` (in `lean/PDEBase/Spec/Parabolic/Heat.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `2153d84d413d2c9bce9952014f7d95ccb0f74e8724e468f56ab561e40c49aaa6`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §2.3.1, formula (5), p. 46.

## Source Reconstruction

In Evans (2010), §2.3.1 (p. 46), the fundamental solution of the heat equation on $\mathbb{R}^n$ is
$$
\Phi(x, t) = \begin{cases} \frac{1}{(4\pi t)^{n/2}} e^{-|x|^2 / (4t)} & \text{if } t > 0, \\ 0 & \text{if } t < 0. \end{cases}
$$

## Definition Verdicts

1. **Body:** `(4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * t))` — exact formula for the fundamental solution for all `t > 0`. **PASS.**
2. **Carrier / type:** `(n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ` — standard real-valued Euclidean space setting (`plan.md section 14`). **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on `(n, x, t)`; no quotient or representative choice is involved. **PASS.**
4. **Characterization vs. mere consistency:** Exactly defines the heat kernel $\Phi(x, t)$ on $\mathbb{R}^n \times (0, \infty)$ as in Evans §2.3.1. **PASS.**
5. **Arbitrary choice / junk values:** For `t ≤ 0`, the single real-power expression uses Lean's totalized `rpow` and division by 0 rather than Evans's piecewise `0` for `t < 0`; this is transparently documented in Statement ("meaningful for $t > 0$") and Fidelity (theorems only evaluate `heatKernel` at `t > 0`), and no `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity accurately describe the formula and the `t ≤ 0` convention.
- **Coherence:** No coherence warnings for `Heat-Kernel`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(n : ℕ)` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Evans §2.3.1. |
| `(x : EuclideanSpace ℝ (Fin n))` | source | Spatial point $x \in \mathbb{R}^n$ in Evans §2.3.1. |
| `(t : ℝ)` | source | Time variable $t \in \mathbb{R}$ in Evans §2.3.1. |
