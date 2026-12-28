Verdict: PASS

## Source reconstruction (`project-lemma`)

`Scalar-Riccati-Variance-Closed-Form` (`vault/MFG/LinearQuadratic/Scalar-Riccati-Variance-Closed-Form.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it has no printed source and is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **Uniqueness of the linear ODE on `[0, T]`:** Let $\Phi(0, t) = \exp\bigl(-\int_0^t P(r)\, dr\bigr) > 0$. Along `[0, T]`, $P$ is continuous (from `hP`), so $\Phi(0, t)$ satisfies $\frac{d}{dt} \Phi(0, t) = -P(t) \Phi(0, t)$ and $\frac{d}{dt} \bigl(\Phi(0, t)^{-2}\bigr) = 2 P(t) \Phi(0, t)^{-2}$ within `[0, T]`. If $\sigma_1, \sigma_2$ both solve $\sigma'(t) = 2\nu d - 2 P(t) \sigma(t)$ within `[0, T]` with $\sigma_1(0) = \sigma_2(0) = \sigma_0$, then $(\sigma_1 - \sigma_2) \Phi(0, \cdot)^{-2}$ has derivative zero on `[0, T]` and vanishes at $0$, so $\sigma_1 = \sigma_2$ on `[0, T]`. Thus it suffices to verify that each closed-form expression $\sigma^\star(t)$ satisfies $\sigma^\star(0) = \sigma_0$ and $(\sigma^\star)'(t) + 2 P(t) \sigma^\star(t) = 2\nu d$ on `[0, T]`.
2. **Case $\theta > 0$ (`scalar_riccati_variance_of_pos`):** With $\kappa = \sqrt{\theta} > 0$, `scalar_riccati_of_pos` gives $P(t) = \kappa \tanh(\kappa(T - t))$. For $\sigma^\star(t) = \sigma_0 \frac{\cosh^2(\kappa(T-t))}{\cosh^2(\kappa T)} + \frac{2\nu d}{\kappa} \frac{\sinh(\kappa t)\cosh(\kappa(T-t))}{\cosh(\kappa T)}$, $\sigma^\star(0) = \sigma_0$, the $\sigma_0$ term solves $\dot y + 2 P y = 0$, and the second term contributes $\frac{2\nu d}{\cosh(\kappa T)}\bigl[\cosh(\kappa t)\cosh(\kappa(T-t)) - \sinh(\kappa t)\sinh(\kappa(T-t)) + 2\tanh(\kappa(T-t))\sinh(\kappa t)\cosh(\kappa(T-t))\bigr] = \frac{2\nu d}{\cosh(\kappa T)} \cosh(\kappa(t + T - t)) = 2\nu d$.
3. **Case $\theta = 0$ (`scalar_riccati_variance_of_zero`):** `scalar_riccati_of_zero` gives $P(t) = 0$ on `[0, T]`, so $\sigma'(t) = 2\nu d$ on `[0, T]` with $\sigma(0) = \sigma_0$, whence $\sigma(t) = \sigma_0 + 2\nu d t$.
4. **Case $\theta < 0$ (`scalar_riccati_variance_of_neg`):** With $\kappa = \sqrt{-\theta} > 0$, `hκ : κ * T < π / 2` gives $\cos(\kappa T) > 0$ and $P(t) = -\kappa \tan(\kappa(T - t))$. Setting $\sigma^\star(t) = \sigma_0 \frac{\cos^2(\kappa(T-t))}{\cos^2(\kappa T)} + \frac{2\nu d}{\kappa} \frac{\sin(\kappa t)\cos(\kappa(T-t))}{\cos(\kappa T)}$, $\sigma^\star(0) = \sigma_0$ and the $\frac{2\nu d}{\cos(\kappa T)}$ bracket simplifies via $\cos(\kappa t)\cos(\kappa(T-t)) + \sin(\kappa t)\sin(\kappa(T-t)) - 2\sin(\kappa t)\sin(\kappa(T-t)) = \cos(\kappa(t + T - t)) = \cos(\kappa T)$ to $2\nu d$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Scalar-Riccati-Variance-Closed-Form.md`):** States the closed forms of $\Sigma(t)$ solving $\dot{\Sigma} = 2\nu d - 2 P \Sigma$, $\Sigma(0) = \Sigma_0$ on $[0, T]$ for $\theta > 0$, $\theta = 0$, and $\theta < 0$ (under $\sqrt{-\theta} T < \pi / 2$).
- **Challenge (`Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:76-105`):** Declares `scalar_riccati_variance_of_pos`, `scalar_riccati_variance_of_zero`, and `scalar_riccati_variance_of_neg`.
- **Match:** Exact correspondence across all three challenge declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\theta = 0, T = 1, \nu = 1, \sigma_0 = 1, d = 1, P \equiv 0, \sigma(t) = 1 + 2t$; also $\theta = 1$ with $P(t) = \tanh(1 - t)$ and $\theta = -1, T = 1 < \pi / 2$.
- **Junk values:** $\theta > 0$ and $\theta < 0$ make $\kappa = \sqrt{\lvert \theta \rvert} > 0$ (and $\cosh > 0$); `hκ : √(-θ) * T < π / 2` makes `cos(√(-θ) * T) > 0`, ruling out zero-denominator junk.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{θ T ν σ₀ : ℝ}` | ruled (plan.md section 7) | Riccati parameter `θ`, horizon `T`, viscosity/noise `ν`, initial variance `σ₀` in the `project-lemma`. |
| `{d : ℕ}` | ruled (plan.md section 7) | Natural dimension factor multiplying `2 * ν`. |
| `(hθ : 0 < θ)` | ruled (plan.md section 7) | Positive-$\theta$ regime in `scalar_riccati_variance_of_pos`. |
| `(hθ : θ < 0)` | ruled (plan.md section 7) | Negative-$\theta$ regime in `scalar_riccati_variance_of_neg`. |
| `(hT : 0 < T)` | ruled (plan.md section 7) | Positive horizon for `[0, T]`. |
| `(hκ : Real.sqrt (-θ) * T < Real.pi / 2)` | ruled (plan.md section 7) | Sub-critical horizon ensuring $\cos(\sqrt{-\theta} T) > 0$ in `scalar_riccati_variance_of_neg`. |
| `{P σ : ℝ → ℝ}` | ruled (plan.md section 7) | Riccati and variance solution pair on `[0, T]`. |
| `(hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t)` | ruled (plan.md section 7) | Riccati ODE within `[0, T]` (`θ = 0` in `scalar_riccati_variance_of_zero`). |
| `(hPT : P T = 0)` | ruled (plan.md section 7) | Riccati terminal value at `T`. |
| `(hσ₀ : σ 0 = σ₀)` | ruled (plan.md section 7) | Initial variance at `0`. |
| `(hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t)` | ruled (plan.md section 7) | Variance ODE within `[0, T]`. |
