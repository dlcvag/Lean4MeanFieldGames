Verdict: PASS

## Source reconstruction (`project-lemma`)

`Scalar-Riccati-Exists-Unique` (`vault/MFG/LinearQuadratic/Scalar-Riccati-Exists-Unique.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it has no printed source and is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **Uniqueness on `[0, T]`:** Suppose $P, Q : \mathbb{R} \to \mathbb{R}$ both satisfy `HasDerivWithinAt _ (_ ^ 2 - θ) (Icc 0 T) t` for all $t \in [0, T]$ and $P(T) = Q(T) = 0$. On the compact interval $[0, T]$, $P + Q$ is continuous (being differentiable within $[0, T]$), hence integrable, and $E(t) = \exp\bigl(\int_t^T (P(s) + Q(s))\, ds\bigr)$ satisfies `HasDerivWithinAt E (-(P t + Q t) * E t) (Icc 0 T) t`. Put $F(t) = (Q(t) - P(t)) E(t)$. By the product rule on `[0, T]`,
$$F'(t) = \bigl((Q(t)^2 - P(t)^2) - (Q(t) - P(t))(P(t) + Q(t))\bigr) E(t) = 0 \qquad (t \in [0, T]).$$
By the mean value theorem on the convex interval `[0, T]` with $F(T) = 0$, $F(t) = 0$ for all $t \in [0, T]$, and since $E(t) > 0$, $Q(t) = P(t)$ on `[0, T]`.
2. **Existence and explicit formulas:**
   - **Case $\theta > 0$ (`scalar_riccati_of_pos`):** Let $\kappa = \sqrt{\theta} > 0$ and $P_+(t) = \kappa \tanh(\kappa(T - t))$. Since $\frac{d}{du} \tanh u = 1 - \tanh^2 u$, we have $P_+'(t) = -\kappa^2 (1 - \tanh^2(\kappa(T-t))) = P_+(t)^2 - \theta$ smoothly everywhere on $\mathbb{R}$, with $P_+(T) = \kappa \tanh 0 = 0$. By uniqueness, any solution $Q$ coincides with $P_+$ on $[0, T]$. Since $\tanh(u) \in [0, 1)$ for $u \ge 0$ and $\tanh(u) > 0$ for $u > 0$, $0 \le Q(t) < \sqrt{\theta}$ on $[0, T]$ and $Q(t) > 0$ for $t < T$.
   - **Case $\theta < 0$ (`scalar_riccati_of_neg`):** Let $\kappa = \sqrt{-\theta} > 0$. By `hκ : κ * T < π / 2`, for every $t \in [0, T]$ we have $\kappa(T - t) \in [0, \kappa T] \subset [0, \pi / 2)$, where $\cos(\kappa(T - t)) > 0$. Hence $P_-(t) = -\kappa \tan(\kappa(T - t))$ is smooth on $[0, T]$ with $P_-(T) = 0$ and $P_-'(t) = \kappa^2 (1 + \tan^2(\kappa(T-t))) = P_-(t)^2 + \kappa^2 = P_-(t)^2 - \theta$. By uniqueness, $Q = P_-$ on $[0, T]$. Since $\sin \ge 0$ and $\cos > 0$ on $[0, \pi / 2)$ (with $\sin > 0$ on $(0, \pi / 2)$), $Q(t) \le 0$ on $[0, T]$ and $Q(t) < 0$ for $t < T$.
   - **Case $\theta = 0$ (`scalar_riccati_of_zero`):** $P_0 \equiv 0$ smoothly solves $P_0' = P_0^2 - 0$, $P_0(T) = 0$; uniqueness forces $Q = 0$ on `[0, T]`.
3. Combining the three cases (`scalar_riccati_exists_unique`) provides the $C^\infty$ solution $P$ on `[0, T]` and uniqueness for any $\theta \in \mathbb{R}$ and $T > 0$ satisfying `θ < 0 → √|θ| * T < π / 2`.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Scalar-Riccati-Exists-Unique.md`):** States existence, $C^\infty$ regularity on $[0, T]$, uniqueness within `[0, T]` for `HasDerivWithinAt`, and the explicit formulas and sign/range bounds for $\theta > 0$, $\theta < 0$ (under $\sqrt{\lvert \theta \rvert} T < \pi / 2$), and $\theta = 0$.
- **Challenge (`Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:27-56`):** Declares `scalar_riccati_exists_unique`, `scalar_riccati_of_pos`, `scalar_riccati_of_neg`, and `scalar_riccati_of_zero`.
- **Match:** Exact correspondence across all four declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\theta = 1, T = 1$ gives $P(t) = \tanh(1 - t)$; $\theta = -1, T = 1 < \pi / 2$ gives $P(t) = -\tan(1 - t)$; $\theta = 0, T = 1$ gives $P(t) = 0$.
- **Junk values:** When $\theta < 0$, `√(-θ) * T < π / 2` guarantees `cos(√(-θ) * (T - t)) > 0` for all $t \in [0, T]$, ruling out `Real.tan` pole junk (`0`). Using `HasDerivWithinAt ... (Icc 0 T)` makes uniqueness intrinsic to `[0, T]`.
- **Coherence:** No coherence warnings reported for this note (`warning: Scalar-Riccati-Exists-Unique is proved, but task LQ-SCALAR-RICCATI is claimed` is task-status metadata on the feature branch, not a statement fault).

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{θ T : ℝ}` | ruled (plan.md section 7) | Riccati parameter `θ` and terminal time `T` in the `project-lemma`. |
| `(hT : 0 < T)` | ruled (plan.md section 7) | Positive horizon ensuring nondegenerate interval `[0, T]`. |
| `(hκ : θ < 0 → Real.sqrt \lvert θ \rvert * T < Real.pi / 2)` | ruled (plan.md section 7) | Blow-up avoidance hypothesis keeping `tan` finite on `[0, T]` when `θ < 0`. |
| `(hθ : 0 < θ)` | ruled (plan.md section 7) | Regime hypothesis in `scalar_riccati_of_pos`. |
| `(hθ : θ < 0)` | ruled (plan.md section 7) | Regime hypothesis in `scalar_riccati_of_neg`. |
| `(hκ : Real.sqrt (-θ) * T < Real.pi / 2)` | ruled (plan.md section 7) | Sub-critical horizon hypothesis in `scalar_riccati_of_neg`. |
| `{Q : ℝ → ℝ}` | ruled (plan.md section 7) | Arbitrary candidate solution on `[0, T]`. |
| `(hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Icc 0 T) t)` | ruled (plan.md section 7) | Riccati ODE satisfied within `[0, T]` (with `θ = 0` in `scalar_riccati_of_zero`). |
| `(hQT : Q T = 0)` | ruled (plan.md section 7) | Terminal condition at `T`. |
