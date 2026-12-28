Verdict: PASS

## Source reconstruction (`project-lemma`)

`Scalar-Riccati-Integrating-Factor` (`vault/MFG/LinearQuadratic/Scalar-Riccati-Integrating-Factor.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it has no printed source and is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Since $s, t \in [0, T]$, the unordered interval `uIcc s t` is contained in `[0, T]`, and since `P` is differentiable within `[0, T]`, `P` is continuous and interval-integrable on `s..t` (`intervalIntegrable`).
1. **Case $\theta > 0$ (`scalar_riccati_factor_of_pos`):** By `scalar_riccati_of_pos`, $P(r) = \kappa \tanh(\kappa(T - r))$ for all $r \in [0, T]$ with $\kappa = \sqrt{\theta} > 0$. Setting $F_+(r) = -\log\bigl(\cosh(\kappa(T - r))\bigr)$ (where $\cosh > 0$ everywhere), we have $F_+'(r) = \kappa \frac{\sinh(\kappa(T - r))}{\cosh(\kappa(T - r))} = P(r)$ everywhere. By the fundamental theorem of calculus for interval integrals,
$$-\int_s^t P(r)\, dr = -(F_+(t) - F_+(s)) = \log\cosh(\kappa(T - t)) - \log\cosh(\kappa(T - s)).$$
Taking `Real.exp` and using `exp (a - b) = exp a / exp b` together with `exp (log y) = y` (since $\cosh > 0$) yields $\frac{\cosh(\sqrt{\theta}(T - t))}{\cosh(\sqrt{\theta}(T - s))}$.
2. **Case $\theta < 0$ (`scalar_riccati_factor_of_neg`):** By `hκ : √(-θ) * T < π / 2` and `scalar_riccati_of_neg`, $P(r) = -\kappa \tan(\kappa(T - r))$ on $[0, T]$ with $\kappa = \sqrt{-\theta} > 0$. For all $r \in [0, T]$, $\kappa(T - r) \in [0, \kappa T] \subset [0, \pi / 2)$, so $\cos(\kappa(T - r)) > 0$. Hence $F_-(r) = \log\bigl(\cos(\kappa(T - r))\bigr)$ satisfies $F_-'(r) = \kappa \frac{\sin(\kappa(T - r))}{\cos(\kappa(T - r))} = -P(r)$ on `[0, T]`. By the fundamental theorem of calculus on `s..t ⊆ [0, T]`, $-\int_s^t P(r)\, dr = F_-(t) - F_-(s)$, and exponentiating gives $\frac{\cos(\sqrt{-\theta}(T - t))}{\cos(\sqrt{-\theta}(T - s))}$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Scalar-Riccati-Integrating-Factor.md`):** States that for any solution $P$ of $\dot{P} = P^2 - \theta$, $P(T) = 0$ on $[0, T]$ and $s, t \in [0, T]$, $\exp\bigl(-\int_s^t P(r)\, dr\bigr)$ equals $\frac{\cosh(\sqrt{\theta}(T - t))}{\cosh(\sqrt{\theta}(T - s))}$ ($\theta > 0$) and $\frac{\cos(\sqrt{-\theta}(T - t))}{\cos(\sqrt{-\theta}(T - s))}$ ($\theta < 0$, $\sqrt{-\theta} T < \pi / 2$).
- **Challenge (`Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:59-73`):** Declares `scalar_riccati_factor_of_pos` and `scalar_riccati_factor_of_neg`.
- **Match:** Exact correspondence between note and both challenge declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\theta = 1, T = 1, P(r) = \tanh(1 - r), s = 0, t = 1$ gives $\exp(-\int_0^1 \tanh(1 - r)\, dr) = 1 / \cosh 1$; $\theta = -1, T = 1 < \pi / 2, P(r) = -\tan(1 - r), s = 0, t = 1$ gives $1 / \cos 1$.
- **Junk values:** $\sqrt{-\theta} T < \pi / 2$ ensures $\cos(\sqrt{-\theta}(T - r)) > 0$ on $[0, T]$ (nonzero denominator and positive argument for `Real.log`), and differentiability of $P$ on $[0, T]$ ensures continuity hence interval integrability on `s..t` (no non-integrability junk).
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{θ T : ℝ}` | ruled (plan.md section 7) | Riccati parameter `θ` and horizon `T` in the `project-lemma`. |
| `(hθ : 0 < θ)` | ruled (plan.md section 7) | Positive-$\theta$ regime hypothesis in `scalar_riccati_factor_of_pos`. |
| `(hθ : θ < 0)` | ruled (plan.md section 7) | Negative-$\theta$ regime hypothesis in `scalar_riccati_factor_of_neg`. |
| `(hT : 0 < T)` | ruled (plan.md section 7) | Positive horizon for `[0, T]`. |
| `(hκ : Real.sqrt (-θ) * T < Real.pi / 2)` | ruled (plan.md section 7) | Sub-critical horizon ensuring `cos > 0` on `[0, T]` in `scalar_riccati_factor_of_neg`. |
| `{P : ℝ → ℝ}` | ruled (plan.md section 7) | Riccati solution function on `[0, T]`. |
| `(hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t)` | ruled (plan.md section 7) | Riccati ODE satisfied within `[0, T]`. |
| `(hPT : P T = 0)` | ruled (plan.md section 7) | Terminal condition at `T`. |
| `{s t : ℝ}` | ruled (plan.md section 7) | Integration endpoints. |
| `(hs : s ∈ Icc 0 T)` | ruled (plan.md section 7) | Membership of lower endpoint `s` in `[0, T]`. |
| `(ht : t ∈ Icc 0 T)` | ruled (plan.md section 7) | Membership of upper endpoint `t` in `[0, T]`. |
