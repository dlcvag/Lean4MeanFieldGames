Verdict: PASS

## Source reconstruction (`project-lemma`)

`Scalar-Riccati-Variance-Sign` (`vault/MFG/LinearQuadratic/Scalar-Riccati-Variance-Sign.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it has no printed source and is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Let $\Phi(s, t) = \exp\bigl(-\int_s^t P(r)\, dr\bigr) > 0$ for $s, t \in [0, T]$ (well defined since `hP` implies $P$ is continuous hence interval-integrable on `[0, T]`). By differentiating $t \mapsto \sigma(t) \Phi(0, t)^{-2}$ on `[0, T]`, we obtain
$$\frac{d}{dt}\bigl(\sigma(t) \Phi(0, t)^{-2}\bigr) = \bigl(\sigma'(t) + 2 P(t) \sigma(t)\bigr) \Phi(0, t)^{-2} = 2 \nu d\, \Phi(0, t)^{-2}.$$
Integrating from $0$ to $t \in [0, T]$ (`hσ₀ : σ 0 = σ₀`, `Φ(0, 0) = 1`) and multiplying by $\Phi(0, t)^2 > 0$ yields the exact integral representation
$$\sigma(t) = \Phi(0, t)^2 \left(\sigma_0 + 2 \nu d \int_0^t \Phi(0, s)^{-2}\, ds\right).$$
- **Nonnegativity (`0 ≤ σ t` on `[0, T]`):** Given `hν : 0 ≤ ν`, `hσ₀nn : 0 ≤ σ₀`, `0 ≤ (d : ℝ)`, and $\Phi(0, s)^{-2} > 0$, for any $t \in [0, T]$ the integral $\int_0^t \Phi(0, s)^{-2}\, ds \ge 0$, so both summands in parentheses are $\ge 0$ and $\Phi(0, t)^2 > 0$ gives `0 ≤ σ t`.
- **Strict positivity (`0 < σ t` on `(0, T]`):** If moreover `0 < ν` and `0 < d`, then $2 \nu d > 0$. For $t \in (0, T]$, $0 < t$, and $s \mapsto \Phi(0, s)^{-2}$ is continuous and strictly positive on `[0, t]`, so $\int_0^t \Phi(0, s)^{-2}\, ds > 0$. Combined with $\sigma_0 \ge 0$ and $\Phi(0, t)^2 > 0$, this yields `0 < σ t` (even when $\sigma_0 = 0$). (Notice `hκ` guarantees $P$ is continuous on $[0, T]$ even if uniqueness wasn't invoked; in fact for $\theta < 0$ no real solution exists on $[0, T]$ without $\sqrt{-\theta} T < \pi / 2$.)

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Scalar-Riccati-Variance-Sign.md`):** States that for any solution $(P, \Sigma)$ on $[0, T]$ of the scalar Riccati and variance ODEs with $P(T) = 0$, $\Sigma(0) = \Sigma_0$, under $\nu \ge 0$ and $\Sigma_0 \ge 0$, $\Sigma(t) \ge 0$ on $[0, T]$, and if $\nu > 0$ and $d > 0$ then $\Sigma(t) > 0$ on $(0, T]$.
- **Challenge (`Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:109-116`):** Declares `MFG.LinearQuadratic.scalar_riccati_variance_nonneg_pos`.
- **Match:** Exact correspondence between note and challenge statement.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\theta = 0, T = 1, \nu = 1, \sigma_0 = 0, d = 1, P \equiv 0, \sigma(t) = 2t$, giving $\sigma \ge 0$ on $[0, 1]$ and $\sigma(t) > 0$ on $(0, 1]$.
- **Junk values:** $\sqrt{\lvert \theta \rvert} T < \pi / 2$ when $\theta < 0$ ensures a genuine smooth Riccati solution $P$ exists on `[0, T]`, and continuous $P$ ensures interval integrability without junk integrals. Separating `ν > 0, d > 0` into the strict-positivity implication matches boundary behavior at $\sigma_0 = 0$.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{θ T ν σ₀ : ℝ}` | ruled (plan.md section 7) | Riccati parameter `θ`, horizon `T`, noise parameter `ν`, initial value `σ₀` in the `project-lemma`. |
| `{d : ℕ}` | ruled (plan.md section 7) | Natural dimension factor multiplying `2 * ν`. |
| `(hT : 0 < T)` | ruled (plan.md section 7) | Positive horizon for `[0, T]` and `(0, T]`. |
| `(hκ : θ < 0 → Real.sqrt \lvert θ \rvert * T < Real.pi / 2)` | ruled (plan.md section 7) | Sub-critical horizon ensuring existence of `P` on `[0, T]` when `θ < 0`. |
| `{P σ : ℝ → ℝ}` | ruled (plan.md section 7) | Riccati and variance solution pair on `[0, T]`. |
| `(hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t)` | ruled (plan.md section 7) | Riccati ODE within `[0, T]`. |
| `(hPT : P T = 0)` | ruled (plan.md section 7) | Terminal value of `P` at `T`. |
| `(hσ₀ : σ 0 = σ₀)` | ruled (plan.md section 7) | Initial variance at `0`. |
| `(hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t)` | ruled (plan.md section 7) | Variance ODE within `[0, T]`. |
| `(hν : 0 ≤ ν)` | ruled (plan.md section 7) | Nonnegativity of `ν` for `0 ≤ σ t`. |
| `(hσ₀nn : 0 ≤ σ₀)` | ruled (plan.md section 7) | Nonnegativity of initial variance `σ₀`. |
