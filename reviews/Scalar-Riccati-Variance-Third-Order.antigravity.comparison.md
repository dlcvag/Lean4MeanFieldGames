Verdict: PASS

## Source reconstruction (`project-lemma`)

`Scalar-Riccati-Variance-Third-Order` (`vault/MFG/LinearQuadratic/Scalar-Riccati-Variance-Third-Order.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it has no printed source and is a project lemma (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Put $S_1(s) = 2\nu d - 2 P(s) \sigma(s)$ and $S_2(s) = 2(P(s)^2 + \theta) \sigma(s) - 4 \nu d P(s)$. Notice that if $T \le 0$, then `(0, T)` is empty and the terminal identities at $T$ hold algebraically from `hPT : P T = 0`. For any interior point $t \in (0, T)$, the interval `[0, T]` is a neighborhood of $t$ in $\mathbb{R}$, so `hP` and `hσ` upgrade from `HasDerivWithinAt ... (Icc 0 T) t` to ordinary two-sided `HasDerivAt P (P t ^ 2 - θ) t` and `HasDerivAt σ (S₁ t) t`.
- **Derivative of $S_1$:** By the product rule at $t \in (0, T)$,
$$S_1'(t) = -2 P'(t) \sigma(t) - 2 P(t) \sigma'(t) = -2\bigl(P(t)^2 - \theta\bigr) \sigma(t) - 2 P(t)\bigl(2\nu d - 2 P(t)\sigma(t)\bigr) = 2\bigl(P(t)^2 + \theta\bigr)\sigma(t) - 4\nu d P(t) = S_2(t).$$
- **Derivative of $S_2$:** Again by the product rule at $t \in (0, T)$,
\begin{align*}
S_2'(t) &= 4 P(t) P'(t) \sigma(t) + 2\bigl(P(t)^2 + \theta\bigr)\sigma'(t) - 4\nu d P'(t) \\
&= 4 P(t)\bigl(P(t)^2 - \theta\bigr)\sigma(t) + 2\bigl(P(t)^2 + \theta\bigr)\bigl(2\nu d - 2 P(t)\sigma(t)\bigr) - 4\nu d\bigl(P(t)^2 - \theta\bigr) \\
&= 4\theta\bigl(2\nu d - 2 P(t)\sigma(t)\bigr) = 4\theta\, S_1(t).
\end{align*}
- **Values at $T$:** Substituting `hPT : P T = 0` directly gives $S_1(T) = 2\nu d - 0 = 2\nu d$ and $S_2(T) = 2(0 + \theta)\sigma(T) - 0 = 2\theta\, \sigma(T)$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/MFG/LinearQuadratic/Scalar-Riccati-Variance-Third-Order.md`):** States that with $S_1 = 2\nu d - 2 P \Sigma$ and $S_2 = 2(P^2 + \theta)\Sigma - 4\nu d P$, for any $(P, \Sigma)$ solving $\dot P = P^2 - \theta$ ($P(T) = 0$) and $\dot\Sigma = 2\nu d - 2 P \Sigma$ within $[0, T]$, at every $t \in (0, T)$ one has $S_1'(t) = S_2(t)$ and $S_2'(t) = 4\theta S_1(t)$, with $S_1(T) = 2\nu d$ and $S_2(T) = 2\theta\,\Sigma(T)$.
- **Challenge (`Challenges/MFG/LinearQuadratic/ScalarRiccati.lean:120-130`):** Declares `MFG.LinearQuadratic.scalar_riccati_variance_third_order`.
- **Match:** Exact match between note and challenge statement (avoiding `deriv` junk at endpoints by writing the algebraic formulas $S_1, S_2$ directly).

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $\theta = 0, T = 1, \nu = 1, d = 1, P \equiv 0, \sigma(t) = 2t$, giving $S_1 \equiv 2$, $S_2 \equiv 0$, $S_1' = 0 = S_2$, $S_2' = 0 = 4\theta S_1$.
- **Junk values:** Using `HasDerivAt` strictly on interior points `(0, T)` (where `Icc 0 T` is a neighborhood) avoids endpoint `deriv` junk; higher derivatives are represented via explicit expressions $S_1, S_2$ matching $\dot\Sigma$ on `[0, T]` and $\ddot\Sigma$ on `(0, T)`.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{θ T ν : ℝ}` | ruled (plan.md section 7) | Riccati parameter `θ`, horizon `T`, and noise `ν` in the `project-lemma`. |
| `{d : ℕ}` | ruled (plan.md section 7) | Natural dimension factor multiplying `2 * ν`. |
| `{P σ : ℝ → ℝ}` | ruled (plan.md section 7) | Arbitrary Riccati and variance solution pair on `[0, T]`. |
| `(hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t)` | ruled (plan.md section 7) | Riccati ODE within `[0, T]`. |
| `(hPT : P T = 0)` | ruled (plan.md section 7) | Terminal condition `P(T) = 0`. |
| `(hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t)` | ruled (plan.md section 7) | Variance ODE within `[0, T]`. |
