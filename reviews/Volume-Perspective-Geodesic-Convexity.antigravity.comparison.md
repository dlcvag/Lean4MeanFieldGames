Verdict: PASS

Note: `Volume-Perspective-Geodesic-Convexity` (`vault/PDEBase/FokkerPlanck/Volume-Perspective-Geodesic-Convexity.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it).
Challenge: `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean` (`PDEBase.FokkerPlanck.volumePerspective_geodesic_convex`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/PDEBase/FokkerPlanck/Volume-Perspective-Geodesic-Convexity.md`:
  - $U : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $(0, \infty)$ with $U'' \ge 0$ on $(0, \infty)$;
  - $X_0, X_1 : \mathbb{R} \to \mathbb{R}$ are of class $C^2$ with $X_0'(a) > 0$ and $X_1'(a) > 0$ for all $a \in \mathbb{R}$;
  - $V_0(s) = s \, U(1/s)$ and $E(\tau) = \int_0^1 V_0((1 - \tau) X_0'(a) + \tau X_1'(a)) \, da$.
- Conclusions:
  - For every $\tau \in (0, 1)$, $E''(\tau) = \int_0^1 V_0''((1 - \tau) X_0'(a) + \tau X_1'(a))(X_1'(a) - X_0'(a))^2 \, da$;
  - $E$ is convex on $[0, 1]$.
- **Proof sketch:** On the compact set $[0, 1] \times [0, 1]$, the continuous function $s(\tau, a) = (1 - \tau) X_0'(a) + \tau X_1'(a)$ is strictly positive, so there is an open neighborhood $J \times (a_0, a_1) \supseteq [0, 1] \times [0, 1]$ on which $s > 0$. Since $U \in C^2((0, \infty))$, $V_0(s) = s U(1/s)$ is $C^2$ on $(0, \infty)$, so $(\tau, a) \mapsto V_0(s(\tau, a))$ is $C^2$ on $J \times (a_0, a_1)$ and differentiating under the integral sign twice on $(0, 1)$ gives
  $$E''(\tau) = \int_0^1 V_0''(s(\tau, a))(X_1'(a) - X_0'(a))^2 \, da.$$
  By `Volume-Perspective-Second-Derivative`, $V_0''(s) = s^{-3} U''(1/s) \ge 0$ for $s > 0$, so $E''(\tau) \ge 0$ on $(0, 1)$ and $E$ is continuous on $[0, 1]$, hence `ConvexOn ℝ (Icc 0 1) E`.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{U X₀ X₁ : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Energy density $U$ and endpoint lifts $X_0, X_1$ in `## Statement` |
| `(hU : ContDiffOn ℝ 2 U (Ioi 0))` | ruled (plan.md, section 7, project lemma) | Matches $U \in C^2((0, \infty))$ |
| `(hU_conv : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ deriv (deriv U) s)` | ruled (plan.md, section 7, project lemma) | Matches $U'' \ge 0$ on $(0, \infty)$ |
| `(hX₀ : ContDiff ℝ 2 X₀) (hX₁ : ContDiff ℝ 2 X₁)` | ruled (plan.md, section 7, project lemma) | Matches $X_0, X_1 \in C^2(\mathbb{R})$ |
| `(hX₀_pos : ∀ a : ℝ, 0 < deriv X₀ a) (hX₁_pos : ∀ a : ℝ, 0 < deriv X₁ a)` | ruled (plan.md, section 7, project lemma) | Matches $X_0' > 0$ and $X_1' > 0$ everywhere on $\mathbb{R}$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `(∀ τ ∈ Ioo 0 1, deriv (deriv E) τ = ∫ a in 0..1, deriv (deriv (fun s ↦ s * U (1 / s))) ((1 - τ) * deriv X₀ a + τ * deriv X₁ a) * (deriv X₁ a - deriv X₀ a) ^ 2) ∧ ConvexOn ℝ (Icc 0 1) E`, matching `## Statement` identically.
- **Junk values:** For $\tau \in [0, 1]$ (and on a small open neighborhood of `[0, 1]` uniformly for `a ∈ [0, 1]`), `(1 - τ) * deriv X₀ a + τ * deriv X₁ a > 0`, so `V₀` and `V₀''` are evaluated strictly inside $(0, \infty)$ where $U$ is $C^2$; `deriv (deriv U) s` is genuine on open `(0, ∞)`, `deriv (deriv E) τ` is genuine on `(0, 1)`, and all interval integrals are genuine Bochner integrals of continuous functions.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $U(r) = r^2$, $X_0(a) = a$, $X_1(a) = 2a + \sin(2\pi a)/(4\pi)$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Volume-Perspective-Geodesic-Convexity`.
