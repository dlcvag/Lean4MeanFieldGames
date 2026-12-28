Verdict: PASS

Note: `Volume-Perspective-Second-Derivative` (`vault/PDEBase/FokkerPlanck/Volume-Perspective-Second-Derivative.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it under this form).
Challenge: `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean` (`PDEBase.FokkerPlanck.deriv2_volumePerspective`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it under this form, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/PDEBase/FokkerPlanck/Volume-Perspective-Second-Derivative.md`:
  - $U : \mathbb{R} \to \mathbb{R}$ is $C^2$ on the open set $(0, \infty)$;
  - $s > 0$.
- Conclusion: for $V_0(s) = s \, U(1/s)$,
  $$V_0''(s) = s^{-3} U''\Bigl(\frac{1}{s}\Bigr).$$
- **Proof sketch:** Since $(0, \infty)$ is open, $u \mapsto 1/u$ maps $(0, \infty)$ smoothly into $(0, \infty)$, and $U \in C^2((0, \infty))$, $V_0(u) = u \, U(1/u)$ is $C^2$ on $(0, \infty)$ with first derivative
  $$V_0'(u) = U(1/u) + u \, U'(1/u)(-u^{-2}) = U(1/u) - u^{-1} U'(1/u).$$
  Differentiating a second time at $s > 0$ gives
  $$V_0''(s) = -s^{-2} U'(1/s) + s^{-2} U'(1/s) + s^{-3} U''(1/s) = s^{-3} U''(1/s).$$

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{U : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Energy density $U : \mathbb{R} \to \mathbb{R}$ in `## Statement` |
| `(hU : ContDiffOn ℝ 2 U (Ioi 0))` | ruled (plan.md, section 7, project lemma) | Matches $U \in C^2((0, \infty))$ |
| `{s : ℝ}` | ruled (plan.md, section 7, project lemma) | Evaluation point $s \in \mathbb{R}$ |
| `(hs : 0 < s)` | ruled (plan.md, section 7, project lemma) | Matches $s > 0$, ensuring $1/s \in (0, \infty)$ and $s \ne 0$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `deriv (deriv (fun s ↦ s * U (1 / s))) s = s ^ (-3 : ℤ) * deriv (deriv U) (1 / s)`, matching `## Statement` identically.
- **Junk values:** Since $s > 0$, $1/s \in (0, \infty)$ is nonzero and lies in the open set `(0, ∞)` where `U` is $C^2$; hence `deriv (deriv (fun s ↦ s * U (1 / s))) s` and `deriv (deriv U) (1 / s)` are genuine second derivatives without junk values, and `s ^ (-3 : ℤ)` is non-junk.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $U(r) = r^2$ gives $V_0(s) = 1/s$, $V_0''(s) = 2 s^{-3} = s^{-3} \cdot 2$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Volume-Perspective-Second-Derivative`.
