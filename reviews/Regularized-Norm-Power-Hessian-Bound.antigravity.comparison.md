Verdict: PASS

Note: `Regularized-Norm-Power-Hessian-Bound` (`vault/AnalysisBase/Convex/Regularized-Norm-Power-Hessian-Bound.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it in this form).
Challenge: `Challenges/AnalysisBase/Convex/TraceSquareInequalities.lean` (`AnalysisBase.Convex.rpow_norm_eps_hessian_bound`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it in this form, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/AnalysisBase/Convex/Regularized-Norm-Power-Hessian-Bound.md`:
  - $E$ is a real inner product space;
  - $\varepsilon \ge 0$, $\beta > 0$, $h(w) = (\lVert w \rVert^2 + \varepsilon)^{\beta/2} / \beta$;
  - $p \in E$ satisfies $\lVert p \rVert^2 + \varepsilon > 0$, and $\xi \in E$.
- Conclusion:
  $$\frac{\beta - 1}{\beta} \bigl(Dh(p)\xi\bigr)^2 \le h(p)\, D^2 h(p)(\xi, \xi).$$
- **Proof sketch:** Put $R(w) = \lVert w \rVert^2 + \varepsilon$. On the open neighborhood $\{w : \lVert w \rVert^2 + \varepsilon > 0\}$ of $p$, $R > 0$ so $h(w) = R(w)^{\beta/2}/\beta$ is smooth (`C^2`), with
  $$Dh(p)\xi = R(p)^{\beta/2 - 1} \langle p, \xi \rangle, \qquad D^2 h(p)(\xi, \xi) = R(p)^{\beta/2 - 1}\lVert \xi \rVert^2 + (\beta - 2) R(p)^{\beta/2 - 2} \langle p, \xi \rangle^2.$$
  Therefore
  $$h(p)\,D^2 h(p)(\xi, \xi) - \frac{\beta - 1}{\beta}\bigl(Dh(p)\xi\bigr)^2 = \frac{R(p)^{\beta - 2}}{\beta}\Bigl((\lVert p \rVert^2 + \varepsilon)\lVert \xi \rVert^2 - \langle p, \xi \rangle^2\Bigr) \ge 0,$$
  since $\beta > 0$, $R(p) > 0$, $\varepsilon \ge 0$, and $\lVert p \rVert^2 \lVert \xi \rVert^2 - \langle p, \xi \rangle^2 \ge 0$ by Cauchy–Schwarz.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]` | ruled (plan.md, section 7, project lemma) | Real inner product space $E$ stated in `## Statement` |
| `{ε β : ℝ}` | ruled (plan.md, section 7, project lemma) | Regularization parameter $\varepsilon$ and exponent $\beta$ |
| `(hε : 0 ≤ ε)` | ruled (plan.md, section 7, project lemma) | Matches $\varepsilon \ge 0$ (needed so $\lVert p \rVert^2 + \varepsilon \ge \lVert p \rVert^2$) |
| `(hβ : 0 < β)` | ruled (plan.md, section 7, project lemma) | Matches $\beta > 0$ (the inequality reverses for $\beta < 0$ and divides by $\beta = 0$) |
| `{p : E}` | ruled (plan.md, section 7, project lemma) | Evaluation point $p \in E$ |
| `(hp : 0 < ‖p‖ ^ 2 + ε)` | ruled (plan.md, section 7, project lemma) | Matches $\lVert p \rVert^2 + \varepsilon > 0$, ensuring $h$ is $C^\infty$ near $p$ |
| `(ξ : E)` | ruled (plan.md, section 7, project lemma) | Direction vector $\xi \in E$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `((β - 1) / β) * (fderiv ℝ h p ξ) ^ 2 ≤ h p * fderiv ℝ (fderiv ℝ h) p ξ ξ`, matching `## Statement` identically.
- **Junk values:** `hp : 0 < ‖p‖ ^ 2 + ε` guarantees `w ↦ ‖w‖ ^ 2 + ε` is strictly positive on an open ball around `p` by continuity, so `h` is smooth near `p` and both `fderiv ℝ h p` and `fderiv ℝ (fderiv ℝ h) p` are genuine Fréchet derivatives; `hβ : 0 < β` excludes division by zero.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $E = \mathbb{R}^2$, $\varepsilon = 1$, $\beta = 2$, $p = (1, 0)$, $\xi = (1, 1)$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Regularized-Norm-Power-Hessian-Bound`.
