Verdict: PASS

Note: `Perspective-Energy-Representation` (`vault/PDEBase/FokkerPlanck/Perspective-Energy-Representation.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it).
Challenge: `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean` (`PDEBase.FokkerPlanck.integral_comp_density_eq_integral_volumePerspective`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/PDEBase/FokkerPlanck/Perspective-Energy-Representation.md`:
  - $U, m, X : \mathbb{R} \to \mathbb{R}$;
  - $U$ is continuous on $(0, \infty)$;
  - $m$ is continuous, $1$-periodic, and positive everywhere ($m(x) > 0$);
  - $X$ is $C^1$ with $X(a + 1) = X(a) + 1$ and $m(X(a)) X'(a) = 1$ for all $a \in \mathbb{R}$.
- Conclusion: with $V_0(s) = s \, U(1/s)$,
  $$\int_0^1 U(m(x)) \, dx = \int_0^1 V_0(X'(a)) \, da.$$
- **Proof sketch:** Since $m(X(a)) X'(a) = 1$ and $m > 0$, we have $X'(a) = 1 / m(X(a)) > 0$ everywhere on $\mathbb{R}$, so $X$ is a $C^1$-diffeomorphism onto $\mathbb{R}$ mapping $[0, 1]$ onto $[X(0), X(0) + 1]$. Because $U \circ m$ is continuous (since $m(\mathbb{R}) \subseteq (0, \infty)$) and $1$-periodic,
  $$\int_0^1 U(m(x)) \, dx = \int_{X(0)}^{X(0) + 1} U(m(x)) \, dx = \int_0^1 U(m(X(a))) X'(a) \, da = \int_0^1 U\Bigl(\frac{1}{X'(a)}\Bigr) X'(a) \, da.$$

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{U m X : ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Energy density $U$, spatial density $m$, and lift $X$ in `## Statement` |
| `(hX : ContDiff ℝ 1 X)` | ruled (plan.md, section 7, project lemma) | Matches $X \in C^1(\mathbb{R})$ |
| `(hX_lift : ∀ a : ℝ, X (a + 1) = X a + 1)` | ruled (plan.md, section 7, project lemma) | Matches $X(a + 1) = X(a) + 1$ |
| `(hm_cont : Continuous m)` | ruled (plan.md, section 7, project lemma) | Matches $m$ continuous |
| `(hm_per : Function.Periodic m 1)` | ruled (plan.md, section 7, project lemma) | Matches $m$ $1$-periodic |
| `(hm_pos : ∀ x : ℝ, 0 < m x)` | ruled (plan.md, section 7, project lemma) | Matches $m > 0$, ensuring $m(x) \in (0, \infty)$ and $X'(a) > 0$ |
| `(hjac : ∀ a : ℝ, m (X a) * deriv X a = 1)` | ruled (plan.md, section 7, project lemma) | Matches $m(X(a)) X'(a) = 1$ |
| `(hU_cont : ContinuousOn U (Ioi 0))` | ruled (plan.md, section 7, project lemma) | Matches $U$ continuous on $(0, \infty)$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `∫ x in 0..1, U (m x) = ∫ a in 0..1, (fun s ↦ s * U (1 / s)) (deriv X a)`, matching `## Statement` identically.
- **Junk values:** Both `U (m x)` and `U (1 / deriv X a)` evaluate `U` only on $(0, \infty)$ (since `m x > 0` and `deriv X a = 1 / m (X a) > 0`), `deriv X a` is the genuine derivative of $C^1$ `X`, and both interval integrals are genuine integrals of continuous functions on `[0, 1]`.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $m(x) = 2 + \cos(2\pi x)$ normalized or any positive periodic density with its quantile lift $X$, and $U(r) = r^2$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Perspective-Energy-Representation`.
