Verdict: PASS

Note: `Mass-Jacobian-Time-Invariance` (`vault/PDEBase/FokkerPlanck/Mass-Jacobian-Time-Invariance.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it).
Challenge: `Challenges/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean` (`PDEBase.FokkerPlanck.mass_mul_jacobian_time_deriv_eq_zero`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/PDEBase/FokkerPlanck/Mass-Jacobian-Time-Invariance.md`:
  - $I \subseteq \mathbb{R}$ is open;
  - $m, v, X : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are $C^2$ on $I \times \mathbb{R}$;
  - $\partial_t m(t, x) + \partial_x(m(t, x) v(t, x)) = 0$ for all $t \in I$ and $x \in \mathbb{R}$;
  - $\partial_t X(t, a) = v(t, X(t, a))$ for all $t \in I$ and $a \in \mathbb{R}$;
  - $t \in I$ and $a \in \mathbb{R}$.
- Conclusion:
  $$\frac{d}{d\tau}\Bigl|_{\tau = t}\bigl[m(\tau, X(\tau, a))\,\partial_a X(\tau, a)\bigr] = 0.$$
- **Proof sketch:** Since $I \times \mathbb{R}$ is open and $m, v, X \in C^2(I \times \mathbb{R})$, all partial derivatives and the mixed second derivatives of $X$ exist and satisfy $\partial_t \partial_a X = \partial_a \partial_t X$. Differentiating $\tau \mapsto v(\tau, X(\tau, a))$? Rather, differentiating $\partial_t X(\tau, a) = v(\tau, X(\tau, a))$ with respect to $a$ gives $\partial_t \partial_a X = \partial_x v(t, X)\,\partial_a X$. By the product and chain rules at $\tau = t$,
  $$\frac{d}{d\tau}\Bigl|_{\tau = t}\bigl[m(\tau, X(\tau, a))\,\partial_a X(\tau, a)\bigr] = \bigl(\partial_t m + \partial_x m \cdot \partial_t X + m\,\partial_x v\bigr)\partial_a X = \bigl(\partial_t m + \partial_x(mv)\bigr)\partial_a X = 0$$
  evaluated at $(t, X(t, a))$.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{I : Set ℝ}` | ruled (plan.md, section 7, project lemma) | Time set $I \subseteq \mathbb{R}$ in `## Statement` |
| `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Matches $I$ open |
| `{m v X : ℝ → ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Density $m$, velocity $v$, and flow/lift $X$ |
| `(hm : ContDiffOn ℝ 2 (Function.uncurry m) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $m \in C^2(I \times \mathbb{R})$ |
| `(hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $v \in C^2(I \times \mathbb{R})$ |
| `(hX : ContDiffOn ℝ 2 (Function.uncurry X) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $X \in C^2(I \times \mathbb{R})$ |
| `(hCE : ∀ t ∈ I, ∀ x, deriv (fun τ ↦ m τ x) t + deriv (fun y ↦ m t y * v t y) x = 0)` | ruled (plan.md, section 7, project lemma) | Continuity equation $\partial_t m + \partial_x(mv) = 0$ on $I \times \mathbb{R}$ |
| `(hvel : ∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a))` | ruled (plan.md, section 7, project lemma) | Characteristic ODE $\partial_t X(t, a) = v(t, X(t, a))$ |
| `{t : ℝ} (ht : t ∈ I) (a : ℝ)` | ruled (plan.md, section 7, project lemma) | Evaluation time $t \in I$ and label $a \in \mathbb{R}$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** States `deriv (fun τ ↦ m τ (X τ a) * deriv (X τ) a) t = 0`, matching `## Statement` identically.
- **Junk values:** Since $I$ is open and $m, v, X$ are `ContDiffOn ℝ 2` on the open set `I ×ˢ univ`, every `deriv` is a genuine derivative (never a zero fallback of non-differentiability).
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $m \equiv 1$, $v \equiv 0$, $X(t, a) = a$, or moving traveling wave $m(t, x) = 2 + \cos(2\pi(x - t))$, $v \equiv 1$, $X(t, a)$ solving $X_t = 1$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Mass-Jacobian-Time-Invariance`.
