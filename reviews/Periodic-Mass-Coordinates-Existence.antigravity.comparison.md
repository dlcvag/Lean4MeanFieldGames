Verdict: PASS

Note: `Periodic-Mass-Coordinates-Existence` (`vault/PDEBase/FokkerPlanck/Periodic-Mass-Coordinates-Existence.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it).
Challenge: `Challenges/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean` (`PDEBase.FokkerPlanck.exists_periodic_mass_coordinates`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/PDEBase/FokkerPlanck/Periodic-Mass-Coordinates-Existence.md`:
  - $I \subseteq \mathbb{R}$ is open and preconnected (an open interval), $t_0 \in I$;
  - $m, v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are $C^\infty$ on $I \times \mathbb{R}$;
  - for all $t \in I$: $m(t, \cdot)$ and $v(t, \cdot)$ are $1$-periodic, $m(t, x) > 0$ for all $x \in \mathbb{R}$, $\int_0^1 m(t, x) \, dx = 1$, and $\partial_t m(t, x) + \partial_x(m(t, x) v(t, x)) = 0$ for all $x \in \mathbb{R}$.
- Conclusions: there exists $X : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ of class $C^\infty$ on $I \times \mathbb{R}$ such that for all $t \in I$ and $a \in \mathbb{R}$:
  1. $X(t, a + 1) = X(t, a) + 1$;
  2. $\partial_a X(t, a) > 0$;
  3. $m(t, X(t, a)) \, \partial_a X(t, a) = 1$;
  4. $\partial_t X(t, a) = v(t, X(t, a))$;
  5. $\int_0^{X(t, a)} m(t, x) \, dx = a + \int_{t_0}^t m(\tau, 0) v(\tau, 0) \, d\tau$.
- **Proof sketch:** Put $M(t, x) = \int_0^x m(t, y) \, dy$ and $c(t) = \int_{t_0}^t m(\tau, 0) v(\tau, 0) \, d\tau$ (well-defined because $I$ is an open interval with $t_0 \in I$, so $[t_0, t] \subseteq I$ or $[t, t_0] \subseteq I$). Then $M$ and $c$ are $C^\infty$ on $I \times \mathbb{R}$ and $I$, respectively, $\partial_x M = m > 0$, $M(t, x + 1) = M(t, x) + \int_x^{x+1} m(t, y) \, dy = M(t, x) + 1$ by $1$-periodicity and unit mass, so $x \mapsto M(t, x)$ is a strictly increasing $C^\infty$ diffeomorphism of $\mathbb{R}$ for each $t \in I$. Differentiating under the integral sign gives $\partial_x(\partial_t M(t, x)) = \partial_t m(t, x) = -\partial_x(mv)(t, x)$, and at $x = 0$, $\partial_t M(t, 0) = 0$, so $\partial_t M(t, x) = -(mv)(t, x) + (mv)(t, 0) = -m(t, x)v(t, x) + c'(t)$. Letting $X(t, a)$ be the unique solution of $M(t, X(t, a)) = a + c(t)$, the $C^\infty$ inverse function theorem applied to $(t, x) \mapsto (t, M(t, x) - c(t))$ makes $X \in C^\infty(I \times \mathbb{R})$. Periodicity $M(t, x+1) = M(t, x) + 1$ gives (1); differentiating $M(t, X(t, a)) = a + c(t)$ in $a$ gives (3) and hence (2) since $m > 0$; differentiating in $t$ gives $c'(t) - (mv)(t, X) + m(t, X)\partial_t X = c'(t)$, yielding (4); and the defining equation is (5).

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{I : Set ℝ}` | ruled (plan.md, section 7, project lemma) | Time interval $I \subseteq \mathbb{R}$ in `## Statement` |
| `(hI : IsOpen I) (hI_conn : IsPreconnected I)` | ruled (plan.md, section 7, project lemma) | Matches $I$ open and preconnected (an open interval, needed so `t₀, t ∈ I` puts the segment between `t₀` and `t` inside `I`) |
| `{t₀ : ℝ} (ht₀ : t₀ ∈ I)` | ruled (plan.md, section 7, project lemma) | Base time $t_0 \in I$ |
| `{m v : ℝ → ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Density $m$ and velocity $v$ |
| `(hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $m \in C^\infty(I \times \mathbb{R})$ |
| `(hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $v \in C^\infty(I \times \mathbb{R})$ |
| `(hm_per : ∀ t ∈ I, Function.Periodic (m t) 1)` | ruled (plan.md, section 7, project lemma) | Matches $1$-periodicity of $m(t, \cdot)$ |
| `(hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)` | ruled (plan.md, section 7, project lemma) | Matches $1$-periodicity of $v(t, \cdot)$ (part of the periodic setting as documented in `## Fidelity`) |
| `(hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)` | ruled (plan.md, section 7, project lemma) | Matches positivity $m > 0$ |
| `(hm_mass : ∀ t ∈ I, ∫ x in 0..1, m t x = 1)` | ruled (plan.md, section 7, project lemma) | Matches unit mass $\int_0^1 m(t, x) \, dx = 1$ |
| `(hCE : ∀ t ∈ I, ∀ x, deriv (fun τ ↦ m τ x) t + deriv (fun y ↦ m t y * v t y) x = 0)` | ruled (plan.md, section 7, project lemma) | Continuity equation $\partial_t m + \partial_x(mv) = 0$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** Asserts `∃ X, ContDiffOn ℝ ∞ (Function.uncurry X) (I ×ˢ univ)` together with all five properties (two separate conjuncts for `0 < deriv (X t) a` and `m t (X t a) * deriv (X t) a = 1`), matching `## Statement` identically.
- **Junk values:** On open preconnected `I` with `t₀ ∈ I`, $m, v \in C^\infty(I \times \mathbb{R})$ makes all partial `deriv`s genuine derivatives and both interval integrals over `[0, X t a]` and `[t₀, t]` genuine Bochner integrals of smooth functions.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $I = \mathbb{R}$, $t_0 = 0$, $m \equiv 1$, $v \equiv 0$, $X(t, a) = a$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Periodic-Mass-Coordinates-Existence`.
