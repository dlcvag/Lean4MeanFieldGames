Verdict: PASS

Note: `Periodic-Mass-Coordinates-Dictionary` (`vault/PDEBase/FokkerPlanck/Periodic-Mass-Coordinates-Dictionary.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that no printed source states it).
Challenge: `Challenges/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean` (`PDEBase.FokkerPlanck.periodic_mass_coordinates_dictionary`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that no printed source states it, the comparison checks the note's `## Statement` against its Lean statement together with a proof sketch:
- Premises stated in `vault/PDEBase/FokkerPlanck/Periodic-Mass-Coordinates-Dictionary.md`:
  - $I \subseteq \mathbb{R}$ is open;
  - $X$ is $C^\infty$ on $I \times \mathbb{R}$ and $m$ is continuous on $I \times \mathbb{R}$;
  - for all $t \in I$, $m(t, \cdot)$ and $v(t, \cdot)$ are $1$-periodic;
  - for all $t \in I$ and $a \in \mathbb{R}$: $X(t, a + 1) = X(t, a) + 1$, $m(t, X(t, a)) \, \partial_a X(t, a) = 1$, and $\partial_t X(t, a) = v(t, X(t, a))$.
- Conclusions (for every $t \in I$):
  1. $s(t, \cdot) = \partial_a X(t, \cdot)$ and $w(t, \cdot) = v(t, X(t, \cdot))$ are $1$-periodic;
  2. $\partial_t \partial_a X(t, a) = \partial_a(v(t, X(t, \cdot)))(a)$ for every $a \in \mathbb{R}$;
  3. $m(t, X(t, a)) = (\partial_a X(t, a))^{-1}$ for every $a \in \mathbb{R}$;
  4. $\int_0^1 \varphi(x) \, m(t, x) \, dx = \int_0^1 \varphi(X(t, a)) \, da$ for every continuous $1$-periodic $\varphi : \mathbb{R} \to \mathbb{R}$.
- **Proof sketch:** Differentiating $X(t, a + 1) = X(t, a) + 1$ in $a$ gives $\partial_a X(t, a + 1) = \partial_a X(t, a)$. Periodicity of $v(t, \cdot)$ with the lift identity gives $v(t, X(t, a + 1)) = v(t, X(t, a) + 1) = v(t, X(t, a))$. Because $X \in C^\infty(I \times \mathbb{R})$, mixed partial derivatives commute, so $\partial_t \partial_a X(t, a) = \partial_a \partial_t X(t, a) = \partial_a(v(t, X(t, \cdot)))(a)$. The identity $m(t, X(t, a)) \partial_a X(t, a) = 1$ forces $\partial_a X(t, a) \ne 0$, hence $m(t, X(t, a)) = (\partial_a X(t, a))^{-1}$; moreover by the mean value theorem $\int_0^1 \partial_a X(t, a) \, da = X(t, 1) - X(t, 0) = 1 > 0$, so by continuity $\partial_a X(t, \cdot) > 0$ everywhere. Thus $X(t, \cdot)$ is a $C^1$-diffeomorphism shifting by $1$, and substituting $x = X(t, a)$ on $[0, 1]$ together with $1$-periodicity of $\varphi \cdot m(t, \cdot)$ gives item 4.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{I : Set ℝ}` | ruled (plan.md, section 7, project lemma) | Time set $I \subseteq \mathbb{R}$ in `## Statement` |
| `(hI : IsOpen I)` | ruled (plan.md, section 7, project lemma) | Matches $I$ open |
| `{m v X : ℝ → ℝ → ℝ}` | ruled (plan.md, section 7, project lemma) | Density $m$, velocity $v$, and lift $X$ |
| `(hX : ContDiffOn ℝ ∞ (Function.uncurry X) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $X \in C^\infty(I \times \mathbb{R})$ |
| `(hm_cont : ContinuousOn (Function.uncurry m) (I ×ˢ univ))` | ruled (plan.md, section 7, project lemma) | Matches $m$ continuous on $I \times \mathbb{R}$ |
| `(hm_per : ∀ t ∈ I, Function.Periodic (m t) 1)` | ruled (plan.md, section 7, project lemma) | Matches $1$-periodicity of $m(t, \cdot)$ |
| `(hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)` | ruled (plan.md, section 7, project lemma) | Matches $1$-periodicity of $v(t, \cdot)$ |
| `(hX_lift : ∀ t ∈ I, ∀ a, X t (a + 1) = X t a + 1)` | ruled (plan.md, section 7, project lemma) | Matches $X(t, a + 1) = X(t, a) + 1$ |
| `(hX_jac : ∀ t ∈ I, ∀ a, m t (X t a) * deriv (X t) a = 1)` | ruled (plan.md, section 7, project lemma) | Matches Jacobian relation $m(t, X) \partial_a X = 1$ |
| `(hX_vel : ∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a))` | ruled (plan.md, section 7, project lemma) | Matches characteristic relation $\partial_t X = v(t, X)$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** Five-way conjunction matching items 1 (split into periodicity of `deriv (X t)` and `fun a ↦ v t (X t a)`), 2 (`deriv (fun τ ↦ deriv (X τ) a) t = deriv (fun b ↦ v t (X t b)) a`), 3 (`m t (X t a) = (deriv (X t) a)⁻¹`), and 4 (`∫ x in 0..1, φ x * m t x = ∫ a in 0..1, φ (X t a)` for continuous $1$-periodic `φ`).
- **Junk values:** On open $I \times \mathbb{R}$, $X$ is $C^\infty$ so `deriv (X t) a`, `deriv (fun τ ↦ X τ a) t`, and `deriv (fun τ ↦ deriv (X τ) a) t` are genuine derivatives; moreover `(fun b ↦ v t (X t b))` equals `fun b ↦ deriv (fun τ ↦ X τ b) t`, which is smooth in `b` on $\mathbb{R}$, so its `deriv` is genuine too. Since `m(t, X) * deriv (X t) a = 1`, `deriv (X t) a ≠ 0`, so `(deriv (X t) a)⁻¹` is never `0⁻¹`. Continuity of `φ` and `m t` makes both interval integrals genuine.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $m \equiv 1$, $v \equiv 0$, $X(t, a) = a$).
- **Coherence warnings:** `mfg.py coherence` reports no per-note warnings for `Periodic-Mass-Coordinates-Dictionary`.
