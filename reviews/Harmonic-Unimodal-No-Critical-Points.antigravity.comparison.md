Verdict: PASS

# Fidelity Audit: `Harmonic-Unimodal-No-Critical-Points`

- **Note:** `vault/PDEBase/Elliptic/Harmonic-Unimodal-No-Critical-Points.md`
- **Lean declaration:** `PDEBase.Elliptic.holomorphic_unimodal_deriv_ne_zero`
- **Challenge:** `Challenges/PDEBase/Elliptic/HarmonicUnimodalNoCriticalPoints.lean`
- **Spec:** `lean/PDEBase/Spec/Elliptic/Unimodal.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Let $\mathbb{D} = \{z \in \mathbb{C} : \lvert z \rvert < 1\}$, let $f : \mathbb{C} \to \mathbb{C}$ be complex differentiable on $\mathbb{D}$, and let $u : \mathbb{C} \to \mathbb{R}$ be continuous on $\overline{\mathbb{D}}$ with $u(z) = \operatorname{Re} f(z)$ for all $z \in \mathbb{D}$.
- Assume $u$ is unimodal on the unit circle $\partial\mathbb{D} = \{z \in \mathbb{C} : \lvert z \rvert = 1\}$: it is nonconstant on $\partial\mathbb{D}$, and there exist a homeomorphism $\gamma : S^1 \simeq_t \partial\mathbb{D}$ and an angle $\theta_0 \in (0, 2\pi)$ such that $t \mapsto u(\gamma(e^{it}))$ is monotone nondecreasing on $[0, \theta_0]$ and antitone nonincreasing on $[\theta_0, 2\pi]$.
- **Claim:** $f'(z_0) \ne 0$ for every $z_0 \in \mathbb{D}$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{f : ℂ → ℂ}` | source | Holomorphic function $f$ on the unit disc. |
| `{u : ℂ → ℝ}` | source | Real continuous extension $u$ of $\operatorname{Re} f$ to the closed disc. |
| `(hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))` | source | Complex differentiability of $f$ on the open unit disc $\mathbb{D}$. |
| `(hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1))` | source | Continuity of $u$ on $\overline{\mathbb{D}}$. |
| `(hu_re : ∀ z ∈ ball (0 : ℂ) 1, u z = (f z).re)` | source | $u = \operatorname{Re} f$ on $\mathbb{D}$. |
| `(hu_uni : IsUnimodalOn u (sphere (0 : ℂ) 1))` | source | Unimodality of $u$ on $\partial\mathbb{D}$; conjuncts expanded below. |
| `hu_uni.1 : ∃ p ∈ sphere 0 1, ∃ q ∈ sphere 0 1, u p ≠ u q` | source | Nonconstancy of $u$ on $\partial\mathbb{D}$. |
| `hu_uni.2 : ∃ (γ : Circle ≃ₜ sphere 0 1) (θ₀ : ℝ), 0 < θ₀ ∧ θ₀ < 2 * Real.pi ∧ MonotoneOn (fun t ↦ u (γ (Circle.exp t))) (Icc 0 θ₀) ∧ AntitoneOn (fun t ↦ u (γ (Circle.exp t))) (Icc θ₀ (2 * Real.pi))` | source | Existence of a circle parametrization along which $u$ increases on $[0, \theta_0]$ and decreases on $[\theta_0, 2\pi]$. |
| `{z₀ : ℂ}` | source | Interior evaluation point $z_0$. |
| `(hz₀ : z₀ ∈ ball (0 : ℂ) 1)` | source | $z_0 \in \mathbb{D}$ (also ensures `deriv f z₀` is genuine since `ball 0 1` is open). |

## Proof sketch (project lemma, `plan.md` §7)

First reduce to $z_0 = 0$: let $M(z) = (z + z_0) / (1 + \overline{z_0} z)$ be the Möbius automorphism of $\mathbb{D}$ mapping $0$ to $z_0$ and $\partial\mathbb{D}$ homeomorphically onto itself. Then $g = f \circ M$ is holomorphic on $\mathbb{D}$ with $g'(0) = f'(z_0) M'(0) = f'(z_0)(1 - \lvert z_0 \rvert^2)$, and $v = u \circ M$ is continuous on $\overline{\mathbb{D}}$ with $v = \operatorname{Re} g$ on $\mathbb{D}$ and unimodal on $\partial\mathbb{D}$ (precomposing the circle parametrization $\gamma$ with $M^{-1}\vert_{\partial\mathbb{D}}$). Since $1 - \lvert z_0 \rvert^2 > 0$, $f'(z_0) \ne 0 \iff g'(0) \ne 0$.

At $z_0 = 0$, the Poisson–Cauchy formula for the harmonic extension $u$ gives, for every angle $\varphi$ and real constant $c$,
$$\operatorname{Re}\bigl(\pi e^{i\varphi} f'(0)\bigr) = \int_0^{2\pi} \bigl(u(e^{i\theta}) - c\bigr) \cos(\theta - \varphi)\,d\theta$$
(since $\int_0^{2\pi} \cos(\theta - \varphi)\,d\theta = 0$). Because $u$ is continuous, nonconstant, and unimodal on $\partial\mathbb{D}$, its non-trivial sublevel/superlevel sets are proper circular arcs; choosing $c$ so that the superlevel set $\{u(e^{i\theta}) > c\}$ and sublevel set $\{u(e^{i\theta}) < c\}$ are separated by a pair of antipodal points (after rotating by $\varphi$, or by picking $\varphi$ as the midpoint of the superlevel arc) makes $(u(e^{i\theta}) - c)$ and $\cos(\theta - \varphi)$ share the same sign almost everywhere while not being identically zero (by nonconstancy and continuity). Hence $\int_0^{2\pi} (u(e^{i\theta}) - c)\cos(\theta - \varphi)\,d\theta > 0$, so $f'(0) \ne 0$.

## Detailed comparison

1. **Quantifiers and types:** Exact match between note and Lean. Notice `ball (0 : ℂ) 1` is open, so `DifferentiableOn ℂ f (ball 0 1)` implies `DifferentiableAt ℂ f z₀` at every `z₀ ∈ ball 0 1`, ensuring `deriv f z₀` is the genuine complex derivative and never a junk `0`.
2. **Edge cases and junk values:** No Bochner integrals, divisions, or junk values appear in the statement itself. Values of $f$ outside $\mathbb{D}$ and of $u$ outside $\overline{\mathbb{D}}$ are unconstrained.
3. **Constants and witnesses:** None in the conclusion.
4. **Vacuity and fidelity:** Non-vacuous (e.g., $f(z) = z$, $u(z) = \operatorname{Re} z$, which is unimodal on $\partial\mathbb{D}$). The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
