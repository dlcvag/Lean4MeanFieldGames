---
type: "theorem"
title: "The push-forward of a measure by a flow solves the transport equation"
summary: "If Φ is the flow of a continuous vector field b(x, t), then m_t = Φ_t # m₀ is a weakly continuous curve of probability measures that solves ∂_t m + div(b m) = 0, m(0) = m₀, both in differential form against C1 test functions with compact support in x and in the distributional form (1.17)."
tags: ["pde", "transport", "measure-theory"]
aliases: []
lean: ["PDEBase.FokkerPlanck.transport_pushforward_solution"]
challenge: "Challenges.PDEBase.FokkerPlanck.TransportPushforward"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $m_0$ be a Borel probability measure on $\mathbb{R}^d$, and let $b : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$ be continuous. Let $\Phi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ satisfy $\Phi(0, x) = x$, $\partial_t \Phi(t, x) = b(\Phi(t, x), t)$ for all $t \in \mathbb{R}$ and $x$, and let $x \mapsto \Phi(t, x)$ be continuous for every $t$. Put $m_t = \Phi(t, \cdot)_\# m_0$. Then:

1. $m_0$ is the given measure, and every $m_t$ is a probability measure.
2. For every bounded continuous $\psi : \mathbb{R}^d \to \mathbb{R}$ the map $t \mapsto \int \psi\, dm_t$ is continuous.
3. Let $\varphi : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$ be $C^1$ and vanish for $x$ outside some compact $K \subseteq \mathbb{R}^d$, for every $t$. Then for every $t$ the functions $x \mapsto \varphi(x, t)$ and $x \mapsto \partial_t \varphi(x, t) + D_x\varphi(x, t)\, b(x, t)$ are $m_t$-integrable, and
$$
\frac{d}{dt} \int \varphi(x, t)\, dm_t(x) = \int \bigl(\partial_t \varphi(x, t) + D_x\varphi(x, t)\, b(x, t)\bigr)\, dm_t(x).
$$
4. For every $T \in \mathbb{R}$ and every such $\varphi$ with $\varphi(\cdot, T) = 0$,
$$
-\int_0^T \int \bigl(\partial_t \varphi(x, t) + D_x\varphi(x, t)\, b(x, t)\bigr)\, dm_t(x)\, dt = \int \varphi(x, 0)\, dm_0(x).
$$

## Why it matters

It is the Lagrangian picture of the transport equation that drives first-order mean-field games: a population whose agents follow $\dot x = b(x, t)$ has distribution $\Phi_t {}_\# m_0$, and that distribution solves $\partial_t m + \operatorname{div}(b m) = 0$ in the weak sense, for any initial measure, with no density needed.

## Proof idea

$m_0 = \operatorname{id}_\# m_0$, and push-forwards of probability measures by measurable maps are probability measures. Item 2: $\int \psi\, dm_t = \int \psi(\Phi(t, x))\, dm_0(x)$, and $t \mapsto \Phi(t, x)$ is continuous (it is differentiable), so dominated convergence with the bound $\sup|\psi|$ applies. Item 3: by the chain rule, $\frac{d}{dt}\varphi(\Phi(t, x), t) = \partial_t \varphi + D_x\varphi\, b$ at $(\Phi(t, x), t)$; this derivative is continuous, vanishes off $K \times \mathbb{R}$ and is bounded on compact time intervals, so differentiation under the integral sign (dominated by a constant, $m_0$ being finite) gives the formula after the change of variables back to $m_t$. Item 4 is the fundamental theorem of calculus for the continuous derivative of item 3 on $[0, T]$, with $\varphi(\cdot, T) = 0$.

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §1.1.2, equations (1.15)–(1.17) and Proposition 1.2, printed p. 11.
2. Differences from the source:
   - The book assumes $b$ Lipschitz in $x$ on $\mathbb{R}^d \times [0, T]$ and takes $\Phi_t$ to be the flow of (1.15). The Lean takes the flow as a hypothesis ($\Phi(0, x) = x$, the ODE at every $t \in \mathbb{R}$, and continuity of $\Phi(t, \cdot)$) and assumes only that $b$ is jointly continuous; the library's Cauchy–Lipschitz theorems are for autonomous fields, so existence of the flow is not part of the statement. Under the book's hypotheses (with $b$ also continuous in $t$ and defined for all $t$) the flow exists and satisfies these hypotheses, so the Lean result implies the book's.
   - Time ranges over all of $\mathbb{R}$, not $[0, T]$, and $T$ in item 4 is any real number.
   - "$m \in C(\mathbb{R}_0^+, \mathcal{P}(\mathbb{R}^d))$" is stated as item 2, weak (narrow) continuity against bounded continuous functions.
   - The book's distributional form uses $\varphi \in C_c^\infty(\mathbb{R}^d \times [0, T))$. The Lean uses $C^1$ functions on $\mathbb{R}^d \times \mathbb{R}$ with compact support in $x$ and $\varphi(\cdot, T) = 0$, a larger class; the book's test functions extend to such functions.
   - The differential form (item 3) is the identity of the proof made explicit, with the integrability of both integrands.
   - $D_x\varphi(x, t)\, b(x, t)$ is the Fréchet derivative of $\varphi(\cdot, t)$ at $x$ applied to $b(x, t)$, that is $b \cdot \nabla_x \varphi$.
3. Vacuity check: $\varphi$ is $C^1$, so `deriv` and `fderiv` in the statement are genuine derivatives. The integrability of both integrands is part of the conclusion (item 3), so the integrals in items 3 and 4 are not Lean's junk value $0$. The hypotheses are satisfiable ($b = 0$, $\Phi(t, x) = x$; or $b$ constant, $\Phi(t, x) = x + t b$) for any probability measure $m_0$, and item 4 is then a genuine identity.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.TransportPushforward`

**Lean:** `PDEBase.FokkerPlanck.transport_pushforward_solution`, in `PDEBase.FokkerPlanck.TransportPushforward`

```lean
PDEBase.FokkerPlanck.transport_pushforward_solution {d : ℕ}
  {m₀ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} [MeasureTheory.IsProbabilityMeasure m₀]
  {b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  (hb_cont : Continuous (Function.uncurry b))
  {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hΦ_zero : ∀ (x : EuclideanSpace ℝ (Fin d)), Φ 0 x = x)
  (hΦ_deriv : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), HasDerivAt (fun s => Φ s x) (b (Φ t x) t) t)
  (hΦ_cont : ∀ (t : ℝ), Continuous (Φ t)) :
  have m := fun t => MeasureTheory.Measure.map (Φ t) m₀;
  m 0 = m₀ ∧
    (∀ (t : ℝ), MeasureTheory.IsProbabilityMeasure (m t)) ∧
      (∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
          Continuous ψ →
            (∃ C, ∀ (x : EuclideanSpace ℝ (Fin d)), |ψ x| ≤ C) →
              Continuous fun t => ∫ (x : EuclideanSpace ℝ (Fin d)), ψ x ∂m t) ∧
        (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
            ContDiff ℝ 1 (Function.uncurry φ) →
              (∃ K, IsCompact K ∧ ∀ (t : ℝ), ∀ x ∉ K, φ x t = 0) →
                ∀ (t : ℝ),
                  MeasureTheory.Integrable (fun x => φ x t) (m t) ∧
                    MeasureTheory.Integrable
                        (fun x => deriv (fun s => φ x s) t + (fderiv ℝ (fun y => φ y t) x) (b x t))
                        (m t) ∧
                      HasDerivAt (fun s => ∫ (x : EuclideanSpace ℝ (Fin d)), φ x s ∂m s)
                        (∫ (x : EuclideanSpace ℝ (Fin d)),
                          deriv (fun s => φ x s) t + (fderiv ℝ (fun y => φ y t) x) (b x t) ∂m t)
                        t) ∧
          ∀ (T : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
            ContDiff ℝ 1 (Function.uncurry φ) →
              (∃ K, IsCompact K ∧ ∀ (t : ℝ), ∀ x ∉ K, φ x t = 0) →
                (∀ (x : EuclideanSpace ℝ (Fin d)), φ x T = 0) →
                  -∫ (t : ℝ) in 0..T,
                        ∫ (x : EuclideanSpace ℝ (Fin d)),
                          deriv (fun s => φ x s) t + (fderiv ℝ (fun y => φ y t) x) (b x t) ∂m t =
                    ∫ (x : EuclideanSpace ℝ (Fin d)), φ x 0 ∂m₀
```

**Proof record:** [[Transport-Pushforward-Solution.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
