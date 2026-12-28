---
type: "theorem"
title: "Uniqueness for stationary periodic quadratic MFGs"
summary: "Smooth positive normalized periodic solutions of the first- or second-order stationary quadratic MFG on the torus are unique under strict Lasry–Lions monotonicity."
tags: ["mfg", "linear-quadratic", "torus", "uniqueness", "lasry-lions-monotonicity"]
aliases: []
lean: ["MFG.LinearQuadratic.torus_quadratic_mfg_uniqueness"]
challenge: "Challenges.MFG.LinearQuadratic.TorusQuadratic"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\nu \ge 0$, let $P \in \mathbb{R}^d$, let $V : \mathbb{R}^d \to \mathbb{R}$, and let $F : (\mathbb{R}^d \to \mathbb{R}) \to \mathbb{R}^d \to \mathbb{R}$. Suppose $(u_1, m_1, \overline{H}_1)$ and $(u_2, m_2, \overline{H}_2)$ consist of $C^\infty$ functions $u_1, u_2, m_1, m_2 : \mathbb{R}^d \to \mathbb{R}$ that are $\mathbb{Z}^d$-periodic in the sense of [[Smooth-Periodic-Function]] and real constants $\overline{H}_1, \overline{H}_2$, satisfying $m_1(x) > 0$ and $m_2(x) > 0$ for all $x \in \mathbb{R}^d$, and normalized over the Euclidean unit cell $(0, 1]^d$ of [[Torus-Measure]] by
$$
\int_{(0, 1]^d} m_1(x)\,dx = \int_{(0, 1]^d} m_2(x)\,dx = 1, \qquad
\int_{(0, 1]^d} u_1(x)\,dx = \int_{(0, 1]^d} u_2(x)\,dx = 0.
$$
Assume that for each $i \in \{1, 2\}$ and every $x \in \mathbb{R}^d$,
$$
-\nu \Delta u_i(x) + \frac{1}{2}\lVert P + \nabla u_i(x) \rVert^2 + V(x) = F[m_i](x) + \overline{H}_i,
$$
$$
-\nu \Delta m_i(x) - \operatorname{div}\bigl(m_i(P + \nabla u_i)\bigr)(x) = 0.
$$
Suppose further that the coupling $F$ satisfies the strict Lasry–Lions monotonicity condition: whenever $m_1 \ne m_2$,
$$
\int_{(0, 1]^d} \bigl(F[m_1](x) - F[m_2](x)\bigr)\bigl(m_1(x) - m_2(x)\bigr)\,dx > 0.
$$
Then $m_1 = m_2$, $u_1 = u_2$, and $\overline{H}_1 = \overline{H}_2$.

## Why it matters

This is the classical Lasry–Lions uniqueness theorem for stationary periodic quadratic mean-field games, covering both the first-order ($\nu = 0$) and second-order ($\nu > 0$) systems in one result. It shows in particular that the explicit solutions constructed in [[Torus-First-Order-Quadratic-Gibbs-Exists]] and [[Torus-Second-Order-Quadratic-Gibbs-Exists]] are the unique smooth positive normalized periodic equilibria for their respective systems.

## Proof idea

Set $w = u_1 - u_2$. Multiply each Fokker–Planck equation by $w$ and integrate by parts on $(0, 1]^d$ using periodicity to obtain $-\nu \int m_i \Delta w + \int \langle m_i(P + \nabla u_i), \nabla w \rangle = 0$. Subtracting the two Hamilton–Jacobi equations cancels $V$ and expresses $F[m_1] - F[m_2]$ in terms of smooth periodic quantities. Multiplying by $m_1 - m_2$ and integrating over $(0, 1]^d$, the constant term $(\overline{H}_1 - \overline{H}_2)\int(m_1 - m_2)$ vanishes by unit mass, and the $-\nu$ diffusive terms are eliminated using the integrated Fokker–Planck identities, yielding
$$
\int_{(0, 1]^d} (F[m_1] - F[m_2])(m_1 - m_2)\,dx = -\frac{1}{2}\int_{(0, 1]^d} (m_1 + m_2)\lVert \nabla u_1 - \nabla u_2 \rVert^2\,dx \le 0.
$$
Strict monotonicity forces $m_1 = m_2$. Then the nonnegative continuous periodic integrand $(m_1 + m_2)\lVert \nabla w \rVert^2$ has zero cell integral, so it vanishes everywhere; positivity of $m_1$ implies $\nabla w \equiv 0$, hence $w$ is constant, and $\int_{(0, 1]^d} w = 0$ gives $u_1 = u_2$. Evaluating the Hamilton–Jacobi equations at $0$ yields $\overline{H}_1 = \overline{H}_2$.

## Fidelity

Source: Gomes, Pimentel, and Voskanyan (2016) (`GPV`), §1.1.5, Theorem 1.3 (printed p. 13), and §6.1, eq. (6.1) (printed p. 61). The source states Lasry–Lions uniqueness for general strictly convex Hamiltonians $H$ (and also discusses the time-dependent system and nonnegative densities $m \ge 0$), alternating between $\mathbb{R}^d$ and $\mathbb{T}^d$ in eqs. (1.22)–(1.24). The Lean theorem specializes to the stationary periodic quadratic-Hamiltonian case $H(x, p) = \frac{1}{2}\lVert P + p \rVert^2 + V(x)$ with smooth strictly positive solutions on $(0, 1]^d$ for all $\nu \ge 0$ and $d \ge 0$.

Vacuity checks: Smoothness and periodicity of $u_1, u_2, m_1, m_2$ ensure classical derivatives and genuine Bochner integrals on $(0, 1]^d$. Although $V$ and $F$ have no separate regularity hypotheses, subtracting the two Hamilton–Jacobi equations cancels $V$ and expresses $F[m_1] - F[m_2]$ as a smooth periodic function, so the monotonicity integral $\int_{(0,1]^d} (F[m_1] - F[m_2])(m_1 - m_2)$ is genuinely integrable and non-vacuous. The hypotheses are satisfiable (for example, by [[Torus-First-Order-Quadratic-Gibbs-Exists]] for $\nu = 0$ and [[Torus-Second-Order-Quadratic-Gibbs-Exists]] for $\nu > 0$ with $F[m] = \sigma \ln m$). Note that the hypothesis $\nu \ge 0$ is not used in the proof itself because the diffusive terms cancel identically by integration by parts regardless of the sign of $\nu$, though $\nu \ge 0$ is the physically meaningful regime of the source.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.TorusQuadratic`

**Lean:** `MFG.LinearQuadratic.torus_quadratic_mfg_uniqueness`, in `MFG.LinearQuadratic.TorusQuadratic`

```lean
MFG.LinearQuadratic.torus_quadratic_mfg_uniqueness {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
  (P : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
  (F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  {u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {Hbar₁ Hbar₂ : ℝ} (hu₁ : ContDiff ℝ (↑⊤) u₁)
  (hu₂ : ContDiff ℝ (↑⊤) u₂) (hm₁ : ContDiff ℝ (↑⊤) m₁) (hm₂ : ContDiff ℝ (↑⊤) m₂)
  (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁) (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
  (hm₁_per : AnalysisBase.Domains.IsPeriodic m₁) (hm₂_per : AnalysisBase.Domains.IsPeriodic m₂)
  (hm₁_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m₁ x)
  (hm₂_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m₂ x)
  (hm₁_mass : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₁ x = 1)
  (hm₂_mass : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₂ x = 1)
  (hu₁_zero : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u₁ x = 0)
  (hu₂_zero : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, u₂ x = 0)
  (hhjb₁ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u₁) x) +
            1 / 2 * ‖P + gradient u₁ x‖ ^ 2 +
          V x =
        F m₁ x + Hbar₁)
  (hhjb₂ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient u₂) x) +
            1 / 2 * ‖P + gradient u₂ x‖ ^ 2 +
          V x =
        F m₂ x + Hbar₂)
  (hfp₁ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient m₁) x) -
          (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
            ↑(fderiv ℝ (fun y => m₁ y • (P + gradient u₁ y)) x) =
        0)
  (hfp₂ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) ↑(fderiv ℝ (gradient m₂) x) -
          (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
            ↑(fderiv ℝ (fun y => m₂ y • (P + gradient u₂ y)) x) =
        0)
  (hmon :
    m₁ ≠ m₂ →
      0 <
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (F m₁ x - F m₂ x) * (m₁ x - m₂ x)) :
  m₁ = m₂ ∧ u₁ = u₂ ∧ Hbar₁ = Hbar₂
```

**Proof record:** [[Torus-Quadratic-MFG-Uniqueness.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
