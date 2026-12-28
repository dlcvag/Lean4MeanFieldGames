---
type: "theorem"
title: "Uniqueness of the density for the stationary MFG system"
summary: "For a stationary separated periodic MFG system with convex Hamiltonian and strictly monotone coupling, the equilibrium density is unique."
tags: ["mfg", "uniqueness", "stationary", "lasry-lions"]
aliases: []
lean: ["MFG.Uniqueness.stationary_mfg_unique_density"]
challenge: "Challenges.MFG.Uniqueness.StationaryDensity"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $\nu, \lambda_1, \lambda_2 \in \mathbb{R}$, let $H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, let $D_p H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$, let $F : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $u_1, u_2, m_1, m_2 : \mathbb{R}^d \to \mathbb{R}$. Assume that:
- $u_1, u_2, m_1, m_2$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]], $u_1, u_2 \in C^2(\mathbb{R}^d)$, and $m_1, m_2$ are continuous with $m_1(x) \ge 0$ and $m_2(x) \ge 0$ for all $x \in \mathbb{R}^d$;
- $m_1$ and $m_2$ have unit mass on the [[Torus-Measure|unit cell]] $(0, 1]^d$, namely $\int_{(0,1]^d} m_1(x)\, dx = 1$ and $\int_{(0,1]^d} m_2(x)\, dx = 1$;
- for every $u \in C^2(\mathbb{R}^d)$ and $i \in \{1, \dots, d\}$, the maps $x \mapsto H_0(x, D u(x))$ and $x \mapsto (D_p H_0(x, D u(x)))_i$ are continuous, where $D u$ is the [[Euclidean-Spatial-Gradient|spatial gradient]] of $u$, and for every continuous $m : \mathbb{R}^d \to \mathbb{R}$, $x \mapsto F(x, m(x))$ is continuous;
- $H_0$ satisfies the supporting-hyperplane convexity inequality $0 \le H_0(x, q) - H_0(x, p) - \sum_{i=1}^d (D_p H_0(x, p))_i (q_i - p_i)$ for all $x, p, q \in \mathbb{R}^d$;
- if $m_1(x) \ne m_2(x)$ for some $x \in \mathbb{R}^d$, then $\int_{(0,1]^d} (F(x, m_1(x)) - F(x, m_2(x)))(m_1(x) - m_2(x))\, dx > 0$;
- for every $x \in \mathbb{R}^d$ and $k \in \{1, 2\}$, $-\nu \Delta u_k(x) + H_0(x, D u_k(x)) + \lambda_k = F(x, m_k(x))$, where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]];
- for every [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] $\varphi \in C^2(\mathbb{R}^d)$ and $k \in \{1, 2\}$,
$$
\int_{(0,1]^d} m_k(x)\Bigl(-\nu \Delta \varphi(x) + \sum_{i=1}^d (D_p H_0(x, D u_k(x)))_i \, \partial_i \varphi(x)\Bigr)\, dx = 0,
$$
where $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then $m_1 = m_2$.

## Why it matters

It proves density uniqueness for the representative stationary mean-field game target on the torus, for any real viscosity parameter $\nu$ (including both first-order $\nu = 0$ and second-order $\nu > 0$ systems).

## Proof idea

Suppose $m_1 \ne m_2$. Apply [[Stationary-Lasry-Lions-Pairing]] and split the resulting zero integral into the coupling integral and the Hamiltonian Bregman integral. The latter is nonnegative pointwise by [[Bregman-Lasry-Lions-Nonnegativity]] since $m_1, m_2 \ge 0$, while the coupling integral is strictly positive by hypothesis, a contradiction.

## Fidelity

Source: `plan.md` §14 ("Representative MFG Target"), stationary counterpart of Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, Theorem 1.3, printed p. 13.

**Restricted case.** The source (p. 13) treats nonlocal couplings $F(x, m)$ on probability measures and says the local case is analogous. This note covers only the local, separated coupling $F(x, m(x))$ with $F : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, where $F$ sees only the value $m(x)$ and not the function $m$, so it proves less than the source: the nonlocal coupling is not covered. The scalar $F(x, r)$ is the setting of the project's representative stationary target in `plan.md` §14, and the nonlocal case would need a separate statement. This note therefore does not count as the source's result.

The strict monotonicity hypothesis on $F$ is stated directly for the given pair $(m_1, m_2)$ rather than universally for all densities, and no sign assumption on $\nu$ is needed for density uniqueness. Vacuity check: continuity of all integrands guarantees genuine Bochner integrability on `euclideanCell d`; `ContDiff ℝ 2` on $u_1, u_2$ guarantees genuine derivatives; the hypotheses are satisfied by constant equilibria such as $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $\lambda_1 = \lambda_2 = 1$, $H_0(x, p) = \frac{1}{2}|p|^2$, $D_p H_0(x, p) = p$, $F(x, r) = r$. Stated in the challenge `Challenges.MFG.Uniqueness.StationaryDensity`; the derivatives `spatialGrad` and `spatialLaplacian` it uses are in `lean/MFG/Spec/Uniqueness/Basic.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryDensity`

**Lean:** `MFG.Uniqueness.stationary_mfg_unique_density`, in `MFG.Uniqueness.StationaryDensity`

```lean
MFG.Uniqueness.stationary_mfg_unique_density {d : ℕ} (ν : ℝ)
  (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ)
  (lam₁ lam₂ : ℝ) (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
  (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂) (hm₁_per : AnalysisBase.Domains.IsPeriodic m₁)
  (hm₂_per : AnalysisBase.Domains.IsPeriodic m₂) (hu₁_reg : ContDiff ℝ 2 u₁)
  (hu₂_reg : ContDiff ℝ 2 u₂) (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
  (hm₁_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m₁ x)
  (hm₂_nonneg : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m₂ x)
  (hm₁_mass : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₁ x = 1)
  (hm₂_mass : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₂ x = 1)
  (hH₀_cont :
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 u → Continuous fun x => H₀ x (MFG.Uniqueness.spatialGrad u x))
  (hDpH₀_cont :
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous fun x => (DpH₀ x (MFG.Uniqueness.spatialGrad u x)).ofLp i)
  (hF_cont : ∀ (m : EuclideanSpace ℝ (Fin d) → ℝ), Continuous m → Continuous fun x => F x (m x))
  (hH₀_conv :
    ∀ (x p q : EuclideanSpace ℝ (Fin d)),
      0 ≤ H₀ x q - H₀ x p - ∑ i, (DpH₀ x p).ofLp i * (q.ofLp i - p.ofLp i))
  (hF_strict :
    (∃ x, m₁ x ≠ m₂ x) →
      0 <
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x))
  (hHJB₁ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * MFG.Uniqueness.spatialLaplacian u₁ x + H₀ x (MFG.Uniqueness.spatialGrad u₁ x) + lam₁ =
        F x (m₁ x))
  (hHJB₂ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ν * MFG.Uniqueness.spatialLaplacian u₂ x + H₀ x (MFG.Uniqueness.spatialGrad u₂ x) + lam₂ =
        F x (m₂ x))
  (hFP₁ :
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      AnalysisBase.Domains.IsPeriodic φ →
        ContDiff ℝ 2 φ →
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m₁ x *
                (-ν * MFG.Uniqueness.spatialLaplacian φ x +
                  ∑ i,
                    (DpH₀ x (MFG.Uniqueness.spatialGrad u₁ x)).ofLp i *
                      AnalysisBase.Domains.partialDeriv i φ x) =
            0)
  (hFP₂ :
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      AnalysisBase.Domains.IsPeriodic φ →
        ContDiff ℝ 2 φ →
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m₂ x *
                (-ν * MFG.Uniqueness.spatialLaplacian φ x +
                  ∑ i,
                    (DpH₀ x (MFG.Uniqueness.spatialGrad u₂ x)).ofLp i *
                      AnalysisBase.Domains.partialDeriv i φ x) =
            0) :
  m₁ = m₂
```

**Proof record:** [[Stationary-MFG-Unique-Density.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
