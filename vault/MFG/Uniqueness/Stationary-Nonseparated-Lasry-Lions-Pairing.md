---
type: "theorem"
title: "Non-separated stationary Lasry–Lions pairing"
summary: "Cross-testing two solutions of a general non-separated stationary discounted or ergodic MFG system cancels the linear, diffusion, source, and ergodic terms."
tags: ["mfg", "uniqueness", "stationary", "lasry-lions", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_nonseparated_lasryLions_pairing"]
challenge: "Challenges.MFG.Uniqueness.StationaryDensity"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $\gamma, \nu, \lambda_1, \lambda_2 \in \mathbb{R}$, let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, let $D_p H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$, and let $V, G, u_1, u_2, m_1, m_2 : \mathbb{R}^d \to \mathbb{R}$. Assume that:
- $u_1, u_2$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] and $u_1, u_2 \in C^2(\mathbb{R}^d)$, and $m_1, m_2, G$ are continuous;
- for every $u \in C^2(\mathbb{R}^d)$, continuous $m : \mathbb{R}^d \to \mathbb{R}$, and $i \in \{1, \dots, d\}$, the maps $x \mapsto H(x, D u(x), m(x))$ and $x \mapsto (D_p H(x, D u(x), m(x)))_i$ are continuous, where $D u$ is the [[Euclidean-Spatial-Gradient|spatial gradient]] of $u$;
- $(\lambda_1 - \lambda_2)\bigl(\int_{(0,1]^d} m_1(x)\, dx - \int_{(0,1]^d} m_2(x)\, dx\bigr) = 0$ on the [[Torus-Measure|unit cell]] $(0, 1]^d$;
- for every $x \in \mathbb{R}^d$ and $k \in \{1, 2\}$,
$$
\gamma u_k(x) - \nu \Delta u_k(x) + H(x, D u_k(x), m_k(x)) + \lambda_k = V(x),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]];
- for every [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] $\varphi \in C^2(\mathbb{R}^d)$ and $k \in \{1, 2\}$,
$$
\int_{(0,1]^d} \Biggl(m_k(x)\Bigl(\gamma \varphi(x) - \nu \Delta \varphi(x) + \sum_{i=1}^d (D_p H(x, D u_k(x), m_k(x)))_i \, \partial_i \varphi(x)\Bigr) - G(x)\varphi(x)\Biggr)\, dx = 0,
$$
where $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then
$$
\begin{aligned}
\int_{(0,1]^d} \Biggl(&\bigl(-H(x, D u_1(x), m_1(x)) + H(x, D u_2(x), m_2(x))\bigr)(m_1(x) - m_2(x)) \\
&+ \sum_{i=1}^d \bigl(m_1(x) (D_p H(x, D u_1(x), m_1(x)))_i - m_2(x) (D_p H(x, D u_2(x), m_2(x)))_i\bigr)(\partial_i u_1(x) - \partial_i u_2(x))\Biggr)\, dx = 0.
\end{aligned}
$$

## Why it matters

It unifies the Lasry–Lions cross-testing identity for both discounted stationary systems (where $\lambda_1 = \lambda_2 = 0$ and $G$ is a source density) and ergodic stationary systems (where $\gamma = 0$, $G = 0$, and $\int m_1 = \int m_2$) with general non-separated Hamiltonians.

## Proof idea

Test both weak Fokker–Planck equations with $\varphi = u_1 - u_2$, subtract them so that the source term $G \varphi$ cancels, substitute $\gamma(u_1 - u_2) - \nu \Delta(u_1 - u_2)$ from the difference of the two HJB equations so that $V$ cancels, and use the vanishing product $(\lambda_1 - \lambda_2)(\int m_1 - \int m_2) = 0$.

## Fidelity

Project lemma: no source prints this statement. Ferreira–Gomes–Üçer (2025), §2.4, printed p. 16, discusses the pairing for a discounted first-order system with a Hamiltonian that may be singular at zero density, in weak or Sobolev solution spaces, and does not print this identity; it is context only. This note proves only a classical regular subclass: $u_1, u_2$ are periodic $C^2$, $m_1, m_2, G$ are continuous, the HJB equations hold pointwise, and the Hamiltonian is a real function with $H(x, Du, m)$ and $D_pH(x, Du, m)_i$ continuous in $x$ for every $C^2$ function $u$ and every continuous real-valued $m$, including negative and zero densities. It does not cover Hamiltonians singular at $m = 0$ such as $\lVert p\rVert^2/2 - \log m$, which fail this continuity hypothesis, and it covers both the second-order ($\nu \ne 0$) and the ergodic ($\lambda_k$) cases, which that section does not print. The proof idea above is the project's own.

Note that $V$ is not assumed continuous and $m_1, m_2$ are not assumed periodic here because $V$ cancels algebraically before integration and the weak Fokker–Planck equations are already given on `euclideanCell d`. Vacuity check: continuity of $m_1, m_2, G$, $H(x, D u, m)$, $D_p H(x, D u, m)_i$, and $C^2$ regularity of $u_1, u_2$ make all derivatives genuine and all integrands on `euclideanCell d` genuinely integrable; the hypotheses are satisfiable (e.g. $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $\gamma = \nu = \lambda_1 = \lambda_2 = 0$, $H = 0$, $D_p H = 0$, $V = G = 0$). Its challenge is `Challenges.MFG.Uniqueness.StationaryDensity`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryDensity`

**Lean:** `MFG.Uniqueness.stationary_nonseparated_lasryLions_pairing`, in `MFG.Uniqueness.StationaryDensity`

```lean
MFG.Uniqueness.stationary_nonseparated_lasryLions_pairing {d : ℕ} (γ ν : ℝ)
  (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
  (DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (V G u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
  (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁) (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
  (hu₁_reg : ContDiff ℝ 2 u₁) (hu₂_reg : ContDiff ℝ 2 u₂) (hm₁_cont : Continuous m₁)
  (hm₂_cont : Continuous m₂) (hG_cont : Continuous G)
  (hH_cont :
    ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 u →
        Continuous m → Continuous fun x => H x (MFG.Uniqueness.spatialGrad u x) (m x))
  (hDpH_cont :
    ∀ (u m : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u →
        Continuous m → Continuous fun x => (DpH x (MFG.Uniqueness.spatialGrad u x) (m x)).ofLp i)
  (hlam_mass :
    (lam₁ - lam₂) *
        ((∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₁ x) -
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₂ x) =
      0)
  (hHJB₁ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      γ * u₁ x - ν * MFG.Uniqueness.spatialLaplacian u₁ x +
            H x (MFG.Uniqueness.spatialGrad u₁ x) (m₁ x) +
          lam₁ =
        V x)
  (hHJB₂ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      γ * u₂ x - ν * MFG.Uniqueness.spatialLaplacian u₂ x +
            H x (MFG.Uniqueness.spatialGrad u₂ x) (m₂ x) +
          lam₂ =
        V x)
  (hFP₁ :
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      AnalysisBase.Domains.IsPeriodic φ →
        ContDiff ℝ 2 φ →
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m₁ x *
                  (γ * φ x - ν * MFG.Uniqueness.spatialLaplacian φ x +
                    ∑ i,
                      (DpH x (MFG.Uniqueness.spatialGrad u₁ x) (m₁ x)).ofLp i *
                        AnalysisBase.Domains.partialDeriv i φ x) -
                G x * φ x =
            0)
  (hFP₂ :
    ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      AnalysisBase.Domains.IsPeriodic φ →
        ContDiff ℝ 2 φ →
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              m₂ x *
                  (γ * φ x - ν * MFG.Uniqueness.spatialLaplacian φ x +
                    ∑ i,
                      (DpH x (MFG.Uniqueness.spatialGrad u₂ x) (m₂ x)).ofLp i *
                        AnalysisBase.Domains.partialDeriv i φ x) -
                G x * φ x =
            0) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      (-H x (MFG.Uniqueness.spatialGrad u₁ x) (m₁ x) +
            H x (MFG.Uniqueness.spatialGrad u₂ x) (m₂ x)) *
          (m₁ x - m₂ x) +
        ∑ i,
          (m₁ x * (DpH x (MFG.Uniqueness.spatialGrad u₁ x) (m₁ x)).ofLp i -
              m₂ x * (DpH x (MFG.Uniqueness.spatialGrad u₂ x) (m₂ x)).ofLp i) *
            (AnalysisBase.Domains.partialDeriv i u₁ x - AnalysisBase.Domains.partialDeriv i u₂ x) =
    0
```

**Proof record:** [[Stationary-Nonseparated-Lasry-Lions-Pairing.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
