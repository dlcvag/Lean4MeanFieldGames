---
type: "theorem"
title: "Stationary Lasry–Lions integral pairing identity"
summary: "Project lemma: for two classical periodic solutions of a stationary HJB equation and a weak transport equation with an independently supplied flux and signed densities of equal mass, the Lasry–Lions cross-pairing integral is zero."
tags: ["mfg", "uniqueness", "stationary", "lasry-lions", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_lasryLions_pairing"]
challenge: "Challenges.MFG.Uniqueness.StationaryDensity"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d$ be a natural number, let $\nu, \lambda_1, \lambda_2 \in \mathbb{R}$ (of any sign), let $H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ be a function, let $D_p H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ be a vector field (the flux), let $F : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $u_1, u_2, m_1, m_2 : \mathbb{R}^d \to \mathbb{R}$. The flux $D_p H_0$ is supplied independently of $H_0$: it is not assumed to be the gradient of $H_0$ in $p$, and $H_0$ is not assumed differentiable or convex. The functions $m_1, m_2$ are real valued and may change sign; they are not assumed to be probability densities. Assume that:
- $u_1, u_2, m_1, m_2$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]], $u_1, u_2 \in C^2(\mathbb{R}^d)$, and $m_1, m_2$ are continuous;
- for every $u \in C^2(\mathbb{R}^d)$, periodic or not, and $i \in \{1, \dots, d\}$, the maps $x \mapsto H_0(x, D u(x))$ and $x \mapsto (D_p H_0(x, D u(x)))_i$ are continuous, where $D u$ is the [[Euclidean-Spatial-Gradient|spatial gradient]] of $u$;
- for every continuous $m : \mathbb{R}^d \to \mathbb{R}$, of any sign, the map $x \mapsto F(x, m(x))$ is continuous;
- $m_1$ and $m_2$ have equal mass on the [[Torus-Measure|unit cell]] $(0, 1]^d$, namely $\int_{(0,1]^d} m_1(x)\, dx = \int_{(0,1]^d} m_2(x)\, dx$ (the common value is arbitrary, not necessarily $1$);
- for every $x \in \mathbb{R}^d$ and $k \in \{1, 2\}$,
$$
-\nu \Delta u_k(x) + H_0(x, D u_k(x)) + \lambda_k = F(x, m_k(x)),
$$
where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]];
- for every [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] $\varphi \in C^2(\mathbb{R}^d)$ and $k \in \{1, 2\}$,
$$
\int_{(0,1]^d} m_k(x)\Bigl(-\nu \Delta \varphi(x) + \sum_{i=1}^d (D_p H_0(x, D u_k(x)))_i \, \partial_i \varphi(x)\Bigr)\, dx = 0,
$$
where $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]]. That is, $m_k$ is a weak solution of the stationary transport equation $-\nu \Delta m_k - \operatorname{div}(m_k\, D_p H_0(x, D u_k)) = 0$ with the supplied flux.

Then
$$
\begin{aligned}
\int_{(0,1]^d} \Biggl(&(F(x, m_1(x)) - F(x, m_2(x)))(m_1(x) - m_2(x)) \\
&+ \bigl(-H_0(x, D u_1(x)) + H_0(x, D u_2(x))\bigr)(m_1(x) - m_2(x)) \\
&+ \sum_{i=1}^d \bigl(m_1(x) (D_p H_0(x, D u_1(x)))_i - m_2(x) (D_p H_0(x, D u_2(x)))_i\bigr)(\partial_i u_1(x) - \partial_i u_2(x))\Biggr)\, dx = 0.
\end{aligned}
$$

## Why it matters

It is the core algebraic-integral identity behind [[Stationary-MFG-Unique-Density]] and [[Stationary-MFG-Unique-Grad-And-Value-Mod-Const]].

## Proof idea

Test both weak Fokker–Planck equations with $\varphi = u_1 - u_2 \in C^2_{\mathrm{per}}(\mathbb{R}^d)$, subtract the two identities, substitute $-\nu \Delta(u_1 - u_2)$ from the difference of the two HJB equations, and use equal cell mass $\int_{(0,1]^d} m_1 = \int_{(0,1]^d} m_2$ to cancel $(\lambda_1 - \lambda_2)\int_{(0,1]^d}(m_1 - m_2)$.

## Fidelity

**Project lemma.** No source prints this statement. It is the stationary analogue of identity (1.23) in the uniqueness proof of Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, proof of Theorem 1.3, printed p. 13 (`literature/books/GomesPimentelVoskanyan2016.pdf`), and a step toward uniqueness for the stationary system that `plan.md` §14 names as the project's representative MFG target. GPV's (1.23) is a time-dependent identity for the quadratic Hamiltonian $|p|^2/2$, $\frac{d}{dt}\int \tilde u \tilde m = \ldots$, obtained by multiplying the difference of the Hamilton–Jacobi equations by $\tilde m$ and of the Fokker–Planck equations by $\tilde u$; the book states the stationary system (1.21), p. 12, but no stationary pairing identity. This note does not count toward that book's coverage.

How this note differs from what the source's argument uses:

- **Independent flux.** In the source the drift is $D_p H$, the momentum gradient of the Hamiltonian (for (1.1), $D u$). Here $D_p H_0$ is an arbitrary vector field with only the composition continuity stated; the identity is algebraic and holds for any pair $(H_0, D_p H_0)$. For example, with $d = 1$, $u_1 = u_2 = 0$, $H_0 = F = 0$, $\lambda_1 = \lambda_2 = 0$, $D_p H_0 = 1$ and $m_1 = m_2 = -1$, every hypothesis holds (the transport identity reads $-\int_{(0,1]} \varphi' = 0$ by periodicity), and the identity reads $0 = 0$, although the flux is not the derivative of $H_0$ and the densities are negative.
- **Signed densities, equal mass.** The source's densities are probability densities, $m \ge 0$ with $\int m = 1$. Here $m_1, m_2$ are arbitrary continuous periodic real functions, and only $\int m_1 = \int m_2$ is assumed, which is exactly what cancels $(\lambda_1 - \lambda_2) \int (m_1 - m_2)$.
- **Local coupling.** GPV §1.1.5 treats a nonlocal coupling $F(x, m)$ on probability measures and says the local case is analogous. Here the coupling is local, $F(x, m(x))$ with $F : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, the setting of `plan.md` §14; the nonlocal case would need a separate statement.
- **No sign conditions.** The viscosity $\nu$ is any real number, and no convexity of $H_0$ or monotonicity of $F$ is assumed: the identity needs none. Those enter only in the uniqueness results that use it.

In Lean, `_hm₁_per` and `_hm₂_per` appear in the signature even though the proof does not use periodicity of $m_1, m_2$ (the transport equations are already given in integral form over the cell). The composition-continuity hypotheses `hH₀_cont`, `hDpH₀_cont` and `hF_cont` are quantified over all $C^2$ functions $u$, periodic or not, and all continuous real functions $m$; they hold whenever $H_0$, $D_p H_0$ and $F$ are jointly continuous.

Vacuity check: all integrands on `euclideanCell d` are continuous and periodic, hence bounded and genuinely integrable on the cell, so Lean's convention that a non-integrable integral is $0$ plays no role; `ContDiff ℝ 2` on $u_1, u_2$ and on the test functions makes every derivative genuine. The hypotheses are satisfiable, for example by $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $\lambda_1 = \lambda_2 = 0$, $H_0 = 0$, $D_p H_0 = 0$, $F = 0$, or in the source's setting by $H_0(x, p) = |p|^2/2$, $D_p H_0 = p$, $F(x, r) = r$, $u_k = 0$, $m_k = 1$, $\lambda_k = 1$ (no Lean example). The challenge target is in `Challenges/MFG/Uniqueness/StationaryDensity.lean`; the gradient and Laplacian are defined in `lean/MFG/Spec/Uniqueness/Basic.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryDensity`

**Lean:** `MFG.Uniqueness.stationary_lasryLions_pairing`, in `MFG.Uniqueness.StationaryDensity`

```lean
MFG.Uniqueness.stationary_lasryLions_pairing {d : ℕ} (ν : ℝ)
  (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ)
  (lam₁ lam₂ : ℝ) (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
  (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂) (_hm₁_per : AnalysisBase.Domains.IsPeriodic m₁)
  (_hm₂_per : AnalysisBase.Domains.IsPeriodic m₂) (hu₁_reg : ContDiff ℝ 2 u₁)
  (hu₂_reg : ContDiff ℝ 2 u₂) (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
  (hH₀_cont :
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 u → Continuous fun x => H₀ x (MFG.Uniqueness.spatialGrad u x))
  (hDpH₀_cont :
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous fun x => (DpH₀ x (MFG.Uniqueness.spatialGrad u x)).ofLp i)
  (hF_cont : ∀ (m : EuclideanSpace ℝ (Fin d) → ℝ), Continuous m → Continuous fun x => F x (m x))
  (hm_mass :
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₁ x =
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₂ x)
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
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      (F x (m₁ x) - F x (m₂ x)) * (m₁ x - m₂ x) +
        ((-H₀ x (MFG.Uniqueness.spatialGrad u₁ x) + H₀ x (MFG.Uniqueness.spatialGrad u₂ x)) *
            (m₁ x - m₂ x) +
          ∑ i,
            (m₁ x * (DpH₀ x (MFG.Uniqueness.spatialGrad u₁ x)).ofLp i -
                m₂ x * (DpH₀ x (MFG.Uniqueness.spatialGrad u₂ x)).ofLp i) *
              (AnalysisBase.Domains.partialDeriv i u₁ x -
                AnalysisBase.Domains.partialDeriv i u₂ x)) =
    0
```

**Proof record:** [[Stationary-Lasry-Lions-Pairing.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
