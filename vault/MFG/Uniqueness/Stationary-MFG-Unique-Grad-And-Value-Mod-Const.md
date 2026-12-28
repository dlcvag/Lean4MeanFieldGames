---
type: "theorem"
title: "Full uniqueness for the stationary MFG system modulo constants"
summary: "Under nonnegative viscosity, positive densities, strict convexity of the Hamiltonian, and strict coupling monotonicity, a stationary periodic MFG solution has unique density, ergodic constant, gradient, and value up to an additive constant."
tags: ["mfg", "uniqueness", "stationary", "lasry-lions", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const"]
challenge: "Challenges.MFG.Uniqueness.StationaryValue"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $\nu, \lambda_1, \lambda_2 \in \mathbb{R}$ with $\nu \ge 0$, let $H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$, let $D_p H_0 : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$, let $F : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $u_1, u_2, m_1, m_2 : \mathbb{R}^d \to \mathbb{R}$. Assume that:
- $u_1, u_2, m_1, m_2$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]], $u_1, u_2 \in C^2(\mathbb{R}^d)$, and $m_1, m_2$ are continuous with $m_1(x) > 0$ and $m_2(x) > 0$ for all $x \in \mathbb{R}^d$;
- $m_1$ and $m_2$ have unit mass on the [[Torus-Measure|unit cell]] $(0, 1]^d$, namely $\int_{(0,1]^d} m_1(x)\, dx = 1$ and $\int_{(0,1]^d} m_2(x)\, dx = 1$;
- for every $u \in C^2(\mathbb{R}^d)$ and $i \in \{1, \dots, d\}$, the maps $x \mapsto H_0(x, D u(x))$ and $x \mapsto (D_p H_0(x, D u(x)))_i$ are continuous, where $D u$ is the [[Euclidean-Spatial-Gradient|spatial gradient]] of $u$, and for every continuous $m : \mathbb{R}^d \to \mathbb{R}$, $x \mapsto F(x, m(x))$ is continuous;
- $H_0$ is strictly convex in the supporting-hyperplane sense: for all $x, p, q \in \mathbb{R}^d$ with $p \ne q$,
$$
0 < H_0(x, q) - H_0(x, p) - \sum_{i=1}^d (D_p H_0(x, p))_i (q_i - p_i);
$$
- if $m_1(x) \ne m_2(x)$ for some $x \in \mathbb{R}^d$, then $\int_{(0,1]^d} (F(x, m_1(x)) - F(x, m_2(x)))(m_1(x) - m_2(x))\, dx > 0$;
- for every $x \in \mathbb{R}^d$ and $k \in \{1, 2\}$, $-\nu \Delta u_k(x) + H_0(x, D u_k(x)) + \lambda_k = F(x, m_k(x))$, where $\Delta$ is the [[Euclidean-Spatial-Laplacian|spatial Laplacian]];
- for every [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] $\varphi \in C^2(\mathbb{R}^d)$ and $k \in \{1, 2\}$,
$$
\int_{(0,1]^d} m_k(x)\Bigl(-\nu \Delta \varphi(x) + \sum_{i=1}^d (D_p H_0(x, D u_k(x)))_i \, \partial_i \varphi(x)\Bigr)\, dx = 0,
$$
where $\partial_i$ is the $i$-th [[Smooth-Periodic-Function|coordinate partial derivative]].

Then $m_1 = m_2$, $\lambda_1 = \lambda_2$, $D u_1 = D u_2$, and there exists a constant $c \in \mathbb{R}$ such that $u_1(x) - u_2(x) = c$ for every $x \in \mathbb{R}^d$.

## Why it matters

It completes the uniqueness theory for the stationary ergodic mean-field game system on the torus: density, ergodic constant, and optimal gradient are uniquely determined, and the value function is unique up to the unavoidable additive constant.

## Proof idea

First obtain $m_1 = m_2$ from [[Stationary-MFG-Unique-Density]] and then $\lambda_1 = \lambda_2$ from [[Stationary-Ergodic-HJB-Unique-Lambda]]. Substituting $m_1 = m_2$ into [[Stationary-Lasry-Lions-Pairing]] shows that the nonnegative continuous Bregman integrand integrates to zero over $(0,1]^d$, hence vanishes on the open cell $(0,1)^d$. Positivity of $m_1, m_2$ and strict convexity of $H_0$ force $D u_1 = D u_2$ on $(0,1)^d$, hence everywhere by continuity and periodicity of $\partial_i(u_1 - u_2)$. Finally, vanishing gradient on $\mathbb{R}^d$ implies $u_1 - u_2$ is constant.

## Fidelity

**Project lemma.** No source prints this statement. Gomes, Pimentel, and Voskanyan (2016), Chapter 1, §1.1.5, Theorem 1.3, printed p. 13, proves uniqueness of the density for a time-dependent system with a quadratic Hamiltonian, and `plan.md` §14 ("Representative MFG Target") asks only for $m_1 = m_2$ in the stationary system and says that fuller uniqueness needs a separate statement. The conclusion here, $D u_1 = D u_2$ and $u_1 - u_2$ constant, is such a statement, added by the project as a consequence of [[Stationary-MFG-Unique-Density]]'s argument. It carries the tag `project-lemma`, and its only evidence is the panel's agreement and the proof sketch in the audit comparison.

**Restricted case.** Two hypotheses restrict what the source treats. First, the source (p. 13) treats nonlocal couplings $F(x, m)$ on probability measures and says the local case is analogous; this note covers only the local, separated coupling $F(x, m(x))$ with $F : \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, so the nonlocal coupling is not covered, and the scalar $F(x, r)$ is the setting of the project's representative stationary target. Second, the densities are required to be strictly positive, $m_1, m_2 > 0$, where the source and `plan.md` §14 ask only $m \ge 0$; positivity is what lets the proof upgrade $m_1 = m_2$ to $D u_1 = D u_2$, and the statement is not claimed for densities that vanish somewhere. This note does not count as the source's result.

Strict positivity $m_1, m_2 > 0$ and strict supporting-hyperplane convexity of $H_0(x, \cdot)$ are used to upgrade $m_1 = m_2$ to $D u_1 = D u_2$ and $u_1 - u_2 \equiv c$ (covering both $\nu = 0$ and $\nu > 0$ without invoking a strong elliptic maximum principle). Vacuity check: all derivatives are genuine (`ContDiff ℝ 2` on $u_1, u_2$), all integrands on `euclideanCell d` are continuous hence genuinely integrable, and the hypotheses are satisfied by constant equilibria such as $u_1 = u_2 = 0$, $m_1 = m_2 = 1$, $\lambda_1 = \lambda_2 = 1$, $H_0(x, p) = \frac{1}{2}|p|^2$, $D_p H_0(x, p) = p$, $F(x, r) = r$. Stated in the challenge `Challenges.MFG.Uniqueness.StationaryValue`; the derivatives `spatialGrad` and `spatialLaplacian` it uses are in `lean/MFG/Spec/Uniqueness/Basic.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.StationaryValue`

**Lean:** `MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const`, in `MFG.Uniqueness.StationaryValue`

```lean
MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
  (H₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (DpH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ)
  (lam₁ lam₂ : ℝ) (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
  (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂) (hm₁_per : AnalysisBase.Domains.IsPeriodic m₁)
  (hm₂_per : AnalysisBase.Domains.IsPeriodic m₂) (hu₁_reg : ContDiff ℝ 2 u₁)
  (hu₂_reg : ContDiff ℝ 2 u₂) (hm₁_cont : Continuous m₁) (hm₂_cont : Continuous m₂)
  (hm₁_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m₁ x)
  (hm₂_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m₂ x)
  (hm₁_mass : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₁ x = 1)
  (hm₂_mass : ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m₂ x = 1)
  (hH₀_cont :
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 2 u → Continuous fun x => H₀ x (MFG.Uniqueness.spatialGrad u x))
  (hDpH₀_cont :
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d),
      ContDiff ℝ 2 u → Continuous fun x => (DpH₀ x (MFG.Uniqueness.spatialGrad u x)).ofLp i)
  (hF_cont : ∀ (m : EuclideanSpace ℝ (Fin d) → ℝ), Continuous m → Continuous fun x => F x (m x))
  (hH₀_strict_conv :
    ∀ (x p q : EuclideanSpace ℝ (Fin d)),
      p ≠ q → 0 < H₀ x q - H₀ x p - ∑ i, (DpH₀ x p).ofLp i * (q.ofLp i - p.ofLp i))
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
  m₁ = m₂ ∧
    lam₁ = lam₂ ∧
      MFG.Uniqueness.spatialGrad u₁ = MFG.Uniqueness.spatialGrad u₂ ∧
        ∃ c, ∀ (x : EuclideanSpace ℝ (Fin d)), u₁ x - u₂ x = c
```

**Proof record:** [[Stationary-MFG-Unique-Grad-And-Value-Mod-Const.proof]]

## Lean dependencies

- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
