---
type: "theorem"
title: "Porretta auxiliary cross-identity"
summary: "Testing the viscous quadratic MFG system against C^2 compositions of u and m yields a symmetric space-time cross identity over the periodic unit cell."
tags: ["mfg", "weak-solutions", "a-priori-estimates", "porretta"]
aliases: []
lean: ["MFG.Weak.porretta_cross_identity"]
challenge: "Challenges.MFG.Weak.CrossEstimates"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$, let $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be $C^\infty$ functions whose spatial slices $u(t, \cdot)$ and $m(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for every $t \in [0, T]$, let $m_0, u_T : \mathbb{R}^d \to \mathbb{R}$ satisfy $m(0, x) = m_0(x)$ and $u(T, x) = u_T(x)$ for all $x \in \mathbb{R}^d$, and let $F : \mathbb{R} \to \mathbb{R}$. Writing $\partial_i$ for the [[Smooth-Periodic-Function|classical coordinate partial derivative]], $\Delta v = \sum_{i=1}^d \partial_i^2 v$, $\lvert Dv \rvert^2 = \sum_{i=1}^d (\partial_i v)^2$, $Dv \cdot Dw = \sum_{i=1}^d (\partial_i v)(\partial_i w)$, and $\operatorname{div}(w\,Du) = \sum_{i=1}^d \partial_i(w\,\partial_i u)$, suppose that for every $t \in [0, T]$ and every $x \in \mathbb{R}^d$,
$$
-\partial_t u(t, x) - \Delta u(t, x) + \frac{1}{2}\lvert Du(t, x) \rvert^2 = F(m(t, x)),
$$
$$
\partial_t m(t, x) - \Delta m(t, x) - \operatorname{div}(m(t, \cdot)\,Du(t, \cdot))(x) = 0.
$$
Then for every pair of $C^2$ functions $\phi, \psi : \mathbb{R} \to \mathbb{R}$, integrating over $(0, T]$ and the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\begin{aligned}
&\int_0^T \int_{(0,1]^d}
  \Big[\Delta(\phi \circ u_T) - Du \cdot D(\phi \circ u_T) + F(m)\,\phi'(u)
    + \Big(-\phi''(u) + \frac{\phi'(u)}{2}\Big)\lvert Du \rvert^2\Big]
  \big(\psi(m) - \psi(m_0)\big)\,dx\,dt \\
&\quad = \int_0^T \int_{(0,1]^d}
  \Big[\operatorname{div}\big(\psi(m_0)\,Du\big) + \Delta(\psi \circ m_0) -
  \psi''(m)\,\lvert Dm \rvert^2 - \big(\psi(m) - \psi'(m)\,m\big)\Delta u\Big]
  \big(\phi(u) - \phi(u_T)\big)\,dx\,dt.
\end{aligned}
$$

## Why it matters

This identity is the starting point for Porretta's cross-estimate method in the regularity theory of viscous mean-field game systems: choosing nonlinear test functions $\phi$ and $\psi$ produces integral controls on mixed powers of $u$, $m$, $F(m)$, and $\lvert Du \rvert^2$ without differentiating the PDE. Together with its reorganized form [[Porretta-Reorganized-Cross-Identity]], it underpins polynomial estimates such as [[Porretta-Polynomial-Cross-Estimate]].

## Proof idea

Set $A(t, x) = \phi(u(t, x)) - \phi(u_T(x))$ and $B(t, x) = \psi(m(t, x)) - \psi(m_0(x))$. Both are $C^2$ and spatially $\mathbb{Z}^d$-periodic, with $A(T, \cdot) = 0$ and $B(0, \cdot) = 0$. Integrating by parts in space (using periodicity on $(0, 1]^d$) and in time (using Fubini's theorem and the fundamental theorem of calculus) shows that the backward drift-diffusion operator $-\partial_t - \Delta + Du \cdot D$ applied to $A$ paired with $B$ equals the forward adjoint operator $\partial_t - \operatorname{div}(\cdot\,Du) - \Delta$ applied to $B$ paired with $A$, because the boundary term $\int_{(0,1]^d} (A(0, \cdot)B(0, \cdot) - A(T, \cdot)B(T, \cdot))\,dx$ vanishes identically. Expanding both operators by the chain rule and substituting the Hamilton–Jacobi and Fokker–Planck equations yields the identity.

## Fidelity

- **Source:** Gomes–Pimentel–Voskanyan (2016) (`GPV`), Chapter 6, §6.7, Lemma 6.15, printed p. 68.
- **Differences from source:**
  - The torus $\mathbb{T}^d$ is formalized in the hybrid Euclidean-cell model (`IsPeriodic`, `partialDeriv`, `euclideanCell`) with integration over $(0, 1]^d$ rather than on the quotient manifold.
  - Smoothness of $u$ and $m$ is stated globally on $\mathbb{R} \times \mathbb{R}^d$ via `ContDiff ℝ ∞ (Function.uncurry u)` and `ContDiff ℝ ∞ (Function.uncurry m)` rather than only on $[0, T] \times \mathbb{T}^d$.
  - Only `ContDiff ℝ 2` regularity of $\phi$ and $\psi$ is assumed (matching the statement of Lemma 6.15; the proof prose on p. 68 mentions convex and increasing $\phi, \psi$, which are not needed for the identity). No continuity hypothesis on $F$ and no positivity or mass hypothesis on $m$ are required.
- **Vacuity check:**
  - *Satisfiability:* The hypotheses are satisfied by constant-density solutions $m(t, x) = c$, $u(t, x) = u_T - F(c)(t - T)$ for any $c, u_T \in \mathbb{R}$, any $F$, and any $C^2$ functions $\phi, \psi$, as well as non-constant periodic solutions (e.g. via the Hopf–Cole transform when $F \equiv 0$).
  - *Derivatives:* `ContDiff ℝ ∞` on $u, m$ (hence also on $m_0 = m(0, \cdot)$ and $u_T = u(T, \cdot)$) and `ContDiff ℝ 2` on $\phi, \psi$ ensure that every `deriv` and `partialDeriv` in the hypotheses and conclusion is a genuine classical derivative and never triggers Mathlib's zero fallback.
  - *Integrals:* On $[0, T] \times \mathbb{R}^d$, $F(m(t, x))$ agrees pointwise with the continuous left-hand side of the Hamilton–Jacobi equation, so all integrands are continuous on the compact closure $[0, T] \times [0, 1]^d$ and every Bochner integral is genuinely integrable.
  - *Division:* Only division by the constant $2$ appears.
  - *Edge case $d = 0$:* All spatial sums are empty and $m$ is constant in time, so both sides reduce to $0 = 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Weak.CrossEstimates`

**Lean:** `MFG.Weak.porretta_cross_identity`, in `MFG.Weak.CrossEstimates`

```lean
MFG.Weak.porretta_cross_identity {d : ℕ} {T : ℝ} (hT : 0 < T)
  {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m₀ u_T : EuclideanSpace ℝ (Fin d) → ℝ} {F φ ψ : ℝ → ℝ}
  (hu_reg : ContDiff ℝ (↑⊤) (Function.uncurry u)) (hm_reg : ContDiff ℝ (↑⊤) (Function.uncurry m))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m t))
  (hm₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), m 0 x = m₀ x)
  (hu_T : ∀ (x : EuclideanSpace ℝ (Fin d)), u T x = u_T x)
  (hhj :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        -deriv (fun s => u s x) t -
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i (u t)) x +
            1 / 2 * ∑ i, AnalysisBase.Domains.partialDeriv i (u t) x ^ 2 =
          F (m t x))
  (hfp :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => m s x) t -
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i (m t)) x -
            ∑ i,
              AnalysisBase.Domains.partialDeriv i
                (fun y => m t y * AnalysisBase.Domains.partialDeriv i (u t) y) x =
          0)
  (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
  ∫ (t : ℝ) in Set.Ioc 0 T,
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        (∑ i,
                  AnalysisBase.Domains.partialDeriv i
                    (AnalysisBase.Domains.partialDeriv i fun y => φ (u_T y)) x -
                ∑ i,
                  AnalysisBase.Domains.partialDeriv i (u t) x *
                    AnalysisBase.Domains.partialDeriv i (fun y => φ (u_T y)) x +
              F (m t x) * deriv φ (u t x) +
            (-deriv (deriv φ) (u t x) + deriv φ (u t x) / 2) *
              ∑ i, AnalysisBase.Domains.partialDeriv i (u t) x ^ 2) *
          (ψ (m t x) - ψ (m₀ x)) =
    ∫ (t : ℝ) in Set.Ioc 0 T,
      ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        (∑ i,
                  AnalysisBase.Domains.partialDeriv i
                    (fun y => ψ (m₀ y) * AnalysisBase.Domains.partialDeriv i (u t) y) x +
                ∑ i,
                  AnalysisBase.Domains.partialDeriv i
                    (AnalysisBase.Domains.partialDeriv i fun y => ψ (m₀ y)) x -
              deriv (deriv ψ) (m t x) * ∑ i, AnalysisBase.Domains.partialDeriv i (m t) x ^ 2 -
            (ψ (m t x) - deriv ψ (m t x) * m t x) *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i (u t)) x) *
          (φ (u t x) - φ (u_T x))
```

**Proof record:** [[Porretta-Cross-Identity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
