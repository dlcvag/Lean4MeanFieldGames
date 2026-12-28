---
type: "theorem"
title: "Reorganized Porretta cross-identity"
summary: "Pairing phi(u) against psi(m) - psi(m_0) eliminates spatial derivatives of u_T in favor of a terminal boundary integral."
tags: ["mfg", "weak-solutions", "a-priori-estimates", "porretta"]
aliases: []
lean: ["MFG.Weak.porretta_reorganized_cross_identity"]
challenge: "Challenges.MFG.Weak.CrossEstimates"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $T > 0$, let $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be $C^\infty$ functions whose spatial slices $u(t, \cdot)$ and $m(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for every $t \in [0, T]$, let $m_0, m_T, u_T : \mathbb{R}^d \to \mathbb{R}$ satisfy $m(0, x) = m_0(x)$, $m(T, x) = m_T(x)$, and $u(T, x) = u_T(x)$ for all $x \in \mathbb{R}^d$, and let $F : \mathbb{R} \to \mathbb{R}$. Writing $\partial_i$ for the [[Smooth-Periodic-Function|classical coordinate partial derivative]], $\Delta v = \sum_{i=1}^d \partial_i^2 v$, $\lvert Dv \rvert^2 = \sum_{i=1}^d (\partial_i v)^2$, $Dv \cdot Dw = \sum_{i=1}^d (\partial_i v)(\partial_i w)$, and $\operatorname{div}(w\,Du) = \sum_{i=1}^d \partial_i(w\,\partial_i u)$, suppose that for every $t \in [0, T]$ and every $x \in \mathbb{R}^d$,
$$
-\partial_t u(t, x) - \Delta u(t, x) + \frac{1}{2}\lvert Du(t, x) \rvert^2 = F(m(t, x)),
$$
$$
\partial_t m(t, x) - \Delta m(t, x) - \operatorname{div}(m(t, \cdot)\,Du(t, \cdot))(x) = 0.
$$
Then for every pair of $C^2$ functions $\phi, \psi : \mathbb{R} \to \mathbb{R}$, integrating over $(0, T]$ and the [[Torus-Measure|unit cell]] $(0, 1]^d$,
$$
\begin{aligned}
&\int_0^T \int_{(0,1]^d} F(m)\,\phi'(u)\,\psi(m)\,dx\,dt
  + \int_0^T \int_{(0,1]^d} \frac{\phi'(u)}{2}\,\lvert Du \rvert^2\,\big(\psi(m) + \psi(m_0)\big)\,dx\,dt \\
&\quad + \int_0^T \int_{(0,1]^d} \psi''(m)\,\lvert Dm \rvert^2\,\phi(u)\,dx\,dt
  + \int_0^T \int_{(0,1]^d} m\,\psi''(m)\,(Dm \cdot Du)\,\phi(u)\,dx\,dt \\
&= \int_0^T \int_{(0,1]^d} F(m)\,\phi'(u)\,\psi(m_0)\,dx\,dt \\
&\quad + \int_0^T \int_{(0,1]^d}
    \Big[\phi''(u)\big(\psi(m) - \psi(m_0)\big)
      + \big(\psi(m) - \psi'(m)\,m\big)\phi'(u)\Big]\lvert Du \rvert^2\,dx\,dt \\
&\quad + \int_{(0,1]^d} \big(\psi(m_0) - \psi(m_T)\big)\phi(u_T)\,dx
  + \int_0^T \int_{(0,1]^d} \Delta(\psi \circ m_0)\,\phi(u)\,dx\,dt.
\end{aligned}
$$

## Why it matters

Unlike [[Porretta-Cross-Identity]], this reorganized identity removes all spatial derivatives of $u_T$, replacing them by the boundary term $\int_{(0,1]^d} (\psi(m_0) - \psi(m_T))\phi(u_T)\,dx$ and separating the non-negative terms on the left-hand side. It is used directly to prove [[Porretta-Polynomial-Cross-Estimate]] and is the main algebraic engine for Porretta's exponential and polynomial estimates in Chapter 6 of Gomes–Pimentel–Voskanyan.

## Proof idea

Apply the same space-time adjoint pairing as in [[Porretta-Cross-Identity]], but with $A(t, x) = \phi(u(t, x))$ and $B(t, x) = \psi(m(t, x)) - \psi(m_0(x))$. Because $B(0, \cdot) = 0$, the time boundary term reduces to $-\int_{(0,1]^d} A(T, \cdot) B(T, \cdot)\,dx = \int_{(0,1]^d} (\psi(m_0) - \psi(m_T))\phi(u_T)\,dx$. Integrating the $\operatorname{div}(\psi(m_0)\,Du)\,\phi(u)$ and $(\psi(m) - \psi'(m)\,m)(\Delta u)\,\phi(u)$ terms by parts in space yields the cross term $m\,\psi''(m)(Dm \cdot Du)\phi(u)$ and combines the $\lvert Du \rvert^2$ coefficients into the displayed form.

## Fidelity

- **Source:** Gomes–Pimentel–Voskanyan (2016) (`GPV`), Chapter 6, §6.8, Lemma 6.20, printed p. 70.
- **Differences from source:**
  - The torus $\mathbb{T}^d$ is formalized in the hybrid Euclidean-cell model (`IsPeriodic`, `partialDeriv`, `euclideanCell`) with integration over $(0, 1]^d$, and $u, m$ are assumed globally $C^\infty$ on $\mathbb{R} \times \mathbb{R}^d$.
  - On printed p. 70, a line break between the second and third terms on the right-hand side of Lemma 6.20 omitted the binary $+$ sign before $\int_{\mathbb{T}^d} (\psi(m_0) - \psi(m_T))\phi(u_T)\,dx$. The proof on p. 70 confirms that this boundary term enters with a $+$ sign, which the Lean statement has. (In addition, display (6.20) on printed p. 71 flipped the sign of $\Delta(\psi \circ m_0)\,\phi(u)$; Lemma 6.20's $+$ sign here is the true identity.)
  - Only `ContDiff ℝ 2` regularity of $\phi$ and $\psi$ is assumed, without convexity or monotonicity.
- **Vacuity check:**
  - *Satisfiability:* Satisfied by constant-density solutions $m(t, x) = c$, $u(t, x) = u_T - F(c)(t - T)$ for any $c, u_T \in \mathbb{R}$, any $F$, and any $C^2$ functions $\phi, \psi$, as well as non-constant periodic solutions.
  - *Derivatives:* `ContDiff ℝ ∞` on $u, m$ (hence also on $m_0, m_T, u_T$) and `ContDiff ℝ 2` on $\phi, \psi$ guarantee that every `deriv` and `partialDeriv` is a genuine classical derivative.
  - *Integrals:* $F(m(t, x))$ agrees on $[0, T] \times \mathbb{R}^d$ with the continuous left-hand side of the Hamilton–Jacobi equation, so all integrands are continuous on $[0, T] \times [0, 1]^d$ (and $[0, 1]^d$ for the boundary term) and every Bochner integral is genuinely integrable.
  - *Division:* Only division by the constant $2$ appears.
  - *Edge case $d = 0$:* All spatial sums vanish and $m$ is constant in time, so both sides reduce to $\int_0^T F(m_0)\phi'(u(t))\psi(m_0)\,dt$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Weak.CrossEstimates`

**Lean:** `MFG.Weak.porretta_reorganized_cross_identity`, in `MFG.Weak.CrossEstimates`

```lean
MFG.Weak.porretta_reorganized_cross_identity {d : ℕ} {T : ℝ} (hT : 0 < T)
  {u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {m₀ m_T u_T : EuclideanSpace ℝ (Fin d) → ℝ}
  {F φ ψ : ℝ → ℝ} (hu_reg : ContDiff ℝ (↑⊤) (Function.uncurry u))
  (hm_reg : ContDiff ℝ (↑⊤) (Function.uncurry m))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t))
  (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m t))
  (hm₀ : ∀ (x : EuclideanSpace ℝ (Fin d)), m 0 x = m₀ x)
  (hm_T : ∀ (x : EuclideanSpace ℝ (Fin d)), m T x = m_T x)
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
  (((∫ (t : ℝ) in Set.Ioc 0 T,
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              F (m t x) * deriv φ (u t x) * ψ (m t x)) +
          ∫ (t : ℝ) in Set.Ioc 0 T,
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              (deriv φ (u t x) / 2 * ∑ i, AnalysisBase.Domains.partialDeriv i (u t) x ^ 2) *
                (ψ (m t x) + ψ (m₀ x))) +
        ∫ (t : ℝ) in Set.Ioc 0 T,
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            (deriv (deriv ψ) (m t x) * ∑ i, AnalysisBase.Domains.partialDeriv i (m t) x ^ 2) *
              φ (u t x)) +
      ∫ (t : ℝ) in Set.Ioc 0 T,
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (m t x * deriv (deriv ψ) (m t x) *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (m t) x *
                  AnalysisBase.Domains.partialDeriv i (u t) x) *
            φ (u t x) =
    (((∫ (t : ℝ) in Set.Ioc 0 T,
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              F (m t x) * deriv φ (u t x) * ψ (m₀ x)) +
          ∫ (t : ℝ) in Set.Ioc 0 T,
            ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
              (deriv (deriv φ) (u t x) * (ψ (m t x) - ψ (m₀ x)) +
                  (ψ (m t x) - deriv ψ (m t x) * m t x) * deriv φ (u t x)) *
                ∑ i, AnalysisBase.Domains.partialDeriv i (u t) x ^ 2) +
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (ψ (m₀ x) - ψ (m_T x)) * φ (u_T x)) +
      ∫ (t : ℝ) in Set.Ioc 0 T,
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
          (∑ i,
              AnalysisBase.Domains.partialDeriv i
                (AnalysisBase.Domains.partialDeriv i fun y => ψ (m₀ y)) x) *
            φ (u t x)
```

**Proof record:** [[Porretta-Reorganized-Cross-Identity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
