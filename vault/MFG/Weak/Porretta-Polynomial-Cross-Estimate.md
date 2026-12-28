---
type: "theorem"
title: "Polynomial Porretta cross-estimate"
summary: "For smooth periodic solutions of the viscous quadratic MFG system with non-decreasing non-negative coupling, the polynomial cross integrals of m F(m) u^(r-1) and u^(r-1) |Du|^2 (m + m_0) are bounded by C times the integral of u^(r-1) plus c_r."
tags: ["mfg", "weak-solutions", "a-priori-estimates", "porretta"]
aliases: []
lean: ["MFG.Weak.porretta_polynomial_cross_estimate"]
challenge: "Challenges.MFG.Weak.CrossEstimates"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, $T > 0$, $\kappa_0 > 0$, $M_1, M_2 \in \mathbb{R}$, and let $F : \mathbb{R} \to \mathbb{R}$ be non-decreasing on $\mathbb{R}$ and satisfy $F(z) \ge 0$ for all $z \ge 0$. Then there exists a constant $C > 0$ such that for every real $r \ge 1$ there exists $c_r > 0$ with the following property. Let $u, m : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be $C^\infty$ functions whose spatial slices $u(t, \cdot)$ and $m(t, \cdot)$ are [[Smooth-Periodic-Function|$\mathbb{Z}^d$-periodic]] for every $t \in [0, T]$, with $m(t, x) \ge 0$ for all $t \in [0, T]$ and $x \in \mathbb{R}^d$, and let $m_0, u_T : \mathbb{R}^d \to \mathbb{R}$ satisfy $m(0, x) = m_0(x)$ and $u(T, x) = u_T(x)$ for all $x \in \mathbb{R}^d$. Writing $\partial_i$ for the [[Smooth-Periodic-Function|classical coordinate partial derivative]], $\Delta v = \sum_{i=1}^d \partial_i^2 v$, $\lvert Dv \rvert^2 = \sum_{i=1}^d (\partial_i v)^2$, and $\operatorname{div}(w\,Du) = \sum_{i=1}^d \partial_i(w\,\partial_i u)$, suppose that
$$
\int_{(0,1]^d} m_0(x)\,dx = 1, \qquad m_0(x) \ge \kappa_0 \quad \text{for all } x \in \mathbb{R}^d,
$$
where $(0, 1]^d$ is the [[Torus-Measure|unit cell]], that for all $x \in \mathbb{R}^d$ and all $i, j \in \{1, \dots, d\}$,
$$
\lvert m_0(x) \rvert \le M_1, \qquad \lvert \partial_i m_0(x) \rvert \le M_1,
$$
$$
u_T(x) \ge 1, \qquad \lvert u_T(x) \rvert \le M_2, \qquad \lvert \partial_i u_T(x) \rvert \le M_2, \qquad \lvert \partial_i \partial_j u_T(x) \rvert \le M_2,
$$
and that $(u, m)$ solves the viscous quadratic mean-field game system on $[0, T] \times \mathbb{R}^d$:
$$
-\partial_t u(t, x) - \Delta u(t, x) + \frac{1}{2}\lvert Du(t, x) \rvert^2 = F(m(t, x)),
$$
$$
\partial_t m(t, x) - \Delta m(t, x) - \operatorname{div}(m(t, \cdot)\,Du(t, \cdot))(x) = 0.
$$
Then
$$
\int_0^T \int_{(0,1]^d} m\,F(m)\,u^{r-1}\,dx\,dt
  + \int_0^T \int_{(0,1]^d} u^{r-1}\,\lvert Du \rvert^2\,(m + m_0)\,dx\,dt
  \le C \int_0^T \int_{(0,1]^d} u^{r-1}\,dx\,dt + c_r.
$$

## Why it matters

This is the first *a priori* cross estimate in the Porretta bootstrap of Gomes–Pimentel–Voskanyan: because $C$ is independent of the exponent $r \ge 1$, iterating the estimate controls arbitrarily high moments of $u$ together with weighted integrals of $m F(m)$ and $\lvert Du \rvert^2 (m + m_0)$, preparing higher integrability bounds for viscous mean-field games.

## Proof idea

First apply the periodic parabolic minimum principle to the Hamilton–Jacobi equation using $u_T \ge 1$ and $F(m) \ge 0$ to obtain $u \ge 1$ on $[0, T] \times \mathbb{R}^d$. Take a smooth extension of $\phi(z) = z^r$ on $[1, \infty)$ together with $\psi(z) = z$ in [[Porretta-Reorganized-Cross-Identity]] (where $\psi'' = 0$ and $\psi(m) - \psi'(m)m = 0$). Integrate the $\Delta m_0 \cdot u^r$ term by parts in space and absorb the resulting gradient term into $\frac{r}{4} u^{r-1} \lvert Du \rvert^2 m_0$ using $m_0 \ge \kappa_0$ and $\lvert Dm_0 \rvert \le M_1$. Bound $m_0 F(m)$ by splitting at $m \le 2 M_1$ versus $m > 2 M_1$ (where monotonicity gives $m_0 F(m) \le \frac{1}{2} m F(m)$), and bound $(r - 1) u^{r-2} \lvert Du \rvert^2 m$ by splitting at $u \ge 8(r - 1)$ versus $1 \le u \le 8(r - 1)$. Applying the resulting step first at $r = 1$ bounds $\iint \lvert Du \rvert^2 (m + m_0)$, and substituting that bound into the general $r \ge 1$ step yields a uniform $C$ independent of $r$.

## Fidelity

- **Source:** Gomes–Pimentel–Voskanyan (2016) (`GPV`), Chapter 6, §6.8, Corollary 6.16, printed p. 68 (proof on pp. 68–69).
- **Differences from source:**
  - The torus $\mathbb{T}^d$ is formalized in the hybrid Euclidean-cell model (`IsPeriodic`, `partialDeriv`, `euclideanCell`) with $u, m$ globally $C^\infty$ on $\mathbb{R} \times \mathbb{R}^d$.
  - The *a priori* constant dependence is made explicit by quantifying `∃ C > 0, ∀ r ≥ 1, ∃ c_r > 0` outside `(u, m, m₀, u_T)`, showing that $C$ is independent of $r$ and $(u, m)$ while $c_r$ depends on $r$ and the ambient parameters $(d, T, \kappa_0, M_1, M_2, F)$. The book's prose omits $d, T, \kappa_0$ from the constant-dependence list even though $1/\kappa_0$ and $T$ appear in the proof on p. 69.
  - The $C^1$ bound on $m_0$ and $C^2$ bound on $u_T$ are written as uniform pointwise bounds by $M_1$ and $M_2$ on the function and each coordinate partial derivative up to orders $1$ and $2$, respectively. (The Lean proof actually routes through [[Porretta-Reorganized-Cross-Identity]] and uses only the $C^0$ bound $\lvert u_T \rvert \le M_2$, while the statement preserves the $C^2$ hypothesis from Corollary 6.16.)
  - **Restricted case.** The source takes the coupling $F$ on non-negative densities only, and asks it to be non-decreasing there (Corollary 6.16). Here $F : \mathbb{R} \to \mathbb{R}$ is a totalized function and the hypothesis is `Monotone F`, monotonicity on all of $\mathbb{R}$, while non-negativity is assumed only on $[0, \infty)$ (`∀ z, 0 ≤ z → 0 ≤ F z`). The proof never uses values of $F$ at negative arguments, since $m \ge 0$, but the extra premise rejects source instances such as $F(z) = z^2$ with its values at negative $z$ kept: the restriction to $[0, \infty)$ is smooth, non-negative and non-decreasing, yet $F(-2) = 4 > 1 = F(-1)$. Such an $F$ is covered only after its values on negative arguments are replaced by a monotone extension, which is a different input to the theorem. So this note proves less than the source's corollary and does not count as the source's result. The statement would be that of the source if the hypothesis were `MonotoneOn F (Set.Ici 0)`. Also, $r \ge 1$ is a real number.
- **Vacuity check:**
  - *Satisfiability:* For admissible parameters $0 < \kappa_0 \le 1$, $M_1 \ge 1$, $M_2 \ge 1$, the inner hypotheses are satisfied by the constant-density solution $m(t, x) = 1$, $m_0 \equiv 1$, $u_T \equiv 1$, $u(t, x) = 1 + F(1)(T - t)$. For inadmissible parameter choices ($\kappa_0 > 1$, $M_1 < 1$, or $M_2 < 1$), no data can satisfy $\int_{(0,1]^d} m_0 = 1$, $m_0 \ge \kappa_0$, $\lvert m_0 \rvert \le M_1$, $u_T \ge 1$, and $\lvert u_T \rvert \le M_2$, so the inner universal quantifier holds vacuously for those parameters; this is standard for an *a priori* estimate parameterized by arbitrary bounds $M_1, M_2 \in \mathbb{R}$ and $\kappa_0 > 0$.
  - *Real powers:* Because $u_T \ge 1$, $m \ge 0$, and $F \ge 0$ on $[0, \infty)$, the periodic parabolic minimum principle forces $u(t, x) \ge 1 > 0$ on $[0, T] \times \mathbb{R}^d$, so $(u(t, x))^{r - 1}$ is strictly positive and never hits Mathlib's zero-base or negative-base `Real.rpow` conventions.
  - *Derivatives and integrals:* Smoothness (`ContDiff ℝ ∞`) makes all `deriv` and `partialDeriv` genuine classical derivatives; continuity on $[0, T] \times [0, 1]^d$ together with $u \ge 1$ and $F(m)$ agreeing with the continuous Hamilton–Jacobi left-hand side guarantees genuine Bochner integrability of all three integrals.
  - *Division:* Only division by the constant $2$ appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Weak.CrossEstimates`

**Lean:** `MFG.Weak.porretta_polynomial_cross_estimate`, in `MFG.Weak.CrossEstimates`

```lean
MFG.Weak.porretta_polynomial_cross_estimate {d : ℕ} {T κ₀ M₁ M₂ : ℝ} (hT : 0 < T) (hκ₀ : 0 < κ₀)
  {F : ℝ → ℝ} (hF_mono : Monotone F) (hF_nonneg : ∀ (z : ℝ), 0 ≤ z → 0 ≤ F z) :
  ∃ C > 0,
    ∀ (r : ℝ),
      1 ≤ r →
        ∃ c_r > 0,
          ∀ (u m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (m₀ u_T : EuclideanSpace ℝ (Fin d) → ℝ),
            ContDiff ℝ (↑⊤) (Function.uncurry u) →
              ContDiff ℝ (↑⊤) (Function.uncurry m) →
                (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (u t)) →
                  (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (m t)) →
                    (∀ t ∈ Set.Icc 0 T, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 ≤ m t x) →
                      (∀ (x : EuclideanSpace ℝ (Fin d)), m 0 x = m₀ x) →
                        (∀ (x : EuclideanSpace ℝ (Fin d)), u T x = u_T x) →
                          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
                                m₀ x =
                              1 →
                            (∀ (x : EuclideanSpace ℝ (Fin d)), κ₀ ≤ m₀ x) →
                              ((∀ (x : EuclideanSpace ℝ (Fin d)), ‖m₀ x‖ ≤ M₁) ∧
                                  ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
                                    ‖AnalysisBase.Domains.partialDeriv i m₀ x‖ ≤ M₁) →
                                (∀ (x : EuclideanSpace ℝ (Fin d)), 1 ≤ u_T x) →
                                  ((∀ (x : EuclideanSpace ℝ (Fin d)), ‖u_T x‖ ≤ M₂) ∧
                                      (∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
                                          ‖AnalysisBase.Domains.partialDeriv i u_T x‖ ≤ M₂) ∧
                                        ∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
                                          ‖AnalysisBase.Domains.partialDeriv i
                                                (AnalysisBase.Domains.partialDeriv j u_T) x‖ ≤
                                            M₂) →
                                    (∀ t ∈ Set.Icc 0 T,
                                        ∀ (x : EuclideanSpace ℝ (Fin d)),
                                          -deriv (fun s => u s x) t -
                                                ∑ i,
                                                  AnalysisBase.Domains.partialDeriv i
                                                    (AnalysisBase.Domains.partialDeriv i (u t)) x +
                                              1 / 2 *
                                                ∑ i,
                                                  AnalysisBase.Domains.partialDeriv i (u t) x ^ 2 =
                                            F (m t x)) →
                                      (∀ t ∈ Set.Icc 0 T,
                                          ∀ (x : EuclideanSpace ℝ (Fin d)),
                                            deriv (fun s => m s x) t -
                                                  ∑ i,
                                                    AnalysisBase.Domains.partialDeriv i
                                                      (AnalysisBase.Domains.partialDeriv i (m t))
                                                      x -
                                                ∑ i,
                                                  AnalysisBase.Domains.partialDeriv i
                                                    (fun y =>
                                                      m t y *
                                                        AnalysisBase.Domains.partialDeriv i (u t) y)
                                                    x =
                                              0) →
                                        (∫ (t : ℝ) in Set.Ioc 0 T,
                                              ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                                AnalysisBase.Domains.euclideanCell d,
                                                m t x * F (m t x) * u t x ^ (r - 1)) +
                                            ∫ (t : ℝ) in Set.Ioc 0 T,
                                              ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                                AnalysisBase.Domains.euclideanCell d,
                                                (u t x ^ (r - 1) *
                                                    ∑ i,
                                                      AnalysisBase.Domains.partialDeriv i (u t) x ^
                                                        2) *
                                                  (m t x + m₀ x) ≤
                                          (C *
                                              ∫ (t : ℝ) in Set.Ioc 0 T,
                                                ∫ (x : EuclideanSpace ℝ (Fin d)) in
                                                  AnalysisBase.Domains.euclideanCell d,
                                                  u t x ^ (r - 1)) +
                                            c_r
```

**Proof record:** [[Porretta-Polynomial-Cross-Estimate.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
