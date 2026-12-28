---
type: "theorem"
title: "The minimal time of front propagation as an integral along unit-speed paths"
summary: "Under the hypotheses of Theorem 2.49, the maximal subsolution m_1 of a(x)|p| at level 1 is also the infimum of ∫₀ᵀ 1/a(ξ(s)) ds over T > 0 and absolutely continuous paths ξ from 0 to x with |ξ'| ≤ 1 almost everywhere."
tags: ["pde", "hamilton-jacobi", "front-propagation", "maximal-subsolution"]
aliases: ["Remark 2.50 of Tran"]
lean: ["PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_unitSpeed"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-REM-2-50-UNIT-SPEED"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $a : \mathbb{R}^n \to \mathbb{R}$ be uniformly continuous, with constants $0 < \alpha \le \beta$ such that $\alpha \le a(x) \le \beta$ for every $x$. Let $m_1$ be the [[Maximal-Subsolution-With-Vertex]] of $H(x, p) = a(x)\lvert p\rvert$ at level $1$. Then for every $x \in \mathbb{R}^n$, $m_1(x)$ is the greatest lower bound of the set of numbers
$$
\int_0^T \frac{ds}{a(\xi(s))}
$$
over all $T > 0$ and all paths $\xi : \mathbb{R} \to \mathbb{R}^n$, absolutely continuous on $[0, T]$, with $\xi(0) = 0$, $\xi(T) = x$ and $\lvert\xi'(s)\rvert \le 1$ for almost every $s \in (0, T)$.

## Why it matters

It writes the minimal time of [[Front-Propagation-Minimal-Time]] as the length of the shortest path from $0$ to $x$ in the metric $\lvert dx\rvert / a(x)$, the form that also arises from [[Eikonal-Potential-Maximal-Solution-Formula]] with $V = 1/a$.

## Proof idea

By the book's "simple change of variable": a path $\gamma$ on $[0, t]$ with $\lvert\gamma'\rvert \le a(\gamma)$, reparametrized by arc length, gives a unit-speed path $\xi$ with $\int 1/a(\xi) = \int \lvert\gamma'\rvert / a(\gamma) \le t$; conversely a path $\xi$ with $\lvert\xi'\rvert \le 1$, run at speed $a(\xi)\lvert\xi'\rvert$, reaches $x$ in time $\int \lvert\xi'\rvert/a(\xi) \le \int 1/a(\xi)$. With Theorem 2.49 the two infima are $m_1(x)$.

## Fidelity

1. Tran (2021), Remark 2.50, label `rem: change of variable m-1 front`, `chapter2-HJ.tex`, lines 1900–1907. The remark is a precise claim and is stated as a theorem.
2. Differences from the book:
   - The book writes $\xi \in \mathrm{AC}([0, T], \mathbb{R}^n)$ without saying $T > 0$. The statement takes $T > 0$; for $x = 0$ the infimum over $T > 0$ of the constant paths is $0$, as it would be with $T = 0$ allowed.
   - The equality is stated as a greatest lower bound. The integrand $1/a(\xi(s))$ is continuous and bounded by $1/\alpha$, so every integral is a genuine one.
3. Vacuity check: for $a \equiv 1$ both sides are $\lvert x\rvert$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Remark 2.50.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

**Lean:** `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_unitSpeed`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

```lean
PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_unitSpeed {n : ℕ}
  {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ} (ha_uc : UniformContinuous a) (hα : 0 < α)
  (haα : ∀ (x : EuclideanSpace ℝ (Fin n)), α ≤ a x)
  (haβ : ∀ (x : EuclideanSpace ℝ (Fin n)), a x ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
  IsGLB
    {A |
      ∃ T,
        0 < T ∧
          ∃ ξ,
            AbsolutelyContinuousOnInterval ξ 0 T ∧
              ξ 0 = 0 ∧
                ξ T = x ∧
                  (∀ᵐ (s : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo 0 T), ‖deriv ξ s‖ ≤ 1) ∧
                    A = ∫ (s : ℝ) in 0..T, 1 / a (ξ s)}
    (PDEBase.HamiltonJacobi.maximalSubsolution (fun y p => a y * ‖p‖) 1 x)
```

**Proof record:** [[Front-Propagation-Unit-Speed-Formula.proof]]

## Lean dependencies

- [[Maximal-Subsolution-With-Vertex]]
<!-- generated:end -->
