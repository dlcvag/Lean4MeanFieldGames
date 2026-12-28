---
type: "theorem"
title: "Backward characteristics of a solution of the cell problem"
summary: "For a periodic Tonelli Lagrangian, a continuous periodic solution v of the cell problem H(x, p + Dv) = c and any point x there is a C^1 curve xi on (-infinity, 0] with xi(0) = x along which v is calibrated: p . xi + v(xi) changes by the integral of L + c (Tran, Theorem 6.11)."
tags: ["pde", "hamilton-jacobi", "weak-kam", "homogenization", "calculus-of-variations"]
aliases: ["Theorem 6.11 of Tran", "backward characteristics exist"]
lean: ["PDEBase.Control.exists_backward_characteristic"]
challenge: "Challenges.PDEBase.Control.BackwardCharacteristics"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]). Let $p \in \mathbb{R}^n$, $c \in \mathbb{R}$, and let $v : \mathbb{R}^n \to \mathbb{R}$ be continuous, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] and a [[Cell-Solution]] of $H(y, p + Dv) = c$ (so $c = \overline{H}(p)$, [[Effective-Hamiltonian]]). Then for every $x \in \mathbb{R}^n$ there is a curve $\xi : \mathbb{R} \to \mathbb{R}^n$, $C^1$ on $(-\infty, 0]$, with $\xi(0) = x$ and
$$
p \cdot \xi(t_1) + v(\xi(t_1)) - p \cdot \xi(t_2) - v(\xi(t_2)) = \int_{t_2}^{t_1} \bigl( L(\xi(t), \xi'(t)) + c \bigr)\, dt \qquad \text{for all } t_2 < t_1 \le 0 ,
$$
where $\xi'$ is the derivative of $\xi$ within $(-\infty, 0]$.

## Why it matters

Such a curve is a backward characteristic of $v$ ([[Backward-Characteristic]]). Along it $v$ is differentiable with gradient given by the Legendre transform of the velocity ([[Backward-Characteristic-Differentiability]]), and its average velocity controls the rate of homogenization ([[Backward-Characteristic-Rate]]).

## Proof idea

For $p = 0$, the function $v - ct$ solves the Cauchy problem with initial value $v$, so $T_1^- v + c = v$ ([[Lax-Oleinik-Cell-Solution]]). Choose a $C^1$ minimizer $\eta$ of $T_1^- v$ at $\xi(0) = x$ ([[Lax-Oleinik-Minimizer]]) and put $\xi(-1 + s) = \eta(s)$ on $[-1, 0]$, then repeat from $\xi(-1)$ on $[-2, -1]$, and so on. The dynamic programming identity on each unit interval adds up to the calibration identity. The general $p$ reduces to $p = 0$ by replacing $L$ with $L(y, w) - p \cdot w$, which is again a periodic Tonelli Lagrangian and whose Hamiltonian at $q$ is that of $L$ at $p + q$; the term $p \cdot \xi$ in the formula comes from integrating $p \cdot \xi'$. The junctions are $C^1$ because two consecutive minimizers concatenate to a minimizer on $[0, 2]$, which is $C^2$ by [[Periodic-Action-Minimizer-Regularity]].

## Fidelity

1. Tran (2021), Theorem 6.11, label `thm: backward characteristics E-p`, `chapter-convextorus.tex`, lines 645–697.
2. Differences from the book:
   - The book assumes `eq: H Tonelli` of $H$; the library assumes the corresponding conditions of $L$ ([[Periodic-Tonelli-Lagrangian]]) and takes the Hamiltonian of [[Tonelli-Legendre-Hamiltonian]]. The converse direction is not proved.
   - The book's $v \in \mathrm{Lip}(\mathbb{T}^n)$ solves the cell problem at level $\overline{H}(p)$; here $v$ is continuous and periodic, with a level $c$ at which it solves the problem, which forces $c = \overline{H}(p)$ ([[Cell-Constant]]). A continuous periodic solution is Lipschitz because $H$ is coercive.
   - The book's $x \in \mathbb{T}^n$ and curve $\xi : (-\infty, 0] \to \mathbb{R}^n$ become $x \in \mathbb{R}^n$ and a curve on $\mathbb{R}$ of which only $(-\infty, 0]$ matters. $C^1$ is $C^1$ on $(-\infty, 0]$, one-sided at $0$, and $\xi'$ in the integral is the derivative within $(-\infty, 0]$; it differs from the ordinary derivative at most at $t = 0$, which does not change the integral. The integrand is continuous on $[t_2, t_1]$, so the integral is not a junk value.
   - The proof in the book also records the bound $\lVert \xi' \rVert_{L^\infty} \le C$; the statement does not include it, and neither does the book's.
   - The book's argument for $C^1$ at the junctions $t = -k$ says only "It is clear that $\xi$ is $C^1$"; the Lean proves it by the concatenation argument in the proof idea. The book's proof also reduces to $p = 0$ "for simplicity", which the Lean carries out.
3. Vacuity check: the hypotheses are satisfiable for every $p$ ([[Cell-Problem-Existence]]). For $L = \frac12 \lvert v \rvert^2$, $v = 0$ and $p \ne 0$ the level is $c = \frac12 \lvert p \rvert^2$ and the line $\xi(t) = x + tp$ satisfies the identity, so the conclusion is not trivial; for $p = 0$ it is a constant curve.
4. Misprints: row 90 of `paper_registry/misprints/Tran2021.md` (line 690 of the source, in the proof) prints $\xi(r)$ for the shifted curve $\xi(-k+r)$ on the $k$th unit arc; the formal statement is the global identity, which does not use that display. Otherwise none concerns this statement. The book writes $x \in \mathbb{T}^n$ with $\xi$ valued in $\mathbb{R}^n$; this is read as a lift to $\mathbb{R}^n$, which is the formal reading.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.BackwardCharacteristics`

**Lean:** `PDEBase.Control.exists_backward_characteristic`, in `PDEBase.Control.BackwardCharacteristics`

```lean
PDEBase.Control.exists_backward_characteristic {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) (p : EuclideanSpace ℝ (Fin n))
  {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hv_cont : Continuous v)
  (hv_per : AnalysisBase.Domains.IsPeriodic v)
  (hv : PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) p c v)
  (x : EuclideanSpace ℝ (Fin n)) :
  ∃ ξ,
    ξ 0 = x ∧
      ContDiffOn ℝ 1 ξ (Set.Iic 0) ∧
        ∀ (t₂ t₁ : ℝ),
          t₂ < t₁ →
            t₁ ≤ 0 →
              inner ℝ p (ξ t₁) + v (ξ t₁) - inner ℝ p (ξ t₂) - v (ξ t₂) =
                ∫ (t : ℝ) in t₂..t₁, L (ξ t) (derivWithin ξ (Set.Iic 0) t) + c
```

**Proof record:** [[Backward-Characteristics.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
<!-- generated:end -->
