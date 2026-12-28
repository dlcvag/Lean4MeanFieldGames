---
type: "theorem"
title: "Theorem 4.12 with the solution constructed"
summary: "For a periodic coercive Hamiltonian H and p, the Cauchy problem w_t + H(y, p + Dw) = 0, w(0, .) = 0, has a viscosity solution that is Lipschitz in space and time and unique among such solutions, and w(t, y)/t tends to -Hbar(p) uniformly in y as t tends to infinity."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], $\overline{H}$ its [[Effective-Hamiltonian]], and $p \in \mathbb{R}^n$. Functions are on $\mathbb{R} \times \mathbb{R}^n$, time first, and the spatial gradient of a test function, a linear functional, is turned into a vector by the Riesz isomorphism. Say that $u$ is *Lipschitz in space and time* if there are $L, C \ge 0$ with $\lvert u(t, x) - u(s, y) \rvert \le L \lVert x - y \rVert + C \lvert t - s \rvert$ for all $t, s \ge 0$ and $x, y$.

There is $w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ such that

1. $w(0, y) = 0$ for every $y$;
2. $w$ is a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $w_t + H(y, p + D_y w) = 0$;
3. $w$ is Lipschitz in space and time;
4. every $v$ that is Lipschitz in space and time, a viscosity solution of the same equation on $(0, \infty) \times \mathbb{R}^n$, and satisfies $v(0, \cdot) = 0$, equals $w$ on $[0, \infty) \times \mathbb{R}^n$;
5. $w(t, y)/t \to -\overline{H}(p)$ as $t \to \infty$, uniformly in $y \in \mathbb{R}^n$.

## Why it matters

[[Effective-Hamiltonian-Large-Time]] proves the limit for a solution assumed given. This result constructs that solution and shows it is the only one in the class where the Cauchy problem is well posed, so the large-time average characterizes $\overline{H}(p)$ outright.

## Proof idea

The Hamiltonian $(y, \ell) \mapsto H(y, p + \ell)$ is bounded and uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R$, by periodicity and continuity on a compact cell, and it is coercive. Theorem 1.38 ([[Cauchy-Existence-Uniqueness-No-Structure]]), with the smooth initial datum $0$, then gives a solution on every strip $(0, T) \times \mathbb{R}^n$, Lipschitz in space and time and unique in that class; the strips glue to $(0, \infty)$. A function Lipschitz in space and time with $w(0, \cdot) = 0$ is continuous and bounded on every strip $[0, T] \times \mathbb{R}^n$, so [[Effective-Hamiltonian-Large-Time]] gives the limit.

## Fidelity

1. Tran (2021), Theorem 4.12, label `thm:H bar large time average`, `chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845; the existence and uniqueness of $w$ come from Theorem 1.38, `chapter1-HJ.tex`, lines 1911–1918.
2. Differences from the book:
   - The book poses the Cauchy problem on $\mathbb{T}^n \times (0, \infty)$ and speaks of "the unique viscosity solution". The Lean poses it on $\mathbb{R}^n$, without periodicity, and states uniqueness among solutions Lipschitz in space and time, the class of Theorem 1.38 on $\mathbb{R}^n$. The solution is periodic by [[Effective-Hamiltonian-Large-Time-Periodic]], so it is the book's solution read on $\mathbb{R}^n$.
   - The book's uniform convergence for $y \in \mathbb{T}^n$ is uniform convergence for $y \in \mathbb{R}^n$ of $(t, y) \mapsto w(t, y)/t$ along $t \to \infty$.
3. Vacuity check: the conclusion is an existence statement whose parts are all nontrivial; for $H(y, q) = \lVert q \rVert^2$ and $p = 0$ the solution is $w = 0$ and $\overline{H}(0) = 0$. In $w(t, y)/t$, the value at $t = 0$ is $0/0 = 0$ in Lean, which does not matter along $t \to \infty$. $\overline{H}(p)$ is a genuine cell constant ([[Effective-Hamiltonian]]). No integral, infimum or supremum appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.12.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
  ∃ w,
    (∀ (y : EuclideanSpace ℝ (Fin n)), w (0, y) = 0) ∧
      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
          (fun x y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q))
          w ∧
        (∃ L C,
            0 ≤ L ∧
              0 ≤ C ∧
                ∀ (t : ℝ),
                  0 ≤ t →
                    ∀ (s : ℝ),
                      0 ≤ s →
                        ∀ (x y : EuclideanSpace ℝ (Fin n)),
                          |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
          (∀ (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
              (∃ L C,
                  0 ≤ L ∧
                    0 ≤ C ∧
                      ∀ (t : ℝ),
                        0 ≤ t →
                          ∀ (s : ℝ),
                            0 ≤ s →
                              ∀ (x y : EuclideanSpace ℝ (Fin n)),
                                |v (t, x) - v (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
                PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                    (fun x y q =>
                      H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q))
                    v →
                  (∀ (y : EuclideanSpace ℝ (Fin n)), v (0, y) = 0) →
                    ∀ (t : ℝ), 0 ≤ t → ∀ (y : EuclideanSpace ℝ (Fin n)), v (t, y) = w (t, y)) ∧
            TendstoUniformly (fun t y => w (t, y) / t)
              (fun x => -PDEBase.HamiltonJacobi.effectiveHamiltonian hH p) Filter.atTop
```

**Proof record:** [[Effective-Hamiltonian-Large-Time-Existence.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
