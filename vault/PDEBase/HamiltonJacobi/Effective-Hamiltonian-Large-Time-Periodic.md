---
type: "theorem"
title: "Periodicity of the large-time cell evolution"
summary: "For a periodic coercive Hamiltonian H, every viscosity solution of w_t + H(y, p + Dw) = 0 with w(0, .) = 0 that is Lipschitz in space and time is Z^n-periodic in y at every time t >= 0."
tags: ["pde", "hamilton-jacobi", "homogenization", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence"
sources: []
task: ""
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $p \in \mathbb{R}^n$. Let $w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ be such that

- there are $L, C \ge 0$ with $\lvert w(t, x) - w(s, y) \rvert \le L \lVert x - y \rVert + C \lvert t - s \rvert$ for all $t, s \ge 0$ and $x, y$;
- $w$ is a [[Viscosity-Solution]] on $(0, \infty) \times \mathbb{R}^n$ of $w_t + H(y, p + D_y w) = 0$, the spatial gradient of a test function being turned into a vector by the Riesz isomorphism;
- $w(0, y) = 0$ for every $y$.

Then $w(t, y + k) = w(t, y)$ for every $k \in \mathbb{Z}^n$, every $t \ge 0$ and every $y \in \mathbb{R}^n$.

## Why it matters

The book poses the large-time problem of Theorem 4.12 on the torus. The library poses it on $\mathbb{R}^n$; this result shows that its solution ([[Effective-Hamiltonian-Large-Time-Existence]]) is periodic, so the two formulations agree.

## Proof idea

The translate $(t, y) \mapsto w(t, y + k)$ is again a viscosity solution, because $H$ is periodic in $y$ and test functions translate, and it is Lipschitz in space and time with the same constants and vanishes at $t = 0$. By uniqueness in that class (Theorem 1.38, [[Cauchy-Existence-Uniqueness-No-Structure]]) it equals $w$.

## Fidelity

1. **Project lemma: no printed source.** Tran (2021) states nothing like it. Its Theorem 4.12 (label `thm:H bar large time average`, `chapter-periodic.tex`, lines 804–819) poses the cell problem $w_t + H(y, p + Dw) = 0$, $w(y, 0) = 0$ directly on $\mathbb{T}^n$, so periodicity of $w$ is built into the setting and never proved. This lemma is the project's bridge between that torus formulation and the library's formulation on $\mathbb{R}^n$: it proves the periodicity for every solution on $\mathbb{R}^n$ that is Lipschitz in space and time with zero initial datum.
2. **Hypotheses kept for the use, not because the proof needs them.** The proof uses only that $H$ is continuous and $\mathbb{Z}^n$-periodic in $y$, which give the boundedness and uniform continuity on $\mathbb{R}^n \times \{\lVert q\rVert \le R\}$ that uniqueness among Lipschitz solutions needs; coercivity is not used once $w$ is assumed Lipschitz. For example, $n = 1$, $p = 0$, $H(y, q) = \sin(2\pi y_1)$ is not coercive, yet its solution $w(t, y) = -t\sin(2\pi y_1)$ is periodic by the same argument. The lemma nevertheless takes $H$ to be a [[Periodic-Coercive-Hamiltonian]], which is the standing assumption of Tran's Chapter 4 (`H periodic` and `H coercive`, `chapter-periodic.tex`, lines 71–78) and the setting of Theorem 4.12 and of [[Effective-Hamiltonian-Large-Time-Existence]], where it is applied; likewise it takes the zero datum of Theorem 4.12, although any bounded, Lipschitz, $\mathbb{Z}^n$-periodic datum would do. It is therefore a restricted case of a more general fact, stated in the generality its one use requires.
3. Vacuity check: satisfiable ($H(y, q) = \lVert q \rVert^2$, $p = 0$, $w = 0$), and by [[Effective-Hamiltonian-Large-Time-Existence]] such a $w$ exists for every periodic coercive $H$ and $p$. The conclusion is stated only for $t \ge 0$, where the hypotheses say something. No integral, infimum, supremum or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.12.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
  {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hw_lip :
    ∃ L C,
      0 ≤ L ∧
        0 ≤ C ∧
          ∀ (t : ℝ),
            0 ≤ t →
              ∀ (s : ℝ),
                0 ≤ s →
                  ∀ (x y : EuclideanSpace ℝ (Fin n)),
                    |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
  (hw_sol :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
  (hw0 : ∀ (y : EuclideanSpace ℝ (Fin n)), w (0, y) = 0) (k : Fin n → ℤ) (t : ℝ) :
  0 ≤ t → ∀ (y : EuclideanSpace ℝ (Fin n)), w (t, y + WithLp.toLp 2 fun i => ↑(k i)) = w (t, y)
```

**Proof record:** [[Effective-Hamiltonian-Large-Time-Periodic.proof]]

## Lean dependencies

- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
