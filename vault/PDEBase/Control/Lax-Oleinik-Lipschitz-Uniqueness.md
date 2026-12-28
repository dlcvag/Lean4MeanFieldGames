---
type: "theorem"
title: "Lipschitz regularity and uniqueness for the Lax–Oleinik semigroup"
summary: "For a periodic Tonelli Lagrangian and Lipschitz periodic u0, (t, x) -> T_t u0(x) is Lipschitz in space and time on [0, infinity) x R^n, and it is the only space-time Lipschitz viscosity solution of u_t + H(x, Du) = 0 with initial value u0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "optimal-control"]
aliases: ["Lipschitz Lax–Oleinik semigroup"]
lean: ["PDEBase.Control.laxOleinikSemigroup_lipschitz", "PDEBase.Control.laxOleinikSemigroup_unique_of_lipschitz"]
challenge: "Challenges.PDEBase.Control.LaxOleinikLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, with Hamiltonian $H$ ([[Tonelli-Legendre-Hamiltonian]]), and let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]]. Write $u(x, t) = T_t^- u_0(x)$ for the [[Lax-Oleinik-Semigroup]].

1. (Lipschitz bound.) There are constants $\Lambda, K \ge 0$ such that
$$
\lvert u(x, t) - u(y, s) \rvert \le \Lambda \lvert x - y \rvert + K \lvert t - s \rvert \qquad \text{for all } t, s \ge 0 \text{ and } x, y \in \mathbb{R}^n .
$$
2. (Uniqueness.) Let $w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ satisfy the same kind of bound on $[0, \infty) \times \mathbb{R}^n$ for some constants $\Lambda, K \ge 0$, be a [[Viscosity-Solution]] of $w_t + H(x, Dw) = 0$ on $(0, T) \times \mathbb{R}^n$ for every $T > 0$, and satisfy $w(0, x) = u_0(x)$ for all $x$. Then $w(t, x) = T_t^- u_0(x)$ for all $t \ge 0$ and $x \in \mathbb{R}^n$.

## Why it matters

The proof of backward characteristics (Theorem 6.11, [[Backward-Characteristics]]) and of the weak KAM theorem ([[Lax-Oleinik-Cell-Solution]]) identifies $T_t^- v$ with the known solution $v - ct$ of the Cauchy problem by uniqueness. For a Tonelli Hamiltonian, which grows quadratically in $p$, the global Lipschitz structure condition of the book's uniqueness theorem fails, so uniqueness is available only inside a Lipschitz class: this note is that statement, and its Lipschitz half shows that the semigroup itself lies in the class.

## Proof idea

The Lipschitz bound in space and time follows from the speed bound for action minimizers and the Lipschitz continuity of the initial datum. Uniqueness is the library's uniqueness theorem for viscosity solutions of the Cauchy problem that are Lipschitz in space and time, which needs no structure condition on $H$, applied to $w$ and to $u$, which is a solution by [[Lax-Oleinik-Viscosity-Solution]] and Lipschitz by the first part.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, line 176 ("various properties of the Lax–Oleinik semigroup hold accordingly"), and the proof of Theorem 6.11, `chapter-convextorus.tex`, line 670 ("The unique solution to the above is $u(y,t) = v(y) - \overline H(0)t$"). The book does not state these as results: it uses the uniqueness of the Cauchy problem for a Hamiltonian satisfying its structure condition, and the Lipschitz regularity of solutions.
2. Differences from the book:
   - The book's uniqueness theorem for the Cauchy problem assumes a global Lipschitz condition on $H$ in the gradient variable (`con:H-Lip`), which a Tonelli Hamiltonian does not satisfy. The library's uniqueness theorem without that condition holds among solutions Lipschitz in space and time, so the statement assumes Lipschitz $u_0$ and compares only with solutions in that class. This is weaker than the book's claim for continuous $u_0$ and bounded uniformly continuous solutions; for the use in the book (a Lipschitz cell solution $v$) it suffices.
   - The hypothesis on $w$ is the viscosity solution property on $(0, T) \times \mathbb{R}^n$ for each $T > 0$, which is equivalent to the property on $(0, \infty) \times \mathbb{R}^n$ because the test is local; the values of $w$ at negative times are not used, since the bound and the initial condition concern times $t \ge 0$.
   - The Lipschitz constants are existential: the statement does not give them in terms of $\theta$ and the Lipschitz constant of $u_0$.
   - The Tonelli and periodic hypotheses, the torus reading and the admissible class are as in [[Lax-Oleinik-Viscosity-Solution]].
3. Vacuity check: for $L(x, v) = \frac12 \lvert v \rvert^2$ and $u_0 = 0$ both $u$ and $w$ are $0$. The hypotheses on $w$ are satisfied by $w = u$, so the uniqueness part is not empty, and the Lipschitz condition is a genuine restriction (the hypotheses do not force $w$ to be Lipschitz in time).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concerns these statements.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.LaxOleinikLipschitz`

**Lean:** `PDEBase.Control.laxOleinikSemigroup_lipschitz`, in `PDEBase.Control.LaxOleinikLipschitz`

```lean
PDEBase.Control.laxOleinikSemigroup_lipschitz {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) {K₀ : NNReal} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) :
  ∃ Λ K,
    0 ≤ Λ ∧
      0 ≤ K ∧
        ∀ (t : ℝ),
          0 ≤ t →
            ∀ (s : ℝ),
              0 ≤ s →
                ∀ (x y : EuclideanSpace ℝ (Fin n)),
                  |PDEBase.Control.laxOleinikSemigroup L t u₀ x -
                        PDEBase.Control.laxOleinikSemigroup L s u₀ y| ≤
                    Λ * ‖x - y‖ + K * |t - s|
```

**Proof record:** [[Lax-Oleinik-Lipschitz-Uniqueness.proof]]

## Lean dependencies

- [[Lax-Oleinik-Semigroup]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
