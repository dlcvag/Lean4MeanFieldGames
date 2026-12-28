---
type: "theorem"
title: "Lipschitz regularity of the Cauchy value function with zero initial data"
summary: "For a continuous Lagrangian bounded below, and bounded above on the unit ball of velocities, the value function u(x, t) with zero initial data satisfies |u(x, t)| <= K t and is K-Lipschitz in t and in x, so it is continuous and bounded on [0, T] x R^n for every T."
tags: ["pde", "hamilton-jacobi", "optimal-control", "project-lemma"]
aliases: []
lean: ["PDEBase.Control.cauchyValue_zeroData_lipschitz", "PDEBase.Control.cauchyValue_zeroData_continuousOn_isBounded"]
challenge: "Challenges.PDEBase.Control.CauchyValueZeroDataLipschitz"
sources: []
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be continuous, let $c_L \le L(z, v)$ for all $z, v$, and let $L(z, v) \le M$ whenever $\lVert v\rVert \le 1$. Let $u(x, t)$ be the [[Cauchy-Value-Function]] of $L$ with initial datum $u_0 = 0$. Then there is $K \ge 0$ such that

- $\lvert u(x, t)\rvert \le K t$ for all $x$ and all $t \ge 0$;
- $\lvert u(x, t) - u(x, s)\rvert \le K\lvert t - s\rvert$ for all $x$ and all $s, t \ge 0$;
- $\lvert u(x, t) - u(y, t)\rvert \le K\lVert x - y\rVert$ for all $x, y$ and all $t \ge 0$.

Consequently, for every $T \in \mathbb{R}$ the map $(t, x) \mapsto u(x, t)$ is continuous and bounded on $[0, T] \times \mathbb{R}^n$.

## Why it matters

It supplies the continuity and boundedness on every strip that the large-time theorem ([[Effective-Hamiltonian-Large-Time]]) asks of a solution, when that theorem is applied to the value function in the proof of the large-time average formula ([[Effective-Hamiltonian-Lagrangian-Average]]). It assumes no periodicity and no convexity of $L$.

## Proof idea

Put $C = \max(M, -c_L, 0)$. Staying at $x$ with zero velocity costs at most $M$ per unit time, and $L \ge c_L$ bounds every action below by $c_L t$, so $\lvert u(x, t)\rvert \le C t$. Concatenating paths, as in the dynamic programming principle ([[Cauchy-Value-DPP]]), with the zero velocity on one side, gives $\lvert u(x, t) - u(x, s)\rvert \le C\lvert t - s\rvert$. For the bound in $x$, let $\delta = \lVert x - y\rVert$. If $\delta \le t$, prepend to a competitor for $(y, t - \delta)$ the straight segment of unit speed that ends at $x$ at time $t$ and starts at $y$ at time $t - \delta$; it costs at most $M\delta$, so $u(x, t) \le u(y, t - \delta) + M\delta$, and the bound in time finishes. If $\delta > t$ the growth bound gives $u(x, t) - u(y, t) \le 2Ct \le 2C\delta$. So $K = 2C$ works. Continuity on $[0, T] \times \mathbb{R}^n$ follows from the two Lipschitz bounds, and boundedness from $\lvert u\rvert \le K T$.

## Fidelity

1. **Project lemma: no printed source.** Tran (2021) states nothing like it. It is used implicitly in the proof of Theorem 4.16 (`chapter-periodic.tex`, lines 1034–1047), where Theorem 4.12 is applied to the zero-data Cauchy value function, and Theorem 4.12 (lines 804–819) asks the solution to be bounded and continuous on $[0, T] \times \mathbb{R}^n$ for every $T$.
2. The estimates are stated for $t \ge 0$, where the value function is meaningful. The constant $K$ depends on $c_L$ and $M$ only through $\max(M, -c_L, 0)$, which is how the statement avoids a case split on the signs.
3. The upper bound $M$ is asked only on $\lVert v\rVert \le 1$, not on all velocities, so $L$ may be unbounded above for large velocities, as for the Legendre transform of a superlinear Hamiltonian ([[Lagrangian-Of-Hamiltonian]]). The value is an infimum, and a junk value is possible only where the set of actions is empty or unbounded below; for $t \ge 0$ it is nonempty, because the constant velocity $0$ is admissible when $L$ is continuous, and it is bounded below by $c_L t$, so the infimum is the true one. The theorem says nothing about whether it is attained.
4. Vacuity check: satisfiable, for example $L(z, v) = \frac12\lVert v\rVert^2$ with $c_L = 0$, $M = \frac12$, for which $u = 0$ and $K = 0$ works; and for a nonconstant case $L(z, v) = \frac12\lVert v\rVert^2 + \sin z_1$.
5. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.CauchyValueZeroDataLipschitz`

**Lean:** `PDEBase.Control.cauchyValue_zeroData_lipschitz`, in `PDEBase.Control.CauchyValueZeroDataLipschitz`

```lean
PDEBase.Control.cauchyValue_zeroData_lipschitz {n : ℕ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL_cont : Continuous (Function.uncurry L)) {cL M : ℝ}
  (hL_lb : ∀ (z v : EuclideanSpace ℝ (Fin n)), cL ≤ L z v)
  (hL_ub : ∀ (z v : EuclideanSpace ℝ (Fin n)), ‖v‖ ≤ 1 → L z v ≤ M) :
  ∃ K,
    0 ≤ K ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          0 ≤ t → |PDEBase.Control.cauchyValue L (fun x => 0) x t| ≤ K * t) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)) (s t : ℝ),
            0 ≤ s →
              0 ≤ t →
                |PDEBase.Control.cauchyValue L (fun x => 0) x t -
                      PDEBase.Control.cauchyValue L (fun x => 0) x s| ≤
                  K * |t - s|) ∧
          ∀ (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            0 ≤ t →
              |PDEBase.Control.cauchyValue L (fun x => 0) x t -
                    PDEBase.Control.cauchyValue L (fun x => 0) y t| ≤
                K * ‖x - y‖
```

**Proof record:** [[Cauchy-Value-Zero-Data-Lipschitz.proof]]

## Lean dependencies

- [[Cauchy-Value-Function]]
<!-- generated:end -->
