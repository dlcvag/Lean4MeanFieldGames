---
type: "theorem"
title: "Continuity, convexity and Lipschitz bounds for the control Hamiltonian"
summary: "For bounded dynamics b and running cost f that are Lipschitz in space, the control Hamiltonian is continuous, convex in p, Lipschitz in p with constant sup|b|, and Lipschitz in x with constant growing linearly in |p|."
tags: ["pde", "control", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Control.convexOn_controlHamiltonian", "PDEBase.Control.continuous_controlHamiltonian", "PDEBase.Control.abs_controlHamiltonian_sub_momentum_le", "PDEBase.Control.abs_controlHamiltonian_sub_space_le", "PDEBase.Control.abs_controlHamiltonian_sub_le"]
challenge: "Challenges.PDEBase.Control.ControlHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V$ be a nonempty set, and let $b : \mathbb{R}^n \times V \to \mathbb{R}^n$ and $f : \mathbb{R}^n \times V \to \mathbb{R}$. Let $H$ be the [[Control-Hamiltonian]], $H(x, p) = \sup_{v \in V} ( -b(x, v) \cdot p - f(x, v) )$. Let $C_b, C_f, L_b, L_f \in \mathbb{R}$.

1. (Convexity.) If $\Vert b(x, v) \Vert \le C_b$ and $|f(x, v)| \le C_f$ for all $x, v$, then $p \mapsto H(x, p)$ is convex on $\mathbb{R}^n$ for every $x$, and $|H(x, p) - H(x, q)| \le C_b \Vert p - q \Vert$ for all $x, p, q$.
2. (Lipschitz in $x$.) If moreover $\Vert b(x, v) - b(z, v) \Vert \le L_b \Vert x - z \Vert$ and $|f(x, v) - f(z, v)| \le L_f \Vert x - z \Vert$ for all $x, z, v$, then for all $x, z, p, q \in \mathbb{R}^n$
$$
\lvert H(x, p) - H(z, p) \rvert \le (L_b \Vert p \Vert + L_f)\, \Vert x - z \Vert, \qquad \lvert H(x, p) - H(z, q) \rvert \le (L_b \Vert p \Vert + L_f)\, \Vert x - z \Vert + C_b \Vert p - q \Vert,
$$
and $H$ is continuous on $\mathbb{R}^n \times \mathbb{R}^n$.

In particular, with $C = \max(C_b, L_b, L_f)$ one has $|H(x, p) - H(x, q)| \le C \Vert p - q \Vert$ and $|H(x, p) - H(z, p)| \le C (1 + \Vert p \Vert) \Vert x - z \Vert$.

## Why it matters

These are the conditions under which the comparison principle for the static equation applies ([[Static-Viscosity-Comparison]]), so that the discounted value function, a viscosity solution of $\lambda u + H(x, Du) = 0$ ([[Discounted-Value-Viscosity-Solution]]), is the unique bounded uniformly continuous one.

## Proof idea

For each $v$, the function $(x, p) \mapsto -b(x, v) \cdot p - f(x, v)$ is affine in $p$, $C_b$-Lipschitz in $p$, and $(L_b \Vert p \Vert + L_f)$-Lipschitz in $x$. A supremum of affine functions is convex, and the supremum of a bounded-above family of functions that differ pointwise by at most $D$ differs by at most $D$. Continuity follows from the joint estimate.

## Fidelity

1. Tran (2021), Theorem 2.4, label `Continuity of the Hamiltonian-Optimal control`, `chapter2-HJ.tex`, lines 165–177; proof lines 179–195. Standing assumptions of Section 2.1 at lines 51–64 and 115–123.
2. Differences from the book:
   - The book assumes $V$ a compact metric space, $b$ and $f$ continuous, bounded by $C$ and $C$-Lipschitz in $x$. The Lean assumes neither compactness nor continuity, keeps separate constants, and asks only that $V$ be nonempty. Under the book's assumptions $C_b = L_b = L_f = C$, and part 2 gives the book's (b) with constant $C$.
   - The book's (a) states continuity of $H$ and convexity in $p$; (b) states the two Lipschitz conditions with one constant. Both are given, with explicit constants, so this is the full statement, under weaker hypotheses.
   - $V$ nonempty is needed: for $V$ empty, $H$ would be Lean's supremum of the empty family of reals, $0$, and the book's $H$ is not defined. The book's compact $V$ is implicitly nonempty.
3. Vacuity check: the hypotheses are satisfiable, for example $V$ a single point, $b = 0$, $f = 0$ and all constants $0$, where $H = 0$. Boundedness of $b$ and $f$ makes each supremum that defines $H$ genuine (`PDEBase.Control.bddAbove_controlHamiltonian_family`).
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.4.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.ControlHamiltonian`

**Lean:** `PDEBase.Control.convexOn_controlHamiltonian`, in `PDEBase.Control.ControlHamiltonian`

```lean
PDEBase.Control.convexOn_controlHamiltonian.{u_1} {n : ℕ} {V : Type u_1} [Nonempty V]
  {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b C_f : ℝ}
  (hb_bound : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : V), ‖b x v‖ ≤ C_b)
  (hf_bound : ∀ (x : EuclideanSpace ℝ (Fin n)) (v : V), |f x v| ≤ C_f)
  (x : EuclideanSpace ℝ (Fin n)) :
  ConvexOn ℝ Set.univ fun p => PDEBase.Control.controlHamiltonian b f x p
```

**Proof record:** [[Control-Hamiltonian-Properties.proof]]

## Lean dependencies

- [[Control-Hamiltonian]]
<!-- generated:end -->
