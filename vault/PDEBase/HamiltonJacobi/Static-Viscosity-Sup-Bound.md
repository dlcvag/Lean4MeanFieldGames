---
type: "theorem"
title: "Sup bound for bounded viscosity solutions of a coercive static equation"
summary: "For a coercive static Hamiltonian, every bounded continuous viscosity solution of u + H(x, Du) = 0 on the whole space satisfies |u| at most the supremum of |H(y, 0)|."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.staticViscosity_abs_le_sup_zero"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StaticLipschitz"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$ and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Coercive-Static-Hamiltonian]]. Let $u : \mathbb{R}^n \to \mathbb{R}$ be bounded and continuous, and a [[Static-Viscosity-Solution]] of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. Then for every $x \in \mathbb{R}^n$,
$$
\lvert u(x) \rvert \le \sup_{y \in \mathbb{R}^n} \lvert H(y, 0) \rvert,
$$
and the supremum on the right is a finite number.

## Why it matters

The constant $C_0 = \sup_y |H(y, 0)|$ is the a priori bound on solutions: it makes the sublevel set $\{H \le C_0\}$ the only region of momenta where a supergradient of a solution can lie, which is what bounds the gradient in [[Static-Viscosity-Lipschitz-Coercive]].

## Proof idea

To prove $u \le C_0$, fix $\varepsilon > 0$ and maximize $u(y) - \varepsilon \|y\|^2$, which exists since $u$ is bounded and continuous (the maximum may be sought on a large ball outside of which the function is smaller). At a maximizer $y_\varepsilon$ the vector $2\varepsilon y_\varepsilon$ lies in the Fréchet superdifferential of $u$, and $\|2\varepsilon y_\varepsilon\| \to 0$ as $\varepsilon \to 0$ because $\varepsilon \|y_\varepsilon\|^2$ is bounded. The subsolution inequality gives $u(y_\varepsilon) + H(y_\varepsilon, 2\varepsilon y_\varepsilon) \le 0$, and uniform continuity of $H$ on $\mathbb{R}^n \times B(0, 1)$ replaces $H(y_\varepsilon, 2\varepsilon y_\varepsilon)$ by $H(y_\varepsilon, 0) \ge -C_0$ up to a small error, so $u(x) - \varepsilon\|x\|^2 \le u(y_\varepsilon) - \varepsilon \|y_\varepsilon\|^2 \le C_0 + \eta$; let $\varepsilon, \eta \to 0$. The lower bound is the mirror argument: minimize $u(y) + \varepsilon \|y\|^2$, where $-2\varepsilon y_\varepsilon$ lies in the subdifferential and the supersolution inequality is used.

## Fidelity

1. Tran (2021), Exercise `exe:u-bounded` of Section 1.8 (`chapter1-HJ.tex`, lines 1647–1654), invoked in the proof of Lemma 1.32 at line 1609.
2. Differences from the book:
   - The book asks the exercise for $u \in \mathrm{BUC}(\mathbb{R}^n)$ solving the equation; the Lean assumes $u$ bounded and continuous, which is more general (a uniformly continuous function is continuous) and which is what the proof uses.
   - The book states $-C_0 \le u \le C_0$ with $C_0 = \sup_x |H(x, 0)|$; the Lean states $|u| \le \sup_y |H(y, 0)|$, which is the same inequality.
   - The book's statement is an exercise, so the Lean proof is original and not a transcription of a printed proof.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|^2$ with $u \equiv 0$ (a solution since all differentials are $\{0\}$ and $0 + 0 = 0$), where the bound reads $0 \le 0$. The supremum $\sup_y |H(y, 0)|$ is over a nonempty set of reals that is bounded above because the coercivity assumption includes boundedness on $\mathbb{R}^n \times B(0, 1)$ and $0 \in B(0, 1)$, so it is not Lean's junk value $0$ for an unbounded set. The differentials are sets defined by inequalities, so no derivative takes a junk value. No integral or division appears.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this item.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.staticViscosity_abs_le_sup_zero`, in `PDEBase.HamiltonJacobi.StaticLipschitz`

```lean
PDEBase.HamiltonJacobi.staticViscosity_abs_le_sup_zero {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian H) {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
  (hu_sol : PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
  (x : EuclideanSpace ℝ (Fin n)) : |u x| ≤ ⨆ y, |H y 0|
```

**Proof record:** [[Static-Viscosity-Sup-Bound.proof]]

## Lean dependencies

- [[Coercive-Static-Hamiltonian]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
