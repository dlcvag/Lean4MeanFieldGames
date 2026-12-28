---
type: "theorem"
title: "Semiconcavity of the Hopf–Lax formula from semiconcave initial data"
summary: "If the Lipschitz initial datum is semiconcave with constant C, then the Hopf–Lax function preserves the same semiconcavity bound for all positive times."
tags: ["pde", "hamilton-jacobi", "hopf-lax", "semiconcavity"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxSemiconcavity"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$, let $L : \mathbb{R}^n \to \mathbb{R}$ be convex on $\mathbb{R}^n$ and [[Superlinear-Growth|superlinear]] in the sense that $L(q) / \lvert q \rvert \to +\infty$ as $\lvert q \rvert \to \infty$, and let $g : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz continuous with some constant $K \ge 0$. For $t > 0$, let $u(\cdot, t)$ denote the [[Hopf-Lax-Function|Hopf–Lax function]]
$$
u(x, t) = \inf_{y \in \mathbb{R}^n} \left\{ t\, L\!\left(\frac{x - y}{t}\right) + g(y) \right\}.
$$
Suppose there exists $C \in \mathbb{R}$ such that
$$
g(x + z) - 2g(x) + g(x - z) \le C \lvert z \rvert^2 \qquad \text{for all } x, z \in \mathbb{R}^n.
$$
Then for every $t > 0$ and all $x, z \in \mathbb{R}^n$,
$$
u(x + z, t) - 2u(x, t) + u(x - z, t) \le C \lvert z \rvert^2.
$$

## Why it matters

Semiconcavity is the one-sided second-order regularity estimate used to prove uniqueness of weak solutions to Hamilton–Jacobi equations with convex Hamiltonians. When the initial datum is already semiconcave, this lemma propagates that bound forward in time without requiring uniform convexity of the Hamiltonian.

## Proof idea

Convexity and superlinearity of $L$ yield a linear lower bound $L(q) \ge K \lvert q \rvert - M$, which together with the Lipschitz bound on $g$ ensures that the Hopf–Lax infimum at $(x, t)$ is finite. For any $\varepsilon > 0$, pick $y \in \mathbb{R}^n$ such that $t L((x - y)/t) + g(y) < u(x, t) + \varepsilon / 2$. Estimating $u(x + z, t)$ with the shifted point $y + z$ and $u(x - z, t)$ with $y - z$ cancels the Lagrangian terms identically, leaving
$$
u(x + z, t) - 2u(x, t) + u(x - z, t) \le g(y + z) - 2g(y) + g(y - z) + \varepsilon \le C \lvert z \rvert^2 + \varepsilon.
$$
Letting $\varepsilon \to 0^+$ gives the inequality.

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd ed., §3.3.3, Lemma 3 (Semiconcavity), printed p. 129, under the standing §3.3.2 hypotheses (pp. 123–127, equations (19)–(21)).

Differences between the book and the Lean formalization:

- **Explicit standing hypotheses:** Evans leaves the standing §3.3.2 assumptions ($L$ convex and superlinear, $g$ Lipschitz) implicit in the wording of Lemma 3; Lean states them explicitly as `ConvexOn ℝ Set.univ L`, `Superlinear L`, and `LipschitzWith K g`. Without them the real-valued `iInf` in `hopfLax` need not be bounded below, and the Lean statement would actually fail (e.g., for $n = 1$, $L(q) = \frac{1}{2}|q|^2$, $g(x) = -|x|^2$, $C = -2$, $t = 1$, `hopfLax` evaluates to Mathlib's junk `sInf` value `0`, violating $0 \le -2$).
- **Infimum versus minimum:** Evans writes $\min_y$ in (21) and evaluates at a minimizer $y$ in the proof; `hopfLax` uses `⨅ y` (`iInf`) and the proof uses $\varepsilon$-approximate minimizers, avoiding a separate attainment hypothesis.
- **Dimension and constant:** Lean quantifies over `n : ℕ` (including $n = 0$, where `EuclideanSpace ℝ (Fin 0)` is a singleton and the statement holds trivially) and any `C : ℝ` (for $n \ge 1$, the Lipschitz bound on $g$ forces $C \ge 0$ whenever the hypotheses hold).
- **Definition links:** The signature uses the project definitions `PDEBase.HamiltonJacobi.hopfLax` and `PDEBase.HamiltonJacobi.Superlinear` from `lean/PDEBase/HamiltonJacobi/HopfLax.lean`, neither of which has a vault note yet, so no definition-note wikilinks are present in the Statement.

**Vacuity check:** The hypotheses are satisfiable for every $n \in \mathbb{N}$ (for example $L(q) = |q|^2$, $g \equiv 0$, $K = 0$, $C = 0$, $t = 1$). Since `ht : 0 < t`, `t⁻¹` never divides by zero. In `Superlinear L`, division by `‖q‖` only divides by zero at `q = 0`, which is eventually avoided by `comap norm atTop`. Because `EuclideanSpace ℝ (Fin n)` is nonempty and `bddBelow_hopfLax_term` bounds the family below uniformly using `hL`, `hLs`, and `hg`, `hopfLax` is a genuine real infimum and never returns Mathlib's junk `sInf` value `0`. No `fderiv` or integral appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxSemiconcavity`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial`, in `PDEBase.HamiltonJacobi.HopfLaxSemiconcavity`

```lean
PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial {n : ℕ} {L g : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : NNReal} {C : ℝ} (hL : ConvexOn ℝ Set.univ L) (hLs : PDEBase.HamiltonJacobi.Superlinear L)
  (hg : LipschitzWith K g)
  (hg_sc : ∀ (x z : EuclideanSpace ℝ (Fin n)), g (x + z) - 2 * g x + g (x - z) ≤ C * ‖z‖ ^ 2)
  {t : ℝ} (ht : 0 < t) (x z : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.hopfLax L g (x + z) t - 2 * PDEBase.HamiltonJacobi.hopfLax L g x t +
      PDEBase.HamiltonJacobi.hopfLax L g (x - z) t ≤
    C * ‖z‖ ^ 2
```

**Proof record:** [[Hopf-Lax-Semiconcavity-Initial-Data.proof]]

## Lean dependencies

- [[Hopf-Lax-Function]]
- [[Superlinear-Growth]]
<!-- generated:end -->
