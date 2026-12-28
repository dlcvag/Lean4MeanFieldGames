---
type: "theorem"
title: "Semiconcavity of the Hopf–Lax formula for uniformly convex Hamiltonians"
summary: "For a C^2 uniformly convex Hamiltonian with constant theta > 0 and Lipschitz initial data, the Hopf–Lax function satisfies a 1/(theta t) semiconcavity bound for all t > 0."
tags: ["pde", "hamilton-jacobi", "hopf-lax", "semiconcavity"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxSemiconcavity"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$, let $H : \mathbb{R}^n \to \mathbb{R}$ be twice continuously differentiable, and let $\theta > 0$ be such that the second Fréchet derivative of $H$ satisfies
$$
D^2 H(p)(\xi, \xi) \ge \theta \lvert \xi \rvert^2 \qquad \text{for all } p, \xi \in \mathbb{R}^n.
$$
Let $L : \mathbb{R}^n \to \mathbb{R}$ be the Legendre transform of $H$,
$$
L(q) = \sup_{p \in \mathbb{R}^n} \left( \langle p, q \rangle - H(p) \right) \qquad \text{for all } q \in \mathbb{R}^n,
$$
and let $g : \mathbb{R}^n \to \mathbb{R}$ be Lipschitz continuous with some constant $K \ge 0$. For $t > 0$, let $u(\cdot, t)$ denote the [[Hopf-Lax-Function|Hopf–Lax function]]
$$
u(x, t) = \inf_{y \in \mathbb{R}^n} \left\{ t\, L\!\left(\frac{x - y}{t}\right) + g(y) \right\}.
$$
Then for every $t > 0$ and all $x, z \in \mathbb{R}^n$,
$$
u(x + z, t) - 2u(x, t) + u(x - z, t) \le \frac{1}{\theta t} \lvert z \rvert^2.
$$

## Why it matters

This is the regularizing effect of uniform convexity: even when the Lipschitz initial datum $g$ is not semiconcave, the Hopf–Lax solution becomes instantaneously semiconcave for every $t > 0$, with constant $1 / (\theta t)$ decaying like $1 / t$. Combined with semiconcavity-based uniqueness theory, this yields uniqueness for general Lipschitz initial data.

## Proof idea

Integrating the uniform Hessian lower bound along lines gives both a global quadratic lower bound on $H$ (ensuring that the Legendre supremum defining $L$ is finite and that $L$ grows superlinearly) and the midpoint strong convexity inequality
$$
H\!\left(\frac{p_1 + p_2}{2}\right) \le \frac{1}{2} H(p_1) + \frac{1}{2} H(p_2) - \frac{\theta}{8} \lvert p_1 - p_2 \rvert^2.
$$
Dualizing via the Legendre transform $L = H^*$ and completing the square yields the dual midpoint smoothness bound
$$
\frac{1}{2} L(v_1) + \frac{1}{2} L(v_2) \le L\!\left(\frac{v_1 + v_2}{2}\right) + \frac{1}{8\theta} \lvert v_1 - v_2 \rvert^2.
$$
For any $\varepsilon > 0$, choose an $\varepsilon / 2$-approximate minimizer $y$ for $u(x, t)$ and use the same point $y$ to bound both $u(x + z, t)$ and $u(x - z, t)$ from above. The $g(y)$ terms cancel, and applying the dual midpoint bound to $v_1 = (x + z - y)/t$ and $v_2 = (x - z - y)/t$ gives $u(x + z, t) - 2u(x, t) + u(x - z, t) \le \frac{1}{\theta t} \lvert z \rvert^2 + \varepsilon$. Letting $\varepsilon \to 0^+$ completes the proof.

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd ed., §3.3.3, Lemma 4 (Semiconcavity again), printed p. 130, with uniform convexity defined in equation (35) on p. 130 and the Legendre transform $L = H^*$ in §3.3.2, equations (15) and (19), printed pp. 121 and 123.

Differences between the book and the Lean formalization:

- **Coordinate-free Hessian:** Evans writes uniform convexity in coordinates as $\sum_{i,j=1}^n H_{p_i p_j}(p)\,\xi_i\xi_j \ge \theta |\xi|^2$ (equation (35)). Lean states this coordinate-freely as `θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ` on `EuclideanSpace ℝ (Fin n)`, which equals the coordinate quadratic form by bilinearity when $\xi = \sum_{i=1}^n \xi_i e_i$.
- **Convexity and superlinearity deduced:** Evans states convexity and superlinearity of $H$ and $L$ as standing assumptions from §3.3.2. In Lean, neither is assumed separately because `ContDiff ℝ 2 H`, `0 < θ`, and the uniform Hessian lower bound imply both strong convexity and quadratic growth of $H$, hence linear lower bounds of all slopes for $L = H^*$.
- **Explicit standing Lipschitz hypothesis and infimum:** As in [[Hopf-Lax-Semiconcavity-Initial-Data]], the standing Lipschitz assumption on $g$ is stated explicitly (`LipschitzWith K g`), and `hopfLax` uses `⨅ y` (`iInf`) rather than $\min_y$.
- **Explicit constant and dimension:** Lean states the explicit constant $1 / (\theta t)$ (matching the constant obtained in Evans's proof) and allows any `n : ℕ`, including $n = 0$ (where the inequality reduces to $0 \le 0$).
- **Definition links:** The signature uses the project definition `PDEBase.HamiltonJacobi.hopfLax` from `lean/PDEBase/HamiltonJacobi/HopfLax.lean`, which has no vault note yet, so no definition-note wikilink is present in the Statement.

**Vacuity check:** The hypotheses are satisfiable for every $n \in \mathbb{N}$ (for example $H(p) = \frac{1}{2}|p|^2$, $\theta = 1$, $L(q) = \frac{1}{2}|q|^2$, $g \equiv 0$, $K = 0$, $t = 1$). Because `hH_smooth : ContDiff ℝ 2 H`, both `fderiv ℝ H` and `fderiv ℝ (fderiv ℝ H) p` are genuine Fréchet derivatives everywhere, never Mathlib's junk `0`. From `hH_smooth`, `hθ : 0 < θ`, and `hH_uconv`, the family `p ↦ inner ℝ p q - H p` is bounded above on the nonempty space `EuclideanSpace ℝ (Fin n)` (`bddAbove_legendre_term`), so the `iSup` defining `L q` never returns Mathlib's junk `sSup` value `0`. Likewise, `legendre_exists_linear_lower_bound` and `hg` ensure that the family in `hopfLax` is bounded below (`bddBelow_hopfLax_term`), so `hopfLax` never returns junk `0`. Finally, `hθ : 0 < θ` and `ht : 0 < t` guarantee `θ * t > 0`, so neither `t⁻¹` nor `1 / (θ * t)` divides by zero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxSemiconcavity`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex`, in `PDEBase.HamiltonJacobi.HopfLaxSemiconcavity`

```lean
PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex {n : ℕ}
  {H L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {θ : ℝ} (hH_smooth : ContDiff ℝ 2 H)
  (hθ : 0 < θ)
  (hH_uconv : ∀ (p ξ : EuclideanSpace ℝ (Fin n)), θ * ‖ξ‖ ^ 2 ≤ ((fderiv ℝ (fderiv ℝ H) p) ξ) ξ)
  (hL : ∀ (q : EuclideanSpace ℝ (Fin n)), L q = ⨆ p, inner ℝ p q - H p) (hg : LipschitzWith K g)
  {t : ℝ} (ht : 0 < t) (x z : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.hopfLax L g (x + z) t - 2 * PDEBase.HamiltonJacobi.hopfLax L g x t +
      PDEBase.HamiltonJacobi.hopfLax L g (x - z) t ≤
    1 / (θ * t) * ‖z‖ ^ 2
```

**Proof record:** [[Hopf-Lax-Semiconcavity-Uniformly-Convex.proof]]

## Lean dependencies

- [[Hopf-Lax-Function]]
<!-- generated:end -->
