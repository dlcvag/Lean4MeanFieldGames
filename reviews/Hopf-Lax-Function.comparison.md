# Audit comparison: `Hopf-Lax-Function`

Verdict: PASS

## Source reconstruction

From Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §3.3.2, formula (21), pp. 122–123:

Given $n \in \mathbb{N}$, a Lagrangian $L : \mathbb{R}^n \to \mathbb{R}$ (assumed convex and superlinear in Evans's theorems), and an initial datum $g : \mathbb{R}^n \to \mathbb{R}$ (assumed Lipschitz in Evans's theorems), the Hopf–Lax formula is defined for $x \in \mathbb{R}^n$ and $t > 0$ by
$$
u(x, t) = \min_{y \in \mathbb{R}^n} \left\{ t\, L\!\left(\frac{x - y}{t}\right) + g(y) \right\},
$$
with initial value $u(x, 0) = g(x)$.

## Definition verdicts

1. **Body:** PASS. `hopfLaxInf L φ x τ` is `⨅ y, τ * L (τ⁻¹ • (x - y)) + φ y`, and `hopfLax L g x t` is `if 0 < t then hopfLaxInf L g x t else g x`. For $t > 0$ and $t = 0$, this matches Evans §3.3.2 (21) verbatim.
2. **Carrier or type:** PASS. `EuclideanSpace ℝ (Fin n) → ℝ → ℝ` (with `L, g` as parameters), matching Evans's real-valued $u(x, t)$ on $\mathbb{R}^n \times [0, \infty)$ (totalized to $t \in \mathbb{R}$ by setting $u(x, t) = g(x)$ for $t \le 0$).
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear.
4. **Characterization vs. consistency:** PASS. Exact definition of the Hopf–Lax function for $t \ge 0$ (using `⨅` in place of Evans's `min`, which is shown to be attained in `Hopf-Lax-Minimizer-Exists` under Evans's hypotheses).
5. **Arbitrary choice / junk values:** PASS. `hopfLax` guards `0 < t` before invoking `hopfLaxInf`, so `t⁻¹` is never evaluated at $0$ inside `hopfLax`. For `⨅` in `ℝ`, the domain `EuclideanSpace ℝ (Fin n)` is always nonempty (`0`), and under Evans's standing hypotheses ($L$ convex and superlinear, $g$ Lipschitz, or bounded-below objective), the family is bounded below so `⨅` is the genuine real infimum. The note transparently documents Lean's `0` junk value when the objective is unbounded below (e.g., $L \equiv 0$, $g(y) = y$) and notes that `t < 0` is unused. No `Classical.choose`, derivative, or integral appears.

## Fidelity and sanity checks

- **Note vs. Lean:** The note matches both `hopfLaxInf` and `hopfLax` in `PDEBase.Spec.HamiltonJacobi.HopfLax` accurately and honestly documents all conventions.
- **Mechanical warnings:** None reported for `Hopf-Lax-Function`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Evans §3.3.2 (21). |
| `(L : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Lagrangian $L : \mathbb{R}^n \to \mathbb{R}$ in Evans §3.3.2 (21). |
| `(φ : EuclideanSpace ℝ (Fin n) → ℝ)` (in `hopfLaxInf`) / `(g : EuclideanSpace ℝ (Fin n) → ℝ)` (in `hopfLax`) | source | Initial / data function $g$ (or $\varphi$) in Evans §3.3.2 (21). |
| `(x : EuclideanSpace ℝ (Fin n))` | source | Spatial evaluation point $x \in \mathbb{R}^n$. |
| `(τ : ℝ)` (in `hopfLaxInf`) / `(t : ℝ)` (in `hopfLax`) | source | Time variable $t$ (totalized to $\mathbb{R}$; `hopfLax` guards `0 < t` and returns `g x` for `t ≤ 0`). |
