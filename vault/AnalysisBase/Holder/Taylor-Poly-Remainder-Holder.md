---
type: "theorem"
title: "Taylor remainder bound for functions with Hölder $k$-th derivative"
summary: "If u is C^k on a convex open set U and its k-th derivative is β-Hölder with constant C, then the distance from u(x) to its order-k Taylor polynomial at x₀ is at most C/k! times ‖x - x₀‖^(k+β); if all jets of order up to k vanish at x₀ then ‖u(x)‖ obeys the same bound."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Holder.norm_sub_taylorPoly_le_of_holder", "AnalysisBase.Holder.norm_le_of_holder_of_iteratedFDeriv_eq_zero"]
challenge: "Challenges.AnalysisBase.Holder.TaylorJets"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a real normed space, $F$ a real Banach space, $k \ge 1$ an integer, $U \subseteq E$ open and convex, and $u : E \to F$ of class $C^k$ on $U$. Let $C, \beta \in \mathbb{R}$ with $\beta > 0$ be such that
$$\bigl\lVert D^k u(a) - D^k u(b) \bigr\rVert \le C\, \lVert a - b \rVert^{\beta} \quad \text{for all } a, b \in U,$$
with the operator norm on $k$-linear maps. Then for all $x_0, x \in U$,

1. $$\bigl\lVert u(x) - T_k u(x_0; x) \bigr\rVert \le \frac{C}{k!}\, \lVert x - x_0 \rVert^{k + \beta},$$
where $T_k u(x_0; \cdot)$ is the Taylor polynomial of [[Taylor-Poly]];
2. if moreover $D^j u(x_0) = 0$ for all $j \le k$, then $\lVert u(x) \rVert \le \frac{C}{k!} \lVert x - x_0 \rVert^{k + \beta}$.

## Why it matters

It is the pointwise estimate behind the higher-order Hölder regularity theory: a function with a Hölder $k$-th derivative is approximated by its Taylor polynomial to order $k + \beta$, with the constant tracked. The restriction $\beta \le 1$ of the usual Hölder condition is not needed.

## Proof idea

Apply the integral form of the remainder of order $k - 1$ to $u$ along the segment from $x_0$ to $x$. Subtracting the $k$-th term of the polynomial leaves $\frac{1}{(k-1)!}\int_0^1 (1-t)^{k-1}\bigl(D^k u(x_0 + t y) - D^k u(x_0)\bigr)[y]^k\,dt$ with $y = x - x_0$. The Hölder bound makes the integrand at most $C t^{\beta}(1-t)^{k-1}\lVert y\rVert^{k+\beta}$, and $\int_0^1 (1-t)^{k-1}\,dt = 1/k$, which gives the factor $1/k!$. Part 2 holds because the polynomial is $0$ when all jets vanish at $x_0$.

## Fidelity

This is the Taylor estimate for Hölder derivatives, standard in Schauder theory. The statement differs from the usual one in allowing any $\beta > 0$ and any real $C$, which only makes it more general, and in using the polynomial built from diagonal values. Checked for vacuity: for $x = x_0$ both sides are $0$; for $x \neq x_0$ the hypothesis forces $C \ge 0$ whenever $U$ has two distinct points. The hypothesis is satisfiable, for instance by any $C^{k+1}$ function with bounded $(k+1)$-st derivative and $\beta = 1$. The real power $\lVert x - x_0 \rVert^{k+\beta}$ is the real-exponent power, with $0^{k+\beta} = 0$. Project lemma: it has no printed source in this form.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets`

**Lean:** `AnalysisBase.Holder.norm_sub_taylorPoly_le_of_holder`, in `AnalysisBase.Holder.TaylorJets`

```lean
AnalysisBase.Holder.norm_sub_taylorPoly_le_of_holder.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {k : ℕ} (hk : 1 ≤ k) {u : E → F} {U : Set E} {x₀ x : E} {C β : ℝ}
  (hU : IsOpen U) (hconv : Convex ℝ U) (hu : ContDiffOn ℝ (↑k) u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U)
  (hβ : 0 < β)
  (hC : ∀ a ∈ U, ∀ b ∈ U, ‖iteratedFDeriv ℝ k u a - iteratedFDeriv ℝ k u b‖ ≤ C * ‖a - b‖ ^ β) :
  ‖u x - AnalysisBase.Holder.taylorPoly k u x₀ x‖ ≤ C / ↑k.factorial * ‖x - x₀‖ ^ (↑k + β)
```

**Proof record:** [[Taylor-Poly-Remainder-Holder.proof]]

## Lean dependencies

- [[Taylor-Poly]]
<!-- generated:end -->
