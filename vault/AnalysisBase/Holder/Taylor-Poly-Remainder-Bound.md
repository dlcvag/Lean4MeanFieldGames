---
type: "theorem"
title: "Taylor remainder bound for $C^{k+1}$ functions on a convex open set"
summary: "If u is C^{k+1} on a convex open set U with the (k+1)-st derivative bounded by M, then the distance from u(x) to its order-k Taylor polynomial at x₀ is at most M/(k+1)! times ‖x - x₀‖^(k+1)."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Holder.norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le"]
challenge: "Challenges.AnalysisBase.Holder.TaylorJets"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a real normed space and $F$ a real Banach space. Let $U \subseteq E$ be open and convex, $k \in \mathbb{N}$, and let $u : E \to F$ be of class $C^{k+1}$ on $U$. Suppose $M \in \mathbb{R}$ is such that $\|D^{k+1}u(z)\| \le M$ for every $z \in U$, where the norm is the operator norm of the $(k+1)$-linear map. Then for all $x_0, x \in U$,
$$\bigl\lVert u(x) - T_k u(x_0; x) \bigr\rVert \le \frac{M}{(k+1)!}\, \lVert x - x_0 \rVert^{k+1},$$
where $T_k u(x_0; \cdot)$ is the Taylor polynomial of [[Taylor-Poly]].

## Why it matters

It's the basic remainder estimate for [[Taylor-Poly]] and the integer-order counterpart of the Hölder version [[Taylor-Poly-Remainder-Holder]].

## Proof idea

Mathlib's Taylor formula with integral remainder along the segment from $x_0$ to $x$ writes the error as $\frac{1}{k!}\int_0^1 (1-t)^k D^{k+1}u(x_0 + t(x - x_0))[x - x_0]^{k+1}\,dt$. Bounding the integrand by $M(1-t)^k\lVert x - x_0\rVert^{k+1}$ and using $\int_0^1 (1-t)^k\,dt = 1/(k+1)$ gives the bound.

## Fidelity

This is the classical Taylor estimate for the Lagrange form of the remainder in Banach spaces. Convexity of $U$ keeps the segment inside $U$, and openness makes $C^{k+1}$ on $U$ the same as $C^{k+1}$ at each point. Completeness of $F$ is needed for the integral. Checked for vacuity: the bound hypothesis is satisfiable, for instance by a polynomial of degree $k$ with $M = 0$, and then $u$ equals its Taylor polynomial. No sign condition on $M$ is needed, since the hypothesis forces $M \ge 0$ when $U$ is nonempty. Project lemma: it has no printed source in this form.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets`

**Lean:** `AnalysisBase.Holder.norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le`, in `AnalysisBase.Holder.TaylorJets`

```lean
AnalysisBase.Holder.norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le.{u_1, u_2} {E : Type u_1}
  {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {k : ℕ} {u : E → F} {U : Set E} {x₀ x : E} {M : ℝ} (hU : IsOpen U)
  (hconv : Convex ℝ U) (hu : ContDiffOn ℝ (↑(k + 1)) u U) (hx₀ : x₀ ∈ U) (hx : x ∈ U)
  (hM : ∀ z ∈ U, ‖iteratedFDeriv ℝ (k + 1) u z‖ ≤ M) :
  ‖u x - AnalysisBase.Holder.taylorPoly k u x₀ x‖ ≤ M / ↑(k + 1).factorial * ‖x - x₀‖ ^ (k + 1)
```

**Proof record:** [[Taylor-Poly-Remainder-Bound.proof]]

## Lean dependencies

- [[Taylor-Poly]]
<!-- generated:end -->
