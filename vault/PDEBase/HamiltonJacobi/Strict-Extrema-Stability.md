---
type: "theorem"
title: "Stability of strict local extrema under locally uniform convergence"
summary: "If continuous functions converge locally uniformly and the limit minus a continuous test function has a strict local maximum (or minimum) at a point, the approximants minus the test function have local maxima (minima) arbitrarily close to it."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.eventually_exists_isLocalMax_in_ball_of_strictLocalMax", "PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax", "PDEBase.HamiltonJacobi.eventually_exists_isLocalMin_in_ball_of_strictLocalMin", "PDEBase.HamiltonJacobi.exists_isLocalMin_subseq_tendsto_of_strictLocalMin"]
challenge: "Challenges.PDEBase.HamiltonJacobi.StrictExtremaStability"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \in \mathbb{N}$. In all four statements, $u_k : \mathbb{R}^n \to \mathbb{R}$ ($k \in \mathbb{N}$) are continuous functions that converge locally uniformly on $\mathbb{R}^n$ to a function $v$ (every point has a neighbourhood on which the convergence is uniform), $\varphi : \mathbb{R}^n \to \mathbb{R}$ is continuous, and $x_0 \in \mathbb{R}^n$. A local maximum or minimum of $u_k - \varphi$ means a local extremum of that function on a neighbourhood of the point in $\mathbb{R}^n$.

1. (Maxima, ball form.) Suppose $v - \varphi$ has a strict local maximum at $x_0$: there is a punctured neighbourhood of $x_0$ on which $v - \varphi < (v - \varphi)(x_0)$. Then for every $r > 0$ there is $K$ such that for every $k \ge K$ the function $u_k - \varphi$ has a local maximum at some point of the open ball $B(x_0, r)$.
2. (Maxima, subsequence form.) Under the same assumptions as in (1), there are points $x_k \in \mathbb{R}^n$ and a strictly increasing map $\sigma : \mathbb{N} \to \mathbb{N}$ such that $u_k - \varphi$ has a local maximum at $x_k$ for all large $k$, and $x_{\sigma(j)} \to x_0$ as $j \to \infty$.
3. (Minima, ball form.) The same as (1) with a strict local minimum of $v - \varphi$ at $x_0$ (so $v - \varphi > (v - \varphi)(x_0)$ on a punctured neighbourhood), concluding that $u_k - \varphi$ has a local minimum at some point of $B(x_0, r)$ for all large $k$.
4. (Minima, subsequence form.) The same as (2) for minima, under the assumptions of (3).

## Why it matters

This is the device that turns a strict touching point of the limit into touching points of the approximants. It is used to prove that vanishing-viscosity limits and locally uniform limits of viscosity solutions are again viscosity solutions ([[Viscosity-Solution-Stability]], [[Vanishing-Viscosity-Limit]]).

## Proof idea

By strictness and continuity, $v - \varphi$ is strictly below its value at $x_0$ on a small sphere around $x_0$, with a positive gap by compactness. Locally uniform convergence makes $u_k - \varphi$ larger at the centre than on that sphere for large $k$, so its maximum over the closed ball is attained in the open ball, which gives a local maximum of $u_k - \varphi$ in $\mathbb{R}^n$. The subsequence form is obtained by choosing such a point inside $B(x_0, 1/(j+1))$ for increasing $k = \sigma(j)$. Minima are handled by the same argument with all inequalities reversed.

## Fidelity

1. Tran (2021), Lemma 1.12 (the stability lemma for maximum and minimum points), `chapter1-HJ.tex`, lines 624–629, proof lines 632–652.
2. Differences from the book:
   - The book has a family $\{u^\varepsilon\}_{\varepsilon > 0}$ with $\varepsilon \to 0^+$ and a sequence $\varepsilon_j \searrow 0$; the Lean has a sequence $u_k$ indexed by $\mathbb{N}$.
   - The book takes $\varphi \in C^1$ and $u(x_0) = \varphi(x_0)$ (its limit is called $u$); the Lean takes $\varphi$ only continuous and does not normalise $v(x_0) = \varphi(x_0)$. Neither is used in the proof, so the Lean is more general.
   - The book assumes the limit continuous; the Lean does not assume it, since a locally uniform limit of continuous functions is continuous.
   - The book's conclusion is one statement (for small $\varepsilon$ there are nearby local extrema, and a subsequence of them converges to $x_0$). The Lean splits it into a ball form (1), (3), which is stronger because it holds for every radius along the whole sequence, and a subsequence form (2), (4) matching the book's wording. In (2) and (4) the points $x_k$ are only constrained by the local extremum property for large $k$; for small $k$ they are arbitrary.
   - The book's proof maximizes over a closed ball and notes the maximizer is interior; the Lean conclusion is the local-extremum statement that this yields.
   - The book treats maxima and says minima are similar; the Lean states both.
3. Vacuity check: the hypotheses are satisfiable, for example $v(y) = -\|y - x_0\|^2$, $\varphi = 0$, $u_k = v$. No derivative, integral, infimum, supremum or division occurs in the statements. If $n = 0$ the space is a point, the punctured neighbourhood filter is trivial, so the strictness hypothesis holds vacuously, and the conclusions hold since the point is a local extremum; this is a harmless degenerate case.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 1.12.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.StrictExtremaStability`

**Lean:** `PDEBase.HamiltonJacobi.eventually_exists_isLocalMax_in_ball_of_strictLocalMax`, in `PDEBase.HamiltonJacobi.StrictExtremaStability`

```lean
PDEBase.HamiltonJacobi.eventually_exists_isLocalMax_in_ball_of_strictLocalMax {n : ℕ}
  {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v φ : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} (hu_cont : ∀ (k : ℕ), Continuous (u k)) (hφ_cont : Continuous φ)
  (htend : TendstoLocallyUniformly u v Filter.atTop)
  (hstrict : ∀ᶠ (y : EuclideanSpace ℝ (Fin n)) in nhdsWithin x₀ {x₀}ᶜ, v y - φ y < v x₀ - φ x₀)
  {r : ℝ} (hr : 0 < r) :
  ∀ᶠ (k : ℕ) in Filter.atTop, ∃ x ∈ Metric.ball x₀ r, IsLocalMax (fun y => u k y - φ y) x
```

**Proof record:** [[Strict-Extrema-Stability.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
