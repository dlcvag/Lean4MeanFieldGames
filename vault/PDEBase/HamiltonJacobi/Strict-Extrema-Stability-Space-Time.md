---
type: "theorem"
title: "Stability of strict local maxima on an open space-time set"
summary: "On I × ℝ^d with I open, locally uniform limits of continuous functions inherit nearby local maxima of the approximants from a strict local maximum of the limit minus a continuous test function."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscosityStability"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ and let $I \subseteq \mathbb{R}$ be open. Space-time points are written $(t, x)$ with $t \in \mathbb{R}$ and $x \in \mathbb{R}^d$. Let $u_k : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ ($k \in \mathbb{N}$) be functions that are continuous on $I \times \mathbb{R}^d$ and converge locally uniformly on $I \times \mathbb{R}^d$ to a function $v$ (every point of $I \times \mathbb{R}^d$ has a neighbourhood on which the convergence is uniform). Let $\varphi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ be continuous on all of $\mathbb{R} \times \mathbb{R}^d$. Let $t_0 \in I$, $x_0 \in \mathbb{R}^d$, and suppose $v - \varphi$ has a strict local maximum at $(t_0, x_0)$: on a punctured neighbourhood of $(t_0, x_0)$ in $\mathbb{R} \times \mathbb{R}^d$ one has $(v - \varphi)(t, x) < (v - \varphi)(t_0, x_0)$.

Then there are a strictly increasing map $\sigma : \mathbb{N} \to \mathbb{N}$ and points $z_m = (s_m, y_m)$ with $s_m \in I$ for every $m$, such that $u_{\sigma(m)} - \varphi$ has a local maximum at $z_m$ (as a function on a neighbourhood in $\mathbb{R} \times \mathbb{R}^d$) for every $m$, and $z_m \to (t_0, x_0)$.

## Why it matters

This is Lemma 1.12 on the cylinder $I \times \mathbb{R}^d$, in the form needed to pass viscosity inequalities to the limit: it produces the touching points of the approximating functions near the touching point of the limit. It is the key step in [[Viscosity-Solution-Stability]] and [[Vanishing-Viscosity-Limit]].

## Proof idea

Because $I$ is open, a small closed ball around $(t_0, x_0)$ lies in $I \times \mathbb{R}^d$ and the strict maximum holds on it. On its boundary sphere $v - \varphi$ is below the value at the centre by a positive margin (compactness and continuity). Locally uniform convergence on that compact ball makes $u_k - \varphi$ larger at the centre than on the sphere for large $k$, so its maximum over the ball is attained in the interior, which is a local maximum in the whole space. Applying this with radii $1/(m+1)$ and increasing indices gives $\sigma$ and the points $z_m$.

## Fidelity

1. Tran (2021), Lemma 1.12, `chapter1-HJ.tex`, lines 624–629, proof lines 632–652.
2. Differences from the book:
   - The book states the lemma for functions on $\mathbb{R}^n$ with a parameter $\varepsilon \to 0^+$; the Lean works on the product $\mathbb{R} \times \mathbb{R}^d$, with convergence only on the open cylinder $I \times \mathbb{R}^d$, and with a sequence. The book uses the lemma on $\mathbb{R}^n \times (0, \infty)$ in the proofs of Theorems 1.13 and 1.17 without restating it; this note is that application written out.
   - The book takes $\varphi \in C^1$ and $u(x_0) = \varphi(x_0)$; the Lean takes $\varphi$ merely continuous on the whole space and does not normalise.
   - The functions $u_k$ are continuous only on $I \times \mathbb{R}^d$ and are arbitrary outside it. This is harmless, since the local maxima found lie in the open set $I \times \mathbb{R}^d$; the Lean states this by requiring the first coordinate of each $z_m$ to lie in $I$.
   - The conclusion gives a subsequence $\sigma$ along which local maxima exist at every index; the book states it for $\varepsilon_j \searrow 0$. Only maxima are covered here; the minimum case needed for supersolutions is obtained in the Lean by negating the functions.
3. Vacuity check: the hypotheses are satisfiable, for example $I = (0, \infty)$, $u_k = v = -\|x - x_0\|^2 - (t - t_0)^2$, $\varphi = 0$. No derivative, integral, infimum, supremum or division occurs. The limit $v$ is not assumed continuous, but it is, being a locally uniform limit of continuous functions, which is what the proof uses.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Lemma 1.12.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscosityStability`

**Lean:** `PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime`, in `PDEBase.HamiltonJacobi.ViscosityStability`

```lean
PDEBase.HamiltonJacobi.exists_isLocalMax_subseq_tendsto_of_strictLocalMax_spacetime {d : ℕ}
  {I : Set ℝ} (hI : IsOpen I) {u : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {v φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I) {x₀ : EuclideanSpace ℝ (Fin d)}
  (hu_cont : ∀ (k : ℕ), ContinuousOn (u k) (I ×ˢ Set.univ)) (hφ_cont : Continuous φ)
  (htend : TendstoLocallyUniformlyOn u v Filter.atTop (I ×ˢ Set.univ))
  (hstrict :
    ∀ᶠ (z : ℝ × EuclideanSpace ℝ (Fin d)) in nhdsWithin (t₀, x₀) {(t₀, x₀)}ᶜ,
      v z - φ z < v (t₀, x₀) - φ (t₀, x₀)) :
  ∃ σ z,
    StrictMono σ ∧
      (∀ (m : ℕ), (z m).1 ∈ I) ∧
        (∀ (m : ℕ), IsLocalMax (fun y => u (σ m) y - φ y) (z m)) ∧
          Filter.Tendsto z Filter.atTop (nhds (t₀, x₀))
```

**Proof record:** [[Strict-Extrema-Stability-Space-Time.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
