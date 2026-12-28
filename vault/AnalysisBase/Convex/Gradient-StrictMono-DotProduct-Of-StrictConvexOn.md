---
type: "theorem"
title: "Coordinate gradient of a strictly convex function is strictly monotone"
summary: "On $\\mathbb{R}^d$, the coordinate gradient of a strictly convex function satisfies $(g_p - g_q) \\cdot (p - q) > 0$ for distinct points $p, q$."
tags: ["analysis", "convexity", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.gradient_strictMono_dotProduct_of_strictConvexOn"]
challenge: "Challenges.AnalysisBase.Convex.StrictMonotoneGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $s \subseteq \mathbb{R}^d$, and let $f : \mathbb{R}^d \to \mathbb{R}$ be strictly convex on $s$. If $p, q \in s$ with $p \neq q$, and $g_p, g_q \in \mathbb{R}^d$ represent the Fréchet derivatives of $f$ at $p$ and $q$ in coordinates (that is, $Df(p)(v) = \sum_{i=1}^d (g_p)_i v_i$ and $Df(q)(v) = \sum_{i=1}^d (g_q)_i v_i$ for all $v \in \mathbb{R}^d$), then
$$
(g_p - g_q) \cdot (p - q) > 0.
$$

## Why it matters

Provides the coordinate dot-product form of strict gradient monotonicity on `Fin d → ℝ`, matching the finite-dimensional momentum variable in mean-field game Hamiltonians.

## Proof idea

Applies `fderiv_strictMono_of_strictConvexOn` to the coordinate linear functionals $\sum_i (g_p)_i \mathrm{proj}_i$ and $\sum_i (g_q)_i \mathrm{proj}_i$ and simplifies their difference on $p - q$ to `dotProduct (gp - gq) (p - q)`.

## Fidelity

Coordinate-space (`Fin d → ℝ`) specialization of `fderiv_strictMono_of_strictConvexOn`. No source prints this statement; it is a project lemma. It follows from the strict tangent bound (5.15) of Ekeland and Témam (1999), Chapter I, §5.2, Proposition I.5.4, printed p. 25, applied to $(p,q)$ and to $(q,p)$, with the two strict inequalities added. The source uses a Gâteaux differential on a real locally convex space; this note assumes Fréchet derivatives, which are Gâteaux derivatives, so its hypothesis is stronger than the source's.

Vacuity check: uses explicit `HasFDerivAt` witnesses for the coordinate linear functionals; satisfied by $f(x) = \frac{1}{2}\sum_i x_i^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.StrictMonotoneGradient`

**Lean:** `AnalysisBase.Convex.gradient_strictMono_dotProduct_of_strictConvexOn`, in `AnalysisBase.Convex.StrictMonotoneGradient`

```lean
AnalysisBase.Convex.gradient_strictMono_dotProduct_of_strictConvexOn {d : ℕ} {s : Set (Fin d → ℝ)}
  {f : (Fin d → ℝ) → ℝ} (hf : StrictConvexOn ℝ s f) {p q : Fin d → ℝ} (hp : p ∈ s) (hq : q ∈ s)
  (hpq : p ≠ q) {gp gq : Fin d → ℝ} (hgp : HasFDerivAt f (∑ i, gp i • ContinuousLinearMap.proj i) p)
  (hgq : HasFDerivAt f (∑ i, gq i • ContinuousLinearMap.proj i) q) : 0 < (gp - gq) ⬝ᵥ (p - q)
```

**Proof record:** [[Gradient-StrictMono-DotProduct-Of-StrictConvexOn.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
