---
type: "theorem"
title: "The momentum derivative of a superlinear Hamiltonian with positive second derivative is a bijection"
summary: "If p ↦ H(x, p) is differentiable with derivative D_pH(x, p), superlinear, and d/dp D_pH(x, p) > 0 everywhere, then D_pH(x, ·) is strictly increasing, continuous, tends to ±∞ at ±∞, and is a bijection of ℝ."
tags: ["analysis", "convex-analysis", "legendre-transform"]
aliases: []
lean: ["AnalysisBase.Convex.strictMono_continuous_bijective_of_superlinear"]
challenge: "Challenges.AnalysisBase.Convex.LegendreParameter"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H, D_pH : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and fix $x \in \mathbb{R}$. Suppose

* $p \mapsto H(x, p)$ has derivative $D_pH(x, p)$ at every $p \in \mathbb{R}$;
* $H(x, p)/|p| \to +\infty$ as $|p| \to \infty$;
* $\frac{d}{dp} D_pH(x, p) > 0$ for every $p$.

Then $p \mapsto D_pH(x, p)$ is strictly increasing and continuous, tends to $+\infty$ as $p \to +\infty$ and to $-\infty$ as $p \to -\infty$, and is a bijection of $\mathbb{R}$ onto $\mathbb{R}$.

## Why it matters

It is the first step of the Legendre duality of Remark 2.1 of the paper: for each velocity $v$ there is exactly one momentum $p$ with $D_pH(x, p) = -v$, the maximizer in $L(x, v) = \sup_p(-vp - H(x, p))$.

## Proof idea

$D_pH(x, \cdot)$ has a positive derivative everywhere, so it is differentiable, hence continuous, and strictly increasing by the mean value theorem. Superlinearity and the mean value theorem on $[0, p]$ give, for $p > 0$, a point $c \in (0, p)$ with $D_pH(x, c) = (H(x, p) - H(x, 0))/p \to +\infty$; monotonicity turns this into $D_pH(x, p) \to +\infty$, and symmetrically at $-\infty$. A continuous strictly increasing function with these limits is a bijection by the intermediate value theorem.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Assumption 1 (`assump:H`), `main.tex` lines 412–421, and Remark 2.1 (`rem:Lagrangian`), lines 424–436, where this is part of "standard convex analysis".
2. Differences from the paper:
   - The paper assumes $H \in C^1([0, 1] \times \mathbb{R})$, $D_pH \in C^1([0, 1] \times \mathbb{R})$, superlinearity and $D_{pp}H > 0$ for all $x \in [0, 1]$. The Lean assumes only the hypotheses at the single parameter $x$, which is any real number, and only differentiability in $p$.
   - $D_pH$ is an explicit function, tied to $H$ by `HasDerivAt`. $D_{pp}H > 0$ is written `0 < deriv (DpH x) p`; since `deriv` is $0$ where a function is not differentiable, this hypothesis also forces $D_pH(x, \cdot)$ to be differentiable everywhere, so no junk value is accepted.
   - The paper does not state this lemma; it is used implicitly in Remark 2.1.
3. Vacuity check: $H(x, p) = p^2$, $D_pH(x, p) = 2p$ satisfies all three hypotheses ($p^2/|p| = |p| \to \infty$, derivative $2 > 0$), and the conclusion is not trivial. Superlinearity is stated with the filter `cocompact ℝ`, which is $|p| \to \infty$.
4. The other results of the packet (attainment and uniqueness of the optimizer, the derivative and duality identities, strict convexity, and joint $C^1$ regularity of $L$ and $D_vL$) are stated in terms of `AnalysisBase.Convex.paramLegendre`, which is not in `Spec/`; they have no note yet.
5. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LegendreParameter`

**Lean:** `AnalysisBase.Convex.strictMono_continuous_bijective_of_superlinear`, in `AnalysisBase.Convex.LegendreParameter`

```lean
AnalysisBase.Convex.strictMono_continuous_bijective_of_superlinear {H DpH : ℝ → ℝ → ℝ} {x : ℝ}
  (hDpH : ∀ (p : ℝ), HasDerivAt (H x) (DpH x p) p)
  (hsuper : Filter.Tendsto (fun p => H x p / |p|) (Filter.cocompact ℝ) Filter.atTop)
  (hDppH : ∀ (p : ℝ), 0 < deriv (DpH x) p) :
  StrictMono (DpH x) ∧
    Continuous (DpH x) ∧
      Filter.Tendsto (DpH x) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (DpH x) Filter.atBot Filter.atBot ∧ Function.Bijective (DpH x)
```

**Proof record:** [[Hamiltonian-Momentum-Derivative-Bijective.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
