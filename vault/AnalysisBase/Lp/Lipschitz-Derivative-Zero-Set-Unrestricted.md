---
type: "theorem"
title: "Zero derivative of a locally Lipschitz map on its zero set, unrestricted form"
summary: "For a locally Lipschitz map between Euclidean spaces, almost every point of the ambient space is either off the zero set or a point where the map is differentiable with derivative zero."
tags: ["analysis", "lp-spaces", "lipschitz", "differentiability"]
aliases: []
lean: ["AnalysisBase.Lp.ae_hasFDerivAt_zero_of_eq_zero"]
challenge: "Challenges.AnalysisBase.Lp.LipschitzLevelSets"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n, m \ge 0$ be integers, and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be locally Lipschitz continuous. Then for $\mathcal{L}^n$-almost every $x \in \mathbb{R}^n$ the following implication holds: if $f(x) = 0$, then $f$ is Fréchet differentiable at $x$ with Fréchet derivative equal to the zero linear map $0 : \mathbb{R}^n \to \mathbb{R}^m$.

## Why it matters

This is the form of [[Lipschitz-Derivative-Zero-Set]] that is convenient to apply: the exceptional null set lies in $\mathbb{R}^n$ and does not depend on a restriction of Lebesgue measure to the zero set. It is used to conclude that two locally Lipschitz maps that agree on a set have the same derivative almost everywhere on that set.

## Proof idea

Since $Z := \{x : f(x) = 0\}$ is closed, hence measurable, almost everywhere with respect to the restriction of $\mathcal{L}^n$ to $Z$ is the same as the implication "$x \in Z$ implies the property" almost everywhere with respect to $\mathcal{L}^n$. The statement then follows from [[Lipschitz-Derivative-Zero-Set]].

## Fidelity

This is a companion form of [[Lipschitz-Derivative-Zero-Set]] and has no separate statement in the source: Evans–Gariepy, Theorem 3.3(i), says that $Df = 0$ almost everywhere on $\{f = 0\}$, and the statement above is the same assertion with the exceptional set taken in $\mathbb{R}^n$. The two forms are equivalent because $Z$ is closed. Merging the two into a single note would be the better long-term shape.

Vacuity check: the conclusion is `HasFDerivAt f 0 x`, so genuine Fréchet differentiability at $x$ is asserted, and `fderiv` defaulting to $0$ at non-differentiable points plays no role. The hypothesis of local Lipschitz continuity is satisfied by many maps, for example the zero map, for which $Z = \mathbb{R}^n$ and the conclusion says that the zero map has derivative zero everywhere, and the map $x \mapsto \operatorname{dist}(x, C)$ for a closed set $C$ of positive measure, for which the conclusion has content on the fat set $Z = C$. Dimensions $n = 0$ and $m = 0$ are covered. No project-specific definition enters the statement.

## References

- [@evansgariepy2015, Theorem 3.3(i), p. 107] variant: an equivalent reformulation, since the zero set is closed; the book asserts $Df(x) = 0$ for $\mathcal{L}^n$-a.e. $x \in Z$, ours asserts for $\mathcal{L}^n$-a.e. $x \in \mathbb{R}^n$ that $f(x) = 0$ implies `HasFDerivAt f 0 x`; local Lipschitz continuity is Mathlib's `LocallyLipschitz`. Anchor: "Differentiability on level sets".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LipschitzLevelSets`

**Lean:** `AnalysisBase.Lp.ae_hasFDerivAt_zero_of_eq_zero`, in `AnalysisBase.Lp.LipschitzLevelSets`

```lean
AnalysisBase.Lp.ae_hasFDerivAt_zero_of_eq_zero {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitz f) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)), f x = 0 → HasFDerivAt f 0 x
```

**Proof record:** [[Lipschitz-Derivative-Zero-Set-Unrestricted.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
