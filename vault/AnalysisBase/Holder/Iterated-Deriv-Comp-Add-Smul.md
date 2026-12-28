---
type: "theorem"
title: "Derivatives along a ray"
summary: "If u is C^j at x₀ + t e, the j-th derivative of s ↦ u(x₀ + s e) at t is the j-th Fréchet derivative of u at x₀ + t e evaluated j times at e."
tags: ["analysis", "holder-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Holder.iteratedDeriv_comp_add_smul", "AnalysisBase.Holder.iteratedDeriv_comp_add_smul_of_contDiffOn"]
challenge: "Challenges.AnalysisBase.Holder.TaylorJets"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ and $F$ be real normed spaces, $u : E \to F$, $j \in \mathbb{N}$, $x_0, e \in E$ and $t \in \mathbb{R}$.

1. If $u$ is of class $C^j$ at $x_0 + t e$, that is, on a neighbourhood of that point, then the function $\gamma(s) = u(x_0 + s e)$ of one real variable satisfies
$$\gamma^{(j)}(t) = D^j u(x_0 + t e)[e, \dots, e].$$
2. In particular, if $U \subseteq E$ is open, $u$ is of class $C^j$ on $U$ and $x_0 + t e \in U$, the same equality holds.

## Why it matters

It turns derivatives of $u$ along a line into one-variable derivatives, which is how the one-variable Taylor formula of Mathlib gives the remainder estimates [[Taylor-Poly-Remainder-Bound]] and [[Taylor-Poly-Remainder-Holder]] for the polynomial [[Taylor-Poly]].

## Proof idea

By induction on $j$. The case $j = 0$ is the definition. For the step, the identity holds on a neighbourhood of $t$ for order $j - 1$, so the derivative of the left side is the derivative of the right side, which the chain rule computes from the Fréchet derivative of $D^{j-1}u$.

## Fidelity

This is the standard chain-rule computation. The Lean statement uses "$C^j$ at a point" in Mathlib's sense, which is $C^j$ on a neighbourhood, so $D^j u$ is the true derivative there and not a junk value. The Lean conclusion is the equality alone. That $\gamma$ is of class $C^j$ near $t$, so that $\gamma^{(j)}(t)$ is a true derivative too, follows from the hypothesis by composition with an affine map, but isn't part of the Lean statement. For $j = 0$ both sides are $u(x_0 + t e)$. Nothing is vacuous: the hypothesis is satisfied by every smooth $u$, and no finite dimension or completeness is needed. The two parts differ only in how the hypothesis is stated. Project lemma: it has no printed source.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets`

**Lean:** `AnalysisBase.Holder.iteratedDeriv_comp_add_smul`, in `AnalysisBase.Holder.TaylorJets`

```lean
AnalysisBase.Holder.iteratedDeriv_comp_add_smul.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
  {u : E → F} {x₀ e : E} {t : ℝ} (hu : ContDiffAt ℝ (↑j) u (x₀ + t • e)) :
  iteratedDeriv j (fun s => u (x₀ + s • e)) t = (iteratedFDeriv ℝ j u (x₀ + t • e)) fun x => e
```

**Proof record:** [[Iterated-Deriv-Comp-Add-Smul.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
