---
type: "theorem"
title: "Derivatives of the perspective of a function of one variable, and Euler's identity"
summary: "For m > 0 and L differentiable at j/m, the perspective (j, m) ↦ m L(j/m) is Fréchet differentiable at (j, m) with partial derivatives L'(j/m) and L(j/m) - L'(j/m) j/m, and these satisfy Euler's identity G_j j + G_m m = m L(j/m)."
tags: ["analysis", "convex-analysis", "perspective"]
aliases: []
lean: ["AnalysisBase.Convex.hasFDerivAt_perspective", "AnalysisBase.Convex.perspective_euler"]
challenge: "Challenges.AnalysisBase.Convex.Perspective"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $L, L' : \mathbb{R} \to \mathbb{R}$, $j \in \mathbb{R}$ and $m > 0$, and write $G(j, m) = m\,L(j/m)$ for the perspective of $L$ on $\mathbb{R} \times (0, \infty)$.

1. (Derivatives.) If $L$ has derivative $L'(j/m)$ at $j/m$, then $G$ is Fréchet differentiable at $(j, m)$ with derivative
$$(\delta j, \delta m) \mapsto L'(j/m)\,\delta j + \bigl(L(j/m) - L'(j/m)\,\tfrac{j}{m}\bigr)\,\delta m,$$
and its partial derivatives are $G_j(j, m) = L'(j/m)$ (derivative of $j' \mapsto m L(j'/m)$ at $j$) and $G_m(j, m) = -L'(j/m)\,\tfrac{j}{m} + L(j/m)$ (derivative of $m' \mapsto m' L(j/m')$ at $m$).
2. (Euler's identity.) For all functions $L, L'$, all $j$ and all $m > 0$,
$$L'(j/m)\,j + \bigl(-L'(j/m)\,\tfrac{j}{m} + L(j/m)\bigr)\,m = m\,L(j/m).$$

## Why it matters

These are the formulas `eq:pers-derivatives` for $F_j$ and $F_m$ that the paper uses throughout: in Lemma 2.2 ([[Perspective-Linear-Support-Bound]]), in the uniqueness proof of Theorem 1.2 ([[Perspective-Gradient-Monotone]]) and in the a priori estimates of Section 3. Euler's identity expresses the positive $1$-homogeneity of $G$.

## Proof idea

The quotient $(j, m) \mapsto j/m$ is differentiable where $m \ne 0$; the chain rule with $L$ at $j/m$ and the product rule with $m$ give the Fréchet derivative, and the partial derivatives are its restrictions to the coordinate lines. Euler's identity is algebra: $L'(j/m)\,j$ cancels $-L'(j/m)\,(j/m)\,m$ because $m \ne 0$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Remark 2.1 (`rem:Lagrangian`), item 2, equation `eq:pers-derivatives`, `main.tex` lines 438–444; the perspective is `non-sing pers func`, line 327. Euler's identity is not displayed in the paper; it is used in the uniqueness proof of Theorem 1.2 (lines 641–643) and in the proof of Proposition 3.19 (lines 1270–1274).
2. Differences from the paper:
   - The paper's $L(x, v)$ depends on $x \in [0, 1]$, held fixed in $F_j$ and $F_m$; here $x$ is suppressed and $L : \mathbb{R} \to \mathbb{R}$ is arbitrary.
   - The paper assumes $L(x, \cdot) \in C^1$ under Assumption 1. The Lean assumes only that $L$ has derivative $L'(j/m)$ at the one point $j/m$, and states differentiability with `HasFDerivAt` and `HasDerivAt`, not `fderiv` or `deriv`, so no junk value $0$ can enter. $L'$ is an arbitrary function, of which only its value at $j/m$ matters.
   - The paper says $F$, $F_j$, $F_m$ are $C^1$ on $[0, 1] \times \mathbb{R} \times \mathbb{R}^+$; that regularity statement is not part of this note.
   - Euler's identity is stated with the explicit formulas for $G_j$, $G_m$, for arbitrary $L, L'$; by item 1 these are the partial derivatives when $L$ is differentiable at $j/m$.
3. Vacuity check: the hypotheses hold for $L(v) = v^2$, $L'(v) = 2v$, any $j$ and $m = 1$, and the conclusion is then the derivative of $(j, m) \mapsto j^2/m$. The hypothesis $m > 0$ rules out the division $j/0 = 0$; without it Euler's identity fails (for $m = 0$, $L' = 1$, $L = 0$, $j = 1$ the left side is $1$ and the right side $0$).
4. Misprints: none found in Remark 2.1.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Perspective`

**Lean:** `AnalysisBase.Convex.hasFDerivAt_perspective`, in `AnalysisBase.Convex.Perspective`

```lean
AnalysisBase.Convex.hasFDerivAt_perspective {L L' : ℝ → ℝ} {j m : ℝ} (hm : 0 < m)
  (hL' : HasDerivAt L (L' (j / m)) (j / m)) :
  HasFDerivAt (fun p => p.2 * L (p.1 / p.2))
      (L' (j / m) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-L' (j / m) * (j / m) + L (j / m)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (j, m) ∧
    HasDerivAt (fun j' => m * L (j' / m)) (L' (j / m)) j ∧
      HasDerivAt (fun m' => m' * L (j / m')) (-L' (j / m) * (j / m) + L (j / m)) m
```

**Proof record:** [[Perspective-Function-Derivatives.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
