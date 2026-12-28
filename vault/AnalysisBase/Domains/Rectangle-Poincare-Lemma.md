---
type: "theorem"
title: "Poincaré lemma on a closed rectangle"
summary: "A C¹ pair (P, Q) on a non-degenerate closed rectangle with ∂_t P = ∂_x Q inside has a unique C² potential φ with φ(a, c) = 0, ∂_x φ = P and ∂_t φ = Q; two C¹ functions with the same partial derivatives inside differ by a constant."
tags: ["analysis", "calculus", "rectangle", "poincare-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.rect_poincare_lemma", "AnalysisBase.Domains.rect_potential_unique_up_to_const"]
challenge: "Challenges.AnalysisBase.Domains.RectanglePotential"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$ and $R = [a, b] \times [c, d]$, with partial derivatives taken within $R$ ([[Rectangle-C1-Partial-Derivatives]]).

1. (Uniqueness up to constants.) If $\varphi_1, \varphi_2 \in C^1(R)$ have $\partial_t \varphi_1 = \partial_t \varphi_2$ and $\partial_x \varphi_1 = \partial_x \varphi_2$ on $(a, b) \times (c, d)$, then there is a constant $C$ with $\varphi_1 = \varphi_2 + C$ on $R$, and in fact $\varphi_1 - \varphi_2 = \varphi_1(a, c) - \varphi_2(a, c)$ on $R$.
2. (Poincaré lemma.) If $P, Q \in C^1(R)$ satisfy $\partial_t P = \partial_x Q$ on $(a, b) \times (c, d)$, then there is $\varphi \in C^2(R)$ with $\varphi(a, c) = 0$, $\partial_x \varphi = P$ and $\partial_t \varphi = Q$ on $R$; and every $\psi \in C^1(R)$ with $\psi(a, c) = 0$ and $\partial_x \psi = P$, $\partial_t \psi = Q$ on $(a, b) \times (c, d)$ equals $\varphi$ on $R$.

## Why it matters

This is the statement the Linking Lemma of the paper invokes: "there exists a unique function $\varphi$" with $\varphi_x = m$, $\varphi_t = mD_pH(x, u_x)$, $\varphi(0, 0) = 0$. Item 1 is also the last step of the uniqueness proof of Theorem 1.2.

## Proof idea

Item 1 is [[Rectangle-Const-Of-Zero-Partials]] applied to $\varphi_1 - \varphi_2$. Item 2: existence is the explicit potential of [[Rectangle-Potential]], and uniqueness is item 1 with the normalization at $(a, c)$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 2.4 (`Linking Lemma`), display `potential function`, `main.tex` lines 574–586; item 1 also in the proof of Theorem 1.2, lines 650–659.
2. Differences from the paper:
   - The paper cites the Poincaré lemma on the simply connected open set $\Omega$; the Lean proves it directly on a closed rectangle for $C^1$ data, with compatibility only in the interior, and gives a $C^2$ potential on the closed rectangle.
   - The normalization $\varphi(0, 0) = 0$ is at the corner $(a, c)$, which lies in the closed rectangle; in the paper $\varphi$ is defined on the open $\Omega$, which does not contain $(0, 0)$.
   - Uniqueness is among $C^1(R)$ functions whose partial derivatives agree with $P$, $Q$ in the interior.
3. Vacuity check: $P = 1$, $Q = 0$ on $[0, 1]^2$ give $\varphi(t, x) = x$, and $\psi(t, x) = x + t$ fails the hypothesis $\partial_t \psi = Q$, as it should. The hypotheses of item 1 hold for $\varphi_1 = \varphi_2 + 5$, and the constant is $5$.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.RectanglePotential`

**Lean:** `AnalysisBase.Domains.rect_poincare_lemma`, in `AnalysisBase.Domains.RectanglePotential`

```lean
AnalysisBase.Domains.rect_poincare_lemma {a b c d : ℝ} (hab : a < b) (hcd : c < d) {P Q : ℝ × ℝ → ℝ}
  (hP : ContDiffOn ℝ 1 P (Set.Icc a b ×ˢ Set.Icc c d))
  (hQ : ContDiffOn ℝ 1 Q (Set.Icc a b ×ˢ Set.Icc c d))
  (hcompat :
    ∀ z ∈ Set.Ioo a b ×ˢ Set.Ioo c d,
      (fderivWithin ℝ P (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0) =
        (fderivWithin ℝ Q (Set.Icc a b ×ˢ Set.Icc c d) z) (0, 1)) :
  ∃ φ,
    ContDiffOn ℝ 2 φ (Set.Icc a b ×ˢ Set.Icc c d) ∧
      φ (a, c) = 0 ∧
        (∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d,
            (fderivWithin ℝ φ (Set.Icc a b ×ˢ Set.Icc c d) z) (0, 1) = P z ∧
              (fderivWithin ℝ φ (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0) = Q z) ∧
          ∀ (ψ : ℝ × ℝ → ℝ),
            ContDiffOn ℝ 1 ψ (Set.Icc a b ×ˢ Set.Icc c d) →
              ψ (a, c) = 0 →
                (∀ z ∈ Set.Ioo a b ×ˢ Set.Ioo c d,
                    (fderivWithin ℝ ψ (Set.Icc a b ×ˢ Set.Icc c d) z) (0, 1) = P z ∧
                      (fderivWithin ℝ ψ (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0) = Q z) →
                  ∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d, ψ z = φ z
```

**Proof record:** [[Rectangle-Poincare-Lemma.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
