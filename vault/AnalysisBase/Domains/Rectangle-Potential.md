---
type: "theorem"
title: "The explicit potential of a closed C¹ vector field on a rectangle"
summary: "If P, Q are C¹ on a non-degenerate closed rectangle with ∂_t P = ∂_x Q inside, then φ(t, x) = ∫_c^x P(t, y) dy + ∫_a^t Q(s, c) ds is C² on the closed rectangle, vanishes at (a, c), and has ∂_x φ = P and ∂_t φ = Q."
tags: ["analysis", "calculus", "rectangle", "poincare-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.rect_potential_c1_and_partials", "AnalysisBase.Domains.rect_potential_contDiffOn_two"]
challenge: "Challenges.AnalysisBase.Domains.RectanglePotential"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $R = [a, b] \times [c, d]$, and let $P, Q \in C^1(R)$ with
$$\partial_t P = \partial_x Q \quad\text{on } (a, b) \times (c, d),$$
partial derivatives taken within $R$ ([[Rectangle-C1-Partial-Derivatives]]). Put
$$\varphi(t, x) = \int_c^x P(t, y)\,dy + \int_a^t Q(s, c)\,ds.$$
Then

1. $\varphi \in C^1(R)$, $\varphi(a, c) = 0$, and for every $(t, x) \in R$ the two integrands are integrable on their intervals, $\partial_x \varphi(t, x) = P(t, x)$ and $\partial_t \varphi(t, x) = Q(t, x)$;
2. $\varphi \in C^2(R)$.

## Why it matters

In the Linking Lemma of the paper, a solution $(u, m)$ of the ranking MFP gives a divergence-free field $(m, -m D_pH(x, u_x))$, and a potential $\varphi$ with $\varphi_x = m$, $\varphi_t = m D_pH(x, u_x)$, $\varphi(0, 0) = 0$; this is the construction, with $P = m$ and $Q = m D_pH(x, u_x)$. Its uniqueness is [[Rectangle-Poincare-Lemma]].

## Proof idea

By [[Rectangle-Parametric-Integrals]], $\int_c^x P(t, y)\,dy$ is $C^1$ with $\partial_x = P$ and $\partial_t = \int_c^x \partial_t P(t, y)\,dy$. The compatibility condition and [[Rectangle-Slice-FTC]] (extended from the interior to $R$ by continuity) turn the latter into $Q(t, x) - Q(t, c)$, and the second integral contributes $Q(t, c)$. Then $\partial_x \varphi = P$ and $\partial_t \varphi = Q$ are $C^1$, so $\varphi \in C^2(R)$ by [[Rectangle-C2-Partial-Derivatives]].

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 2.4 (`Linking Lemma`), display `potential function`, `main.tex` lines 574–586.
2. Differences from the paper:
   - The paper invokes the Poincaré lemma on the simply connected open set $\Omega$ for the field $(m, -mD_pH)$ and asserts $\varphi \in C^2(\bar\Omega)$ from the regularity of $u$, $m$ and $H$. The Lean gives the explicit potential on the closed rectangle for any $C^1$ pair $(P, Q)$ satisfying $\partial_t P = \partial_x Q$ in the interior, which is the paper's divergence condition $m_t - (mD_pH)_x = 0$ with $P = m$, $Q = mD_pH$.
   - The paper's $\varphi$ is defined on the open $\Omega$ yet normalized at the corner $(0, 0) \notin \Omega$; the Lean's $\varphi$ is defined and $C^2$ on the closed rectangle, so $\varphi(a, c) = 0$ makes sense.
   - Any rectangle with $a < b$, $c < d$ instead of $[0, T] \times [0, 1]$.
3. Vacuity check: $P = 1$, $Q = 0$ on $[0, 1]^2$ satisfy the hypotheses and give $\varphi(t, x) = x$. Integrability of the integrands is part of the conclusion, and derivatives within $R$ are unique because $a < b$, $c < d$.
4. Misprints: none; the normalization at a point outside $\Omega$ is an imprecision, not a misprint.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectanglePotential`

**Lean:** `AnalysisBase.Domains.rect_potential_c1_and_partials`, in `AnalysisBase.Domains.RectanglePotential`

```lean
AnalysisBase.Domains.rect_potential_c1_and_partials {a b c d : ℝ} (hab : a < b) (hcd : c < d)
  {P Q : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (Set.Icc a b ×ˢ Set.Icc c d))
  (hQ : ContDiffOn ℝ 1 Q (Set.Icc a b ×ˢ Set.Icc c d))
  (hcompat :
    ∀ z ∈ Set.Ioo a b ×ˢ Set.Ioo c d,
      (fderivWithin ℝ P (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0) =
        (fderivWithin ℝ Q (Set.Icc a b ×ˢ Set.Icc c d) z) (0, 1)) :
  ContDiffOn ℝ 1 (fun z => (∫ (y : ℝ) in c..z.2, P (z.1, y)) + ∫ (s : ℝ) in a..z.1, Q (s, c))
      (Set.Icc a b ×ˢ Set.Icc c d) ∧
    (∫ (y : ℝ) in c..c, P (a, y)) + ∫ (s : ℝ) in a..a, Q (s, c) = 0 ∧
      ∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d,
        IntervalIntegrable (fun y => P (z.1, y)) MeasureTheory.volume c z.2 ∧
          IntervalIntegrable (fun s => Q (s, c)) MeasureTheory.volume a z.1 ∧
            (fderivWithin ℝ
                    (fun w => (∫ (y : ℝ) in c..w.2, P (w.1, y)) + ∫ (s : ℝ) in a..w.1, Q (s, c))
                    (Set.Icc a b ×ˢ Set.Icc c d) z)
                  (0, 1) =
                P z ∧
              (fderivWithin ℝ
                    (fun w => (∫ (y : ℝ) in c..w.2, P (w.1, y)) + ∫ (s : ℝ) in a..w.1, Q (s, c))
                    (Set.Icc a b ×ˢ Set.Icc c d) z)
                  (1, 0) =
                Q z
```

**Proof record:** [[Rectangle-Potential.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
