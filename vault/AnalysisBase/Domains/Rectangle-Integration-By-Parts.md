---
type: "theorem"
title: "Integration by parts on a closed rectangle"
summary: "On a non-degenerate rectangle [a, b] × [c, d], a continuous flux G whose interior derivative in one variable is integrable, or a C¹ function, integrates by parts against a C¹ function g, with the boundary term on the two opposite sides; all integrals involved exist."
tags: ["analysis", "integration-by-parts", "rectangle"]
aliases: []
lean: ["AnalysisBase.Domains.rect_ibp_weak_fst", "AnalysisBase.Domains.rect_ibp_weak_snd", "AnalysisBase.Domains.rect_ibp_fst", "AnalysisBase.Domains.rect_ibp_snd"]
challenge: "Challenges.AnalysisBase.Domains.RectangleParts"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $R = [a, b] \times [c, d]$ and $\Omega = (a, b) \times (c, d)$, with Lebesgue measure. Let $g \in C^1(R)$, that is, continuously differentiable on the closed rectangle, and write $\partial_t g$, $\partial_x g$ for its partial derivatives within $R$ (one-sided at the boundary).

1. (Weak flux, first variable.) Let $G$ be continuous on $R$, and $G'$ integrable on $\Omega$ with $s \mapsto G(s, x)$ having derivative $G'(t, x)$ at $t$ for every $(t, x) \in \Omega$. Then $G'g$ and $G\,\partial_t g$ are integrable on $\Omega$, $x \mapsto G(b, x)g(b, x) - G(a, x)g(a, x)$ is integrable on $[c, d]$, and
$$\int_\Omega G' g = -\int_\Omega G\,\partial_t g + \int_c^d \bigl(G(b, x)g(b, x) - G(a, x)g(a, x)\bigr)\,dx.$$
2. (Weak flux, second variable.) The same with the roles of the variables exchanged: if $y \mapsto G(t, y)$ has derivative $G'(t, x)$ at $x$ for $(t, x) \in \Omega$, then
$$\int_\Omega G' g = -\int_\Omega G\,\partial_x g + \int_a^b \bigl(G(t, d)g(t, d) - G(t, c)g(t, c)\bigr)\,dt,$$
with the same integrability conclusions.
3. ($C^1$ case.) If $f, g \in C^1(R)$, then 1 and 2 hold with $G = f$ and $G' = \partial_t f$, respectively $\partial_x f$.

## Why it matters

These are the integrations by parts in the uniqueness proof of Theorem 1.2 of the paper, where the PDE gives only the derivatives $(F_j)_t$ and $(F_m)_x$ of the fluxes, not joint $C^1$ regularity: that is why the weak-flux forms take one interior partial derivative and its integrability. The zero-boundary forms are [[Rectangle-Integration-By-Parts-Zero-Boundary]].

## Proof idea

Split $\Omega$ as a product (Fubini). On each interior line, apply the one-variable integration by parts for $G(\cdot, x)$ and $g(\cdot, x)$ on $[a, b]$, which needs $G(\cdot, x)$ continuous on $[a, b]$, differentiable on $(a, b)$ with integrable derivative, and $g(\cdot, x) \in C^1[a, b]$; the within-rectangle derivative of $g$ restricts to the derivative of the slice. Integrate the identity in $x$; the boundary term is continuous in $x$, hence integrable. The $C^1$ case takes $G' = \partial_t f$, which is continuous on the compact $R$, hence integrable.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), proof of Theorem 1.2 (`uniq. assoc. prob.`), `main.tex` lines 633–637 ("after integration by parts").
2. Differences from the paper:
   - The paper works on $\Omega = (0, T) \times (0, 1)$; the Lean on any rectangle with $a < b$, $c < d$. Strict inequalities are needed: otherwise $\Omega$ is empty and the within-rectangle derivatives are not unique.
   - The paper does not state an integration by parts formula; it uses it. The Lean adds the boundary terms explicitly and records the integrability of every integrand, so that no integral is Mathlib's junk value $0$.
   - Partial derivatives of $g$ are taken within the closed rectangle (`fderivWithin`), which on $R$ with $a < b$, $c < d$ are the one-sided derivatives at the boundary and the ordinary ones inside. Integrals are over the open rectangle, which has the same measure as $R$.
   - The weak-flux form is more general than what the paper needs for $C^1$ solutions; the paper's $F_j^i$, $F_m^i$ are continuous and have the needed interior derivatives by the PDE.
3. Vacuity check: with $G = f = g = 1$ everything is trivial; with $f(t, x) = t$, $g = 1$ on $[0, 1]^2$ item 3 reads $1 = 0 + 1$. The hypotheses are satisfiable and the conclusions include integrability of every integrand.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleParts`

**Lean:** `AnalysisBase.Domains.rect_ibp_weak_fst`, in `AnalysisBase.Domains.RectangleParts`

```lean
AnalysisBase.Domains.rect_ibp_weak_fst {a b c d : ℝ} (hab : a < b) (hcd : c < d)
  {G G' g : ℝ × ℝ → ℝ} (hG : ContinuousOn G (Set.Icc a b ×ˢ Set.Icc c d))
  (hG_deriv : ∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Ioo c d, HasDerivAt (fun s => G (s, x)) (G' (t, x)) t)
  (hG'_int : MeasureTheory.IntegrableOn G' (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hg : ContDiffOn ℝ 1 g (Set.Icc a b ×ˢ Set.Icc c d)) :
  MeasureTheory.IntegrableOn (fun z => G' z * g z) (Set.Ioo a b ×ˢ Set.Ioo c d)
      MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn
        (fun z => G z * (fderivWithin ℝ g (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0))
        (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
      IntervalIntegrable (fun x => G (b, x) * g (b, x) - G (a, x) * g (a, x)) MeasureTheory.volume c
          d ∧
        ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, G' z * g z =
          (-∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                G z * (fderivWithin ℝ g (Set.Icc a b ×ˢ Set.Icc c d) z) (1, 0)) +
            ∫ (x : ℝ) in c..d, G (b, x) * g (b, x) - G (a, x) * g (a, x)
```

**Proof record:** [[Rectangle-Integration-By-Parts.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
