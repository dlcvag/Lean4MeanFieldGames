---
type: "theorem"
title: "Regularity of partial primitives on a rectangle"
summary: "For g in C¹ of a non-degenerate closed rectangle, the partial primitive (t, x) ↦ ∫_c^x g(t, y) dy is C¹ with derivatives g and ∫_c^x ∂_t g, and is C² when ∫_c^x ∂_t g is C¹; likewise for the primitive in the first variable."
tags: ["analysis", "calculus", "rectangle", "parametric-integrals"]
aliases: []
lean: ["AnalysisBase.Domains.rect_c1_integral_snd", "AnalysisBase.Domains.rect_c2_integral_snd", "AnalysisBase.Domains.rect_c1_integral_fst", "AnalysisBase.Domains.rect_c2_integral_fst"]
challenge: "Challenges.AnalysisBase.Domains.RectangleCalculus"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $R = [a, b] \times [c, d]$ and $g \in C^1(R)$, with partial derivatives $\partial_t g$, $\partial_x g$ within $R$ ([[Rectangle-C1-Partial-Derivatives]]).

1. (Primitive in the second variable.) $\Phi(t, x) = \int_c^x g(t, y)\,dy$ is in $C^1(R)$, and for every $(t, x) \in R$: $y \mapsto g(t, y)$ and $y \mapsto \partial_t g(t, y)$ are integrable on $[c, x]$, $\partial_x \Phi(t, x) = g(t, x)$ and $\partial_t \Phi(t, x) = \int_c^x \partial_t g(t, y)\,dy$, derivatives taken within $R$.
2. If moreover $(t, x) \mapsto \int_c^x \partial_t g(t, y)\,dy$ is in $C^1(R)$, then $\Phi \in C^2(R)$.
3. (Primitive in the first variable.) $\Psi(t, x) = \int_a^t g(s, x)\,ds$ is in $C^1(R)$, with $\partial_t \Psi = g$ and $\partial_x \Psi(t, x) = \int_a^t \partial_x g(s, x)\,ds$ and the corresponding integrability; and $\Psi \in C^2(R)$ if $(t, x) \mapsto \int_a^t \partial_x g(s, x)\,ds$ is in $C^1(R)$.

## Why it matters

The converse direction of the Linking Lemma of the paper constructs a potential from a density by integrating in $x$, $\varphi(t, x) = \int_0^x m(t, y)\,dy + \ldots$, and needs its regularity and derivatives; see [[Rectangle-Potential]].

## Proof idea

Differentiation under the integral sign on the compact rectangle: $g$ and $\partial_t g$ are continuous on $R$, hence bounded and uniformly continuous, so $\partial_t \Phi$ exists within $R$ and is continuous, and $\partial_x \Phi = g$ by the fundamental theorem of calculus. Continuity of both partials gives $\Phi \in C^1(R)$ ([[Rectangle-C2-Partial-Derivatives]], first-order analogue). Item 2 is [[Rectangle-C2-Partial-Derivatives]], item 3: $\partial_x \Phi = g$ and $\partial_t \Phi$ are $C^1$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Lemma 2.4 (`Linking Lemma`), `main.tex` lines 502–503, 514–517, 535–551.
2. Differences from the paper:
   - The paper uses these facts without statement, on $[0, T] \times [0, 1]$. The Lean takes any rectangle with $a < b$, $c < d$ and the base points $c$ (respectively $a$).
   - The $C^2$ statements take the regularity of the primitive of $\partial_t g$ (respectively $\partial_x g$) as a hypothesis rather than deriving it from a $C^2$ hypothesis on $g$; this is the form in which it is used, where the paper's equations supply that regularity.
   - All integrals are interval integrals with integrability recorded, so no junk value enters.
3. Vacuity check: $g(t, x) = t$ on $[0, 1]^2$ gives $\Phi = tx$, with $\partial_x \Phi = t = g$ and $\partial_t \Phi = x = \int_0^x 1$; the hypothesis of item 2 holds ($\int_0^x 1 = x$ is $C^1$).
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved (wording under review)
**Evidence:** proof checked. **Origin:** local. **Review:** pending.

**Challenge:** `Challenges.AnalysisBase.Domains.RectangleCalculus`

**Lean:** `AnalysisBase.Domains.rect_c1_integral_snd`, in `AnalysisBase.Domains.RectangleCalculus`

```lean
AnalysisBase.Domains.rect_c1_integral_snd {a b c d : ℝ} (hab : a < b) (hcd : c < d) {g : ℝ × ℝ → ℝ}
  (hg : ContDiffOn ℝ 1 g (Set.Icc a b ×ˢ Set.Icc c d)) :
  ContDiffOn ℝ 1 (fun z => ∫ (y : ℝ) in c..z.2, g (z.1, y)) (Set.Icc a b ×ˢ Set.Icc c d) ∧
    ∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d,
      IntervalIntegrable (fun y => g (z.1, y)) MeasureTheory.volume c z.2 ∧
        IntervalIntegrable
            (fun y => (fderivWithin ℝ g (Set.Icc a b ×ˢ Set.Icc c d) (z.1, y)) (1, 0))
            MeasureTheory.volume c z.2 ∧
          (fderivWithin ℝ (fun w => ∫ (y : ℝ) in c..w.2, g (w.1, y)) (Set.Icc a b ×ˢ Set.Icc c d) z)
                (0, 1) =
              g z ∧
            (fderivWithin ℝ (fun w => ∫ (y : ℝ) in c..w.2, g (w.1, y)) (Set.Icc a b ×ˢ Set.Icc c d)
                  z)
                (1, 0) =
              ∫ (y : ℝ) in c..z.2, (fderivWithin ℝ g (Set.Icc a b ×ˢ Set.Icc c d) (z.1, y)) (1, 0)
```

**Proof record:** [[Rectangle-Parametric-Integrals.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
