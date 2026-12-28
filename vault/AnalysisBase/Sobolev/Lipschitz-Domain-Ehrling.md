---
type: "theorem"
title: "Ehrling's inequality and an equivalent norm on a bounded connected Lipschitz domain"
summary: "Below the Sobolev exponent, including q = ∞ when p > n + 1 and p = ∞, ‖u‖_q ≤ ε‖Du‖_p + C_ε‖u‖_1 for every ε > 0; and ‖u‖_{W^{1,p}} ≤ C(‖Du‖_p + ‖u‖_1)."
tags: ["analysis", "sobolev-spaces", "sobolev-inequalities", "lipschitz-domains", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary", "AnalysisBase.Sobolev.exists_enorm_le_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzPoincare"
sources: ["evansPartialDifferentialEquations2010", "GilTru"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded, connected open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $1\le p\le\infty$.

1. If $1\le q\le\infty$ and $\frac1p<\frac1q+\frac1{n+1}$ (so $q< p^*$ when $p< n+1$, and
   $q=\infty$ is allowed exactly when $p>n+1$), then for
   every $\varepsilon>0$ there is $C_\varepsilon<\infty$ with
   $$\|u\|_{L^q(\Omega)}\le\varepsilon\|\nabla u\|_{L^p(\Omega)}+C_\varepsilon\|u\|_{L^1(\Omega)}
   \qquad(u\in W^{1,p}(\Omega)).$$
2. There is $C<\infty$ with
   $\|u\|_{W^{1,p}(\Omega)}\le C\bigl(\|\nabla u\|_{L^p(\Omega)}+\|u\|_{L^1(\Omega)}\bigr)$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

Item 1 absorbs lower-order terms in energy estimates with a small multiple of the gradient, as in
the interpolation inequalities of Ladyzhenskaya and Ural'tseva, Chapter 2. Item 2 lets estimates
for the gradient and the $L^1$ norm control the full Sobolev norm.

## Proof idea

By [[Lipschitz-Domain-Poincare-Sobolev]], $\|u\|_{L^r}\le C(\|\nabla u\|_{L^p}+\|u\|_{L^1})$ for
an exponent $r>q$ allowed there, since $|u_\Omega|\,|\Omega|^{1/r}\le|\Omega|^{1/r-1}\|u\|_{L^1}$, where $u_\Omega$ is the mean of $u$.
Hölder interpolation gives $\|u\|_{L^q}\le\|u\|_{L^1}^{\lambda}\|u\|_{L^r}^{1-\lambda}$ with
$\lambda\in(0,1]$, and Young's inequality splits the product into $\varepsilon$ times the gradient
term plus a constant times $\|u\|_{L^1}$. Item 2 follows from [[Lipschitz-Domain-Poincare-Sobolev]]
with $q=p$, since $|u_\Omega|\,|\Omega|\le\|u\|_{L^1}$. For $q=\infty$ and $p<\infty$ there is
no larger exponent to interpolate with; instead the embedding of $W^{1,p}(\Omega)$ in
$L^\infty(\Omega)$ is compact ([[Lipschitz-Domain-Compact-Embedding-Linfty]]), and
[[Ehrling-Lemma-Compact-Operator]] with $J:L^\infty(\Omega)\to L^1(\Omega)$ gives
$\|u\|_{L^\infty}\le\varepsilon'\|u\|_{W^{1,p}}+C\|u\|_{L^1}$, which item 2 turns into item 1. For
$p=\infty$, lower the exponent to a finite $r>n+1$, using
$\|\nabla u\|_{L^r}\le|\Omega|^{1/r}\|\nabla u\|_{L^\infty}$, and use
$\|\cdot\|_{L^q}\le|\Omega|^{1/q}\|\cdot\|_{L^\infty}$; item 2 at $p=\infty$ comes from the case
$q=\infty$ of [[Lipschitz-Domain-Poincare-Sobolev]].

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.8.1, Theorem 1, p. 290, and Gilbarg and
Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., Theorem 7.26,
p. 171, provide the inequalities this is derived from; neither states item 1 in this form. It is
the interpolation inequality of the kind of Ladyzhenskaya and Ural'tseva, *Linear and Quasilinear
Elliptic Equations* (1968), Chapter 2, which is not among the books in `literature/` and has not
been checked. The strict inequality $q< p^*$ is needed: at $q=p^*$ the inequality with arbitrary
small $\varepsilon$ fails, by concentration of a fixed profile at a point. The norm on
$W^{1,p}(\Omega)$ is TauCeti's, the $L^p$ norm of the pair $(u,\nabla u)$.

This note is a project lemma: neither book in `literature/` prints item 1 or item 2 in this form,
and the Ladyzhenskaya and Ural'tseva reference has not been checked. Both endpoints are included:
$p=\infty$, and $q=\infty$ when $p>n+1$. At $q=\infty$ the strict condition is needed too: for
$p=n+1\ge2$, $W^{1,p}(\Omega)\not\subseteq L^\infty(\Omega)$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzPoincare`

**Lean:** `AnalysisBase.Sobolev.exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`

```lean
AnalysisBase.Sobolev.exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hc : IsConnected ↑Ω) (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p q : ENNReal}
  [Fact (1 ≤ p)] (hq1 : 1 ≤ q) (hpq : p⁻¹ < q⁻¹ + (↑(n + 1))⁻¹) {ε : ENNReal} (hε : 0 < ε) :
  ∃ C,
    C ≠ ⊤ ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
        MeasureTheory.eLpNorm (↑↑(TauCeti.W1p.value u)) q (MeasureTheory.volume.restrict ↑Ω) ≤
          ε * ‖TauCeti.W1p.gradient u‖ₑ +
            C * MeasureTheory.eLpNorm (↑↑(TauCeti.W1p.value u)) 1 (MeasureTheory.volume.restrict ↑Ω)
```

**Proof record:** [[Lipschitz-Domain-Ehrling.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
