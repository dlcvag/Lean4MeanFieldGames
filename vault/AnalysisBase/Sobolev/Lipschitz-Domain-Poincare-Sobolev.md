---
type: "theorem"
title: "Poincaré–Sobolev inequalities on a bounded connected Lipschitz domain"
summary: "On a bounded connected Lipschitz domain, ‖u − u_Ω‖_q ≤ C‖Du‖_p, and ‖u‖_q ≤ C‖Du‖_p when u vanishes on a fixed fraction of Ω, for 1 ≤ p ≤ ∞ and 1 ≤ q < ∞ with 1/p ≤ 1/q + 1/(n+1), and for q = ∞ when p > n + 1 or n = 0."
tags: ["analysis", "sobolev-spaces", "sobolev-inequalities", "lipschitz-domains", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary", "AnalysisBase.Sobolev.exists_eLpNorm_le_of_measure_zero_set_of_hasLipschitzBoundary", "AnalysisBase.Sobolev.exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary", "AnalysisBase.Sobolev.exists_eLpNorm_top_le_of_measure_zero_set_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzPoincare"
task: "LIPSCHITZ-POINCARE-SOBOLEV"
sources: ["evansPartialDifferentialEquations2010", "GilTru"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded, connected open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and $1\le p\le\infty$. Let $q$ be either finite with $1\le q$ and
$\frac1p\le\frac1q+\frac1{n+1}$ (so $q\le p^*$ if $p< n+1$, and $q$ is any finite exponent if
$p\ge n+1$), or $q=\infty$ with $p>n+1$, or $q=\infty$ with $n=0$ and any $p$.

1. There is $C<\infty$ with
   $\|u-u_\Omega\|_{L^q(\Omega)}\le C\,\|\nabla u\|_{L^p(\Omega)}$ for every
   $u\in W^{1,p}(\Omega)$, where $u_\Omega=|\Omega|^{-1}\int_\Omega u$ is the mean of $u$.
2. For each $\theta>0$ there is $C<\infty$ with $\|u\|_{L^q(\Omega)}\le C\,\|\nabla u\|_{L^p(\Omega)}$
   for every $u\in W^{1,p}(\Omega)$ such that $|\{x\in\Omega:u(x)=0\}|\ge\theta|\Omega|$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

These inequalities replace the Sobolev inequality for $W^{1,p}_0$ when there is no boundary
condition. Item 2 is the form used in De Giorgi's method for functions without boundary values:
for large $k$ the truncation $(u-k)^+$ vanishes on at least half of $\Omega$.

## Proof idea

Item 1 with $q=p$ is Evans's contradiction argument: if it failed, there would be
$v_k$ with mean $0$, $\|v_k\|_{L^p}=1$ and $\|\nabla v_k\|_{L^p}\to0$; by
[[Lipschitz-Domain-Rellich]] a subsequence converges in $L^p$, the gradients tend to $0$, so it is
Cauchy in $W^{1,p}(\Omega)$ and has a limit $v$ with mean $0$, norm $1$ and $\nabla v=0$; then $v$
is constant on the connected set $\Omega$, hence $0$, a contradiction. For general $q$, apply
[[Lipschitz-Domain-Sobolev-Embedding]] to $u-u_\Omega$ at an exponent $r\le p$ with $r< n+1$ and
$q\le r^*$; in dimension one, where no such $r$ exists, the bound
$\|\varphi\|_{L^\infty}\le\|\varphi'\|_{L^1}$ for test functions on the line replaces it. For
$q=\infty$, apply the bound $\|v\|_{L^\infty}\le C\|v\|_{W^{1,p}}$ of [[Lipschitz-Domain-Morrey]]
to $v=u-u_\Omega$ and use the case $q=p$. For $p=\infty$, lower the exponent to a finite
$r>n+1$, since $\|\nabla u\|_{L^r}\le|\Omega|^{1/r}\|\nabla u\|_{L^\infty}$, and use
$\|\cdot\|_{L^q}\le|\Omega|^{1/q}\|\cdot\|_{L^\infty}$. Item 2
follows from item 1: on the set $Z$ where $u=0$, $|u_\Omega|=|u-u_\Omega|$, so
$|u_\Omega|^q\,\theta|\Omega|\le\|u-u_\Omega\|_{L^q}^q$, and
$\|u\|_{L^q}\le\|u-u_\Omega\|_{L^q}+|u_\Omega|\,|\Omega|^{1/q}$; for $q=\infty$,
$|u_\Omega|\le\|u-u_\Omega\|_{L^\infty}$ because $Z$ has positive measure.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.8.1, Theorem 1, p. 290, proves item 1 for
$q=p$ on bounded connected domains with $C^1$ boundary, by the argument above; the boundary is
Lipschitz here and $q$ ranges up to the Sobolev exponent. Gilbarg and Trudinger, *Elliptic Partial
Differential Equations of Second Order*, 2nd ed., Theorem 7.26, p. 171, give the embeddings of
$W^{1,p}$ on $C^{0,1}$ domains that the extension to $q\ne p$ uses. Item 2 is not stated in either
book in this form; it is the version used by Ladyzhenskaya and Ural'tseva, *Linear and Quasilinear
Elliptic Equations* (1968), Chapter 2, which is not among the books in `literature/` and has not
been checked. The constants depend on $\Omega$, $p$, $q$ and, in item 2, $\theta$. Connectedness is
needed in item 1: on two disjoint balls, a function equal to different constants on each violates
it. Evans's theorem includes $p=\infty$, and so does this note. The endpoint $q=\infty$ is stated
separately, for $p>n+1$ and in dimension one, because the condition
$\frac1p\le\frac1q+\frac1{n+1}$ with $q=\infty$ would admit $p=n+1\ge2$, where the inequality
fails ($W^{1,n+1}\not\subseteq L^\infty$ for $n\ge1$).

This note is a project lemma: neither book in `literature/` prints item 2, or item 1 for $q\ne p$ on
Lipschitz domains, in this form, and the Ladyzhenskaya and Ural'tseva reference has not been
checked.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzPoincare`

**Lean:** `AnalysisBase.Sobolev.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`

```lean
AnalysisBase.Sobolev.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hc : IsConnected ↑Ω) (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p q : ENNReal}
  [Fact (1 ≤ p)] (hq1 : 1 ≤ q) (hq : q ≠ ⊤) (hpq : p⁻¹ ≤ q⁻¹ + (↑(n + 1))⁻¹) :
  ∃ C,
    C ≠ ⊤ ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)),
        MeasureTheory.eLpNorm
            (fun x =>
              ↑↑(TauCeti.W1p.value u) x -
                ⨍ (y : AnalysisBase.Domains.Ambient (n + 1)) in ↑Ω, ↑↑(TauCeti.W1p.value u) y)
            q (MeasureTheory.volume.restrict ↑Ω) ≤
          C * ‖TauCeti.W1p.gradient u‖ₑ
```

**Proof record:** [[Lipschitz-Domain-Poincare-Sobolev.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
