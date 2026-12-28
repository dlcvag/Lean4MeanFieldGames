---
type: "theorem"
title: "Cube-to-torus transfer preserves extended $L^p$ norms"
summary: "Transferring a function from $[0, 1)^d$ to $\\mathbb{T}^d$ preserves its extended $L^p$ seminorm for every $p \\in [0, \\infty]$."
tags: ["analysis", "domains", "torus", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.cubeToTorus_eLpNorm"]
challenge: "Challenges.AnalysisBase.Domains.CubeTorus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $E$ be a normed abelian group, let $f : \mathbb{R}^d \to E$, and let $p \in [0, \infty]$. Then the extended $L^p$ seminorm of the [[Cube-To-Torus-Transfer|cube-to-torus transfer]] of $f$ with respect to [[Torus-Measure|normalized Haar measure]] on $\mathbb{T}^d$ equals the extended $L^p$ seminorm of $f$ with respect to Lebesgue measure restricted to $[0, 1)^d$:
$$
\Vert \operatorname{cubeToTorus}(f) \Vert_{L^p(\mathbb{T}^d)} = \Vert f \Vert_{L^p([0, 1)^d)}.
$$

Convention. The seminorm is Mathlib's extended seminorm (eLpNorm), with values in $[0,\infty]$. It is first defined by cases on measurability: if $f$ is not almost everywhere strongly measurable for the measure, then its value is $\infty$ for every $p$. If $f$ is almost everywhere strongly measurable, then for $0 \lt p \lt \infty$ it is $(\int \lVert f\rVert^p)^{1/p}$, for $p=\infty$ it is the essential supremum, and for $p=0$ it is $0$ (not the measure of the support of $f$). So for measurable $f$ at $p=0$ the identity reads $0=0$, and for a non-measurable $f$ both sides are $\infty$ at every $p$. For example $f\equiv1$ has $\Vert f\Vert_{L^0}=0$ on both sides while its norm is $1$ for every $p>0$. The Lean statement has no measurability hypothesis, and the identity holds in every case because the transfer preserves almost everywhere strong measurability in both directions.

## Why it matters

Allows $L^p$ norm bounds proved on the unit cube $[0, 1)^d$ to be transported verbatim to $\mathbb{T}^d$ for all exponents $0 \le p \le \infty$, without periodicity or measurability hypotheses.

## Proof idea

Lebesgue measure restricted to $[0, 1)^d$ equals Lebesgue measure restricted to $(0, 1]^d$, so the coordinate torus section is a measure-preserving measurable embedding from `torusMeasure d` to `volume.restrict ([0, 1)^d)`, and `MeasurableEmbedding.eLpNorm_map_measure` gives the equality.

## Fidelity

Project bridge theorem for the library's torus model (`AnalysisBase.Domains.CubeTorus`). `cubeToTorus` is in `AnalysisBase.Spec.Domains.CubeTorus`, and the theorem is a target of `Challenges.AnalysisBase.Domains.CubeTorus`, with the same signature.

Vacuity check: holds for all $d \in \mathbb{N}$ (including $d = 0$) and all $p \in [0, \infty]$; both sides are genuine `eLpNorm` values on probability measures.

**Convention at $p=0$.** In Mathlib `eLpNorm f 0 μ = 0` only for $f$ almost everywhere strongly measurable (otherwise it is $\infty$, as at every exponent), so for measurable $f$ the case $p=0$ of the statement is the trivial $0=0$; it does not say that the measure of the support of $f$ is preserved (the "$L^0$ quasi-norm" of the literature). The content is in $0<p\le\infty$, where for measurable $f$ the value is the usual power integral or essential supremum. The note is a project lemma with no printed source: the citation of Brezis is background only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CubeTorus`

**Lean:** `AnalysisBase.Domains.cubeToTorus_eLpNorm`, in `AnalysisBase.Domains.CubeTorus`

```lean
AnalysisBase.Domains.cubeToTorus_eLpNorm.{u_1} {d : ℕ} {E : Type u_1} [NormedAddCommGroup E]
  (f : (Fin d → ℝ) → E) (p : ENNReal) :
  MeasureTheory.eLpNorm (AnalysisBase.Domains.cubeToTorus f) p
      (AnalysisBase.Domains.torusMeasure d) =
    MeasureTheory.eLpNorm f p (MeasureTheory.volume.restrict (Set.univ.pi fun x => Set.Ico 0 1))
```

**Proof record:** [[Cube-Torus-Extended-Lp-Norm.proof]]

## Lean dependencies

- [[Cube-To-Torus-Transfer]]
- [[Torus-Measure]]
<!-- generated:end -->
