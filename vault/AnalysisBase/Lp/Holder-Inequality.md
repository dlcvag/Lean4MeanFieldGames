---
type: "theorem"
title: "Hölder's inequality"
summary: "On a subset of Euclidean space, the norm of a product is bounded by the product of the norms."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.eLpNorm_smul_le_mul_eLpNorm_on"]
challenge: "Challenges.AnalysisBase.Lp.Holder"
task: "LP-HOLDER"
restates_mathlib: "MeasureTheory.eLpNorm_smul_le_mul_eLpNorm"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega \subseteq \mathbb{R}^d$, with Lebesgue measure restricted to $\Omega$, and let $E$ be a real normed space. Let $1 \le r \le \infty$ and $p, q \in [0, \infty]$ satisfy $\frac{1}{p} + \frac{1}{q} = \frac{1}{r}$, with the conventions $\frac{1}{0} = \infty$ and $\frac{1}{\infty} = 0$. This forces $p, q \ge 1$.

For an almost everywhere strongly measurable function $g$ on $\Omega$ and $1 \le s \le \infty$, write $\Vert g \Vert_{L^s(\Omega)} \in [0, \infty]$ for $\left(\int_\Omega \Vert g \Vert^s \, dx\right)^{1/s}$ if $s < \infty$, and for the essential supremum of $\Vert g \Vert$ on $\Omega$ if $s = \infty$.

If $\varphi : \mathbb{R}^d \to \mathbb{R}$ and $f : \mathbb{R}^d \to E$ are almost everywhere strongly measurable on $\Omega$, then, with the convention $0 \cdot \infty = 0$,
$$
\Vert \varphi f \Vert_{L^r(\Omega)} \le \Vert \varphi \Vert_{L^p(\Omega)} \, \Vert f \Vert_{L^q(\Omega)}.
$$
No integrability hypothesis is needed.

## Why it matters

It bounds products in energy estimates, and pairs a density space with its dual in weak formulations.

## Proof idea

This is Mathlib's Hölder inequality, specialized to Lebesgue measure on $\Omega$ and real scalars.

## Fidelity

This restates `MeasureTheory.eLpNorm_smul_le_mul_eLpNorm` in the project's concrete setting, for scalars in $\mathbb{R}$, rather than Mathlib's normed ring acting on a group. That's narrower than Mathlib, as intended. The exponent relation is stated directly rather than through `HolderTriple`. The hypothesis $1 \le r$ isn't used by the proof. It's there to fix the range this result is for.

$\Omega$ is any subset, with no measurability assumption, using Mathlib's restriction of Lebesgue measure. Functions are defined on all of $\mathbb{R}^d$, and only their behaviour on $\Omega$ matters. The product is the pointwise action of a real number on a vector.

Brezis (2011), Theorem 4.6 and Remark 2, printed pp. 92–93, cover scalar Hölder, including general output exponents in the Banach range, as checked by the Codex audit. This formulation additionally permits vector values and extended-valued norms, without assuming membership in the corresponding $L^p$ spaces.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.6, p. 92] variant: the book proves $\Vert fg\Vert_1 \le \Vert f\Vert_p \Vert g\Vert_{p'}$ for $f \in L^p$, $g \in L^{p'}$; ours has any output exponent $r$ with $1/p + 1/q = 1/r$, vector values in a normed space, extended-valued norms in $[0, \infty]$, and no membership hypotheses. The book works on an arbitrary sigma-finite measure space; ours fixes Lebesgue measure restricted to an arbitrary (not necessarily measurable) subset of R^d. These changes go in opposite directions. Anchor: "Hölder's inequality".
- [@brezisFunctionalAnalysisSobolev2010, Remark 2, p. 93] variant: the book extends Hölder to $\sum 1/p_i = 1/p \le 1$ with $f_i \in L^{p_i}$; ours is the two-factor case with real scalar times vector, no integrability assumption, and norms valued in $[0, \infty]$. The book works on an arbitrary sigma-finite measure space; ours fixes Lebesgue measure restricted to an arbitrary (not necessarily measurable) subset of R^d. These changes go in opposite directions. Anchor: "extension of Hölder's inequality".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Holder`

**Lean:** `AnalysisBase.Lp.eLpNorm_smul_le_mul_eLpNorm_on`, in `AnalysisBase.Lp.Holder`

```lean
AnalysisBase.Lp.eLpNorm_smul_le_mul_eLpNorm_on.{u_1} {d : ℕ} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Ω : Set (EuclideanSpace ℝ (Fin d))} {p q r : ENNReal} (_hr : 1 ≤ r)
  (h : p⁻¹ + q⁻¹ = r⁻¹) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → E}
  (hφ : MeasureTheory.AEStronglyMeasurable φ (MeasureTheory.volume.restrict Ω))
  (hf : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict Ω)) :
  MeasureTheory.eLpNorm (fun x => φ x • f x) r (MeasureTheory.volume.restrict Ω) ≤
    MeasureTheory.eLpNorm φ p (MeasureTheory.volume.restrict Ω) *
      MeasureTheory.eLpNorm f q (MeasureTheory.volume.restrict Ω)
```

**Proof record:** [[Holder-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
