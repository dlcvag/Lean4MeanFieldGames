---
type: "theorem"
title: "Powers of $L^p$ norms as integrals"
summary: "For 0 < r < ∞, ‖f‖_{L^r}^r = ∫‖f‖^r, and a measurable f with ‖f‖^r integrable lies in L^r."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.eLpNorm_real_eq_integral_rpow", "AnalysisBase.Lp.lp_norm_rpow_eq_integral", "AnalysisBase.Lp.memLp_of_norm_rpow_integrable"]
challenge: "Challenges.AnalysisBase.Lp.NormRpowIntegral"
task: "LP-NORM-RPOW-INTEGRAL"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, $E$ a normed group, and $r$ real; the exponent is $\operatorname{ofReal} r \in [0,\infty]$.

1. If $r > 0$ and $f \in L^r(\mu; E)$, then $\|f\|_{L^r} = \bigl(\int \|f\|^r\,d\mu\bigr)^{1/r}$, with the left side the real value of the $L^r$ seminorm.
2. If $r > 0$ and $f$ is an element of $L^r(\mu; E)$, with $\|f\|$ the real value of its $L^r$ seminorm, then $\|f\|^r = \int \|f(a)\|^r\,d\mu(a)$.
3. If $r > 0$, $f$ is a.e. strongly measurable and $a \mapsto \|f(a)\|^r$ is integrable, then $f \in L^r(\mu; E)$.

## Why it matters

These are the forms in which energy estimates use $L^p$ norms: integrals of powers rather than extended-real seminorms. Private copies exist in `AnalysisBase.Sobolev.TorusRegularizerIsotropic` (real-valued, $p > 1$) and `AnalysisBase.Sobolev.BoxPoincare`; these statements cover vector values.

## Proof idea

Write `eLpNorm` as $\bigl(\int^- \|f\|_e^r\bigr)^{1/r}$ (`eLpNorm_eq_lintegral_rpow_enorm_toReal`), convert the lower integral of a nonnegative function into a Bochner integral (`integral_eq_lintegral_of_nonneg_ae`), and commute `toReal` with the power. For 3, the lower integral of $\|f\|_e^r$ is that of $\bigl|\|f\|^r\bigr|$, which is finite by integrability.

## Fidelity

The exponent is written $\operatorname{ofReal} r$, so $r = \infty$ is excluded by construction. In 1 the integral is a Bochner integral of a nonnegative function, which would be $0$ if it were not integrable; that cannot happen because $f \in L^r$ (`MeasureTheory.MemLp.integrable_norm_rpow`). All three items cover every finite exponent $r > 0$: for $0 < r < 1$, $L^r$ is not a normed space, but Mathlib's `Lp` still carries the norm $\|f\| = \|f\|_{L^r}$ used in 2. Items 1 and 3 wrap `eLpNorm_eq_lintegral_rpow_enorm_toReal` and `integral_eq_lintegral_of_nonneg_ae`; item 3 is the direction of `MeasureTheory.integrable_norm_rpow_iff` that is awkward to reach with `ofReal r`. No printed source states these results in this form: they are project lemmas (section 7 of `plan.md`), standard facts of $L^p$ theory. The Lean proofs were adapted from an unpublished formalization, which is not cited as a source for the statements.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NormRpowIntegral`

**Lean:** `AnalysisBase.Lp.eLpNorm_real_eq_integral_rpow`, in `AnalysisBase.Lp.NormRpowIntegral`

```lean
AnalysisBase.Lp.eLpNorm_real_eq_integral_rpow.{u_1, u_2} {α : Type u_1} {E : Type u_2}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] {f : α → E} {r : ℝ}
  (hr : 0 < r) (hf : MeasureTheory.MemLp f (ENNReal.ofReal r) μ) :
  (MeasureTheory.eLpNorm f (ENNReal.ofReal r) μ).toReal = (∫ (a : α), ‖f a‖ ^ r ∂μ) ^ (1 / r)
```

**Proof record:** [[Lp-Norm-Rpow-Integral.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
