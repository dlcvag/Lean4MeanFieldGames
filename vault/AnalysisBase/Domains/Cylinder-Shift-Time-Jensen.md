---
type: "theorem"
title: "Time-space shifts of the cylinder, time lines and Jensen in time"
summary: "The shift (t,x) ↦ (t+s,x+y) maps the cylinder of height T−s measure preservingly into that of height T; a.e. statements hold on a.e. time line; (∫₀ᵀ f)^p ≤ T^{p−1}∫₀ᵀ f^p; spatial translation of a signed measure translates its density and keeps a nonnegative singular part."
tags: ["analysis", "torus", "cylinder", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.measurePreserving_cylinderShift", "AnalysisBase.Domains.memLp_cylinderShift", "AnalysisBase.Domains.integrable_cylinderShift", "AnalysisBase.Domains.aestronglyMeasurable_cylinderShift", "AnalysisBase.Domains.integral_cylinderShift_le", "AnalysisBase.Domains.integral_cylinderMeasure_sub_le", "AnalysisBase.Domains.integral_cylinderMeasure_eq_sub_of_ae_zero", "AnalysisBase.Domains.ae_ae_time_of_ae_cylinder", "AnalysisBase.Domains.rpow_setIntegral_Ioo_le", "AnalysisBase.Domains.rnDeriv_map_spaceShift", "AnalysisBase.Domains.singularPart_map_spaceShift_nonneg"]
challenge: "Challenges.AnalysisBase.Domains.CylinderShiftJensen"
task: "CYLINDER-SHIFT-TIME-JENSEN"
sources: []
authored_by: ["claude"]
---

## Statement

Let $\mu_T$ be the [[Cylinder-Measure|cylinder measure]] on $\mathbb R \times \mathbb T^d$: Lebesgue measure on $(0,T)$ times the [[Torus-Measure|Haar probability measure]] $\nu$ of the torus $\mathbb T^d = \mathbb R^d/\mathbb Z^d$. Let $0 \le s$ and $y \in \mathbb T^d$, and write $\sigma(t,x) = (t+s, x+y)$.

1. $\sigma$ carries $\mu_{T-s}$ to the restriction of $\mu_T$ to $\{t > s\}$.
2. Hence if $f \in L^p(\mu_T; F)$ for a normed group $F$ and some $p \in [0,\infty]$, then $f \circ \sigma \in L^p(\mu_{T-s}; F)$; if $f$ is real and $\mu_T$-integrable, then $f \circ \sigma$ is $\mu_{T-s}$-integrable; if $f$ is a.e. strongly measurable for $\mu_T$, then $f\circ\sigma$ is for $\mu_{T-s}$.
3. If $f$ is $\mu_T$-integrable and $f \ge 0$ $\mu_T$-a.e., then $\int f\circ\sigma\,d\mu_{T-s} \le \int f\,d\mu_T$ and $\int f\,d\mu_{T-s} \le \int f\,d\mu_T$.
4. If $F$ is $\mu_T$-integrable and $F(t,x) = 0$ for $\mu_T$-a.e. $(t,x)$ with $t \ge T - s$, then $\int F\,d\mu_T = \int F\,d\mu_{T-s}$.
5. If a property $P(t,x)$ holds for $\mu_T$-a.e. $(t,x)$, then for $\nu$-a.e. $x$ it holds for a.e. $t \in (0,T)$.
6. (Jensen in time.) If $T > 0$, $p > 1$, $f \ge 0$ a.e. on $(0,T)$, $f$ is a.e. strongly measurable there and $f^p$ is integrable on $(0,T)$, then
$$\Bigl(\int_0^T f\Bigr)^p \le T^{p-1}\int_0^T f^p.$$
7. For a finite signed measure $\tau$ on $\mathbb R\times\mathbb T^d$, let $\tau_y$ be its image under $(t,x)\mapsto(t,x-y)$. Then the Radon–Nikodym density of $\tau_y$ with respect to $\mu_T$ is $(t,x)\mapsto \frac{d\tau}{d\mu_T}(t,x+y)$, $\mu_T$-a.e.; and if the singular part of $\tau$ with respect to $\mu_T$ is nonnegative on every measurable set, so is that of $\tau_y$.

## Why it matters

These are the measure-theoretic steps of estimates that compare a function on the space-time cylinder with its translates in time and space, integrate inequalities along time lines at a fixed point of the torus, and translate a time-derivative measure in space (as for comparison functions $u(t+s, x+y)$ in first-order time-dependent mean-field games).

## Proof idea

1 composes the time shift $t\mapsto t+s$, which maps Lebesgue measure on $(0,T-s)$ to that on $(s,T)$, with the space translation, which preserves Haar measure. 2 and 3 follow by composing with a measure-preserving map and from $\mu_T|_{\{t>s\}} \le \mu_T$ and $\mu_{T-s}\le\mu_T$; 4 splits the integral over $\{t < T-s\}$ and its complement. 5 is Fubini for null sets after swapping the factors. 6 is Hölder's inequality with the constant $1$ and exponents $p$, $p' = p/(p-1)$, raised to the power $p$. 7 uses that a measure-preserving measurable equivalence carries the Lebesgue decomposition of $\tau$ to that of its image (the library's `rnDeriv_map_equiv` and `singularPart_map_equiv`).

## Fidelity

No printed source states these results in this form: they are project lemmas (section 7 of `plan.md`), standard facts of measure theory on the cylinder, used in the analysis of first-order time-dependent mean-field games. The Lean proofs were adapted from an earlier formalization in this project; no source is cited for the statements. The cylinder measure is that of `AnalysisBase.Spec.Sobolev.Cylinder`, with the time interval open and not normalized. In 1–4 nothing is assumed of $T - s$: if $T \le s$, the two measures in 1 are both zero, and $\mu_{T-s} = 0$, so the conclusions of 2 hold trivially and the left sides in 3 are $0 \le \int f\,d\mu_T$; in 4 the hypothesis then makes $F = 0$ $\mu_T$-a.e., so both sides are $0$. In 3 and 4 the Bochner integrals are of integrable functions, by 2. In 6 the left side is a Bochner integral; $f$ is integrable on $(0,T)$ because $f^p$ is and the interval has finite length, so no default value $0$ enters; the right side uses the real power `Real.rpow` of a nonnegative function. The endpoint $p = 1$ is left out because there the inequality is the identity $\int_0^T f \le \int_0^T f$ (as $T^0 = 1$) and needs no proof; $p > 1$ is the case that uses Hölder's inequality. The endpoint $p = \infty$ is not a real exponent of `Real.rpow`, and its analogue $\int_0^T f \le T\,\operatorname{ess\,sup} f$ is not stated here. In 7 the translation is by $-y$, so that the density is $\frac{d\tau}{d\mu_T}$ evaluated at $(t,x+y)$; `SignedMeasure.rnDeriv` and `SignedMeasure.singularPart` are Mathlib's Lebesgue decomposition, defined for every signed measure. 7 is the case without gluing of the library's `glue_translate_rnDeriv` and `glue_translate_singularPart_nonneg` (`AnalysisBase.BoundedVariation.CylinderBVGlueDecomp`), which state the glued form only.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.CylinderShiftJensen`

**Lean:** `AnalysisBase.Domains.measurePreserving_cylinderShift`, in `AnalysisBase.Domains.CylinderShiftJensen`

```lean
AnalysisBase.Domains.measurePreserving_cylinderShift {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
  (y : UnitAddTorus (Fin d)) :
  MeasureTheory.MeasurePreserving (fun z => (z.1 + s, z.2 + y))
    (AnalysisBase.Sobolev.Cylinder.cylinderMeasure d (T - s))
    ((AnalysisBase.Sobolev.Cylinder.cylinderMeasure d T).restrict {z | s < z.1})
```

**Proof record:** [[Cylinder-Shift-Time-Jensen.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Torus-Measure]]
<!-- generated:end -->
