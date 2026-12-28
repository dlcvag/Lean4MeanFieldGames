---
type: "theorem"
title: "A function with a weak time derivative and an initial value is its primitive"
summary: "If ∫₀ᵀ(ζ′F + ζB) + ζ(0)F₀ = 0 for every C¹ ζ with ζ(T) = 0 and ζ′ compactly supported in (0,T), then F(s) = F₀ + ∫₀ˢB for a.e. s; and a function continuous on [0,T], a.e. nonnegative on (0,T), is nonnegative on [0,T]."
tags: ["analysis", "sobolev", "one-dimensional", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.ae_eq_primitive_of_weak", "AnalysisBase.Sobolev.nonneg_of_ae_nonneg_of_continuousOn"]
challenge: "Challenges.AnalysisBase.Sobolev.WeakTimeDerivativePrimitive"
task: "WEAK-TIME-DERIVATIVE-PRIMITIVE"
sources: []
authored_by: ["claude"]
---

## Statement

Let $T > 0$.

1. Let $F, B$ be integrable on $(0,T)$ and $F_0 \in \mathbb R$. Suppose that
$$\int_0^T \bigl(\zeta'(s) F(s) + \zeta(s) B(s)\bigr)\,ds + \zeta(0)\,F_0 = 0$$
for every $\zeta \in C^1(\mathbb R)$ with $\zeta(T) = 0$ whose derivative $\zeta'$ has compact support contained in $(0,T)$. Then $F(s) = F_0 + \int_0^s B$ for almost every $s \in (0,T)$.
2. If $F$ is continuous on $[0,T]$ and $F \ge 0$ almost everywhere on $(0,T)$, then $F(t) \ge 0$ for every $t \in [0,T]$.

## Why it matters

Item 1 is the weak form of $F' = B$ with initial value $F(0) = F_0$ that comes out of testing an evolution equation, such as a continuity equation, against functions of time: the tests need not vanish at $t = 0$, and the boundary term $\zeta(0)F_0$ records the initial datum. It identifies $F$ with an absolutely continuous function. Item 2 then passes an a.e. sign condition to every time. The library's other one-dimensional results use tests compactly supported in the open interval, with no initial term: Lemmas 8.1 and 8.2 of Brezis in `AnalysisBase.Sobolev.IntervalWeakDerivative`, and the private `eq_add_primitive0_of_weakDeriv` in `PDEBase.Elliptic.IntervalDirichlet`, which assumes $u$ continuous on $[0,1]$.

## Proof idea

Extend $F$ and $B$ by zero outside $(0,T)$ and let $R(s) = F_0 + \int_0^s B$. For a $C^1$ function $c$ with compact support in $(0,T)$, the function $\zeta(s) = \int_T^s c$ is admissible: $\zeta' = c$ and $\zeta(T) = 0$. Then $\int c = -\zeta(0)$, and Fubini gives $\int c(s)\int_0^s B\,ds = -\int \zeta B$. Substituting in the hypothesis gives $\int c\,(F - R) = 0$ for every such $c$, so $F = R$ a.e. on $(0,T)$ by the fundamental lemma of the calculus of variations (Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). For 2, if $F(t_0) < 0$, continuity gives a nondegenerate interval in $(0,T)$ near $t_0$ on which $F < 0$, which has positive measure.

## Fidelity

No printed source states these results in this form: they are project lemmas (section 7 of `plan.md`), standard facts of one-variable calculus, used in the analysis of time-dependent mean-field games. The Lean proofs were adapted from an earlier formalization in this project; no source is cited for the statements. In 1 the integrals are Bochner integrals over the open interval: $F$ and $B$ are assumed integrable on $(0,T)$, and $\zeta'$ is continuous with compact support, $\zeta$ is continuous, so every integrand is integrable and no default value $0$ enters. The derivative is Mathlib's `deriv`, which is the true derivative since $\zeta$ is $C^1$. The hypothesis is not vacuous: for $F = F_0 + \int_0^s B$ it holds by integration by parts. The conclusion is a.e. with respect to Lebesgue measure on $\mathbb R$, restricted by the implication to $s \in (0,T)$, and $\int_0^s B$ is written as the integral over $(0,s)$. In 2 continuity is on the closed interval and the a.e. condition is for Lebesgue measure restricted to the open interval.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.WeakTimeDerivativePrimitive`

**Lean:** `AnalysisBase.Sobolev.ae_eq_primitive_of_weak`, in `AnalysisBase.Sobolev.WeakTimeDerivativePrimitive`

```lean
AnalysisBase.Sobolev.ae_eq_primitive_of_weak {T : ℝ} (hT : 0 < T) {F B : ℝ → ℝ} {F0 : ℝ}
  (hF : MeasureTheory.IntegrableOn F (Set.Ioo 0 T) MeasureTheory.volume)
  (hB : MeasureTheory.IntegrableOn B (Set.Ioo 0 T) MeasureTheory.volume)
  (h :
    ∀ (ζ : ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport (deriv ζ) →
          tsupport (deriv ζ) ⊆ Set.Ioo 0 T →
            ζ T = 0 → (∫ (s : ℝ) in Set.Ioo 0 T, deriv ζ s * F s + ζ s * B s) + ζ 0 * F0 = 0) :
  ∀ᵐ (s : ℝ), s ∈ Set.Ioo 0 T → F s = F0 + ∫ (r : ℝ) in Set.Ioo 0 s, B r
```

**Proof record:** [[Weak-Time-Derivative-Primitive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
