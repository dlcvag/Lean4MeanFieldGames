---
type: "theorem"
title: "Weak convergence of derivatives under strict BV convergence"
summary: "Strict BV convergence gives convergence of derivative-measure pairings against every continuous compactly supported ambient vector field."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.strict_convergence_weak_derivatives"]
challenge: "Challenges.AnalysisBase.BoundedVariation.WeakApproximation"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, let $E=\mathbb R^d$ with its Euclidean norm and Lebesgue measure as in [[Bounded-Variation]], and let $\Omega\subseteq E$ be open. Let $u_k,v:E\to\mathbb R$, and let $D_k,D$ be their respective BV derivative vector measures on $\Omega$ in the sense of [[BV-Derivative]]. Thus the functions belong to $L^1(\Omega)$, the measures have finite total variation, their variation measures vanish on $\Omega^c$, and they satisfy the coordinatewise integration-by-parts identities in that definition.

Write $V_\Omega$ for the variational supremum defined in [[Bounded-Variation]]. Suppose that
$$
\int_\Omega |u_k-v|\,dx\longrightarrow 0,
\qquad
V_\Omega(u_k)\longrightarrow V_\Omega(v).
$$
Then for every continuous compactly supported vector field $\varphi:E\to E$, with no requirement that its support lie in $\Omega$, the field $\varphi$ is integrable with respect to every $D_k$ and to $D$, and
$$
\lim_{k\to\infty}\int_E\langle\varphi(x),dD_k(x)\rangle
=\int_E\langle\varphi(x),dD(x)\rangle.
$$
Here integrability with respect to a vector measure means integrability against its total variation, and the displayed integrals are real pairings using the Euclidean inner product.

## Why it matters

This transfers derivative pairings through strict BV approximation, including tests that meet the boundary of the domain. It supplies the convergence step needed to pass from a separately constructed smooth strict approximation to weak convergence of its derivatives.

## Proof idea

Identify the mass of each representing derivative measure with the variational supremum, also on open subsets of $\Omega$. For smooth tests supported inside $\Omega$, integration by parts reduces convergence to the assumed $L^1$ convergence. Interior cutoffs capture all but a small amount of the limit derivative mass; convergence of the total variations controls the approximating masses outside those cutoffs. This gives convergence for ambient smooth compactly supported fields. Finally, approximate a continuous compactly supported field uniformly by smooth ones and bound the pairing errors by the uniform error times the eventually bounded derivative masses. Continuity, compact support and finite variation give the explicit integrability conclusions.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.2.2, Theorem 5.4, statement on printed p. 202 and proof on pp. 202–203 (PDF pp. 218–219 in the project's copy), is the source of the cutoff argument. The source applies to the smooth strict approximants furnished by Theorem 5.3, printed pp. 199–202. The formal result generalizes that convergence argument to an arbitrary strictly convergent BV sequence with representing derivative measures supplied as hypotheses. It does not construct a smooth approximating sequence or assert an identity between classical gradient integrals and vector-measure pairings.

The formal measures are finite ambient vector measures with zero variation on $\Omega^c$, encoding the derivative measures on $\Omega$ extended by zero. They are not derivatives of zero extensions of the functions. Functions are ambient representatives; only their values on $\Omega$ enter the hypotheses. The measure $D$ denotes the full distributional derivative, corresponding to the book's $[Dv]$, rather than just its Lebesgue density. The test fields are continuous with compact support in the ambient space and may meet the boundary. No boundedness or boundary regularity of $\Omega$ is assumed.

Lean expresses $L^1$ convergence with `eLpNorm` for restricted Lebesgue measure, and variation convergence in $[0,\infty]$; the derivative hypotheses ensure these variations are finite. The dimension is any natural number, including zero, when the vector pairings vanish. The derivative predicate includes integrability of its defining test products, and the conclusion includes integrability of every pairing field, so default integral values do not supply the convergence assertion.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.WeakApproximation`

**Lean:** `AnalysisBase.BoundedVariation.strict_convergence_weak_derivatives`, in `AnalysisBase.BoundedVariation.WeakApproximation`

```lean
AnalysisBase.BoundedVariation.strict_convergence_weak_derivatives {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : ℕ → AnalysisBase.BoundedVariation.E d → ℝ} {v : AnalysisBase.BoundedVariation.E d → ℝ}
  {Du :
    ℕ →
      MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
        (AnalysisBase.BoundedVariation.E d)}
  {Dv :
    MeasureTheory.VectorMeasure (AnalysisBase.BoundedVariation.E d)
      (AnalysisBase.BoundedVariation.E d)}
  (hu : ∀ (k : ℕ), AnalysisBase.BoundedVariation.HasBVGradient Ω (u k) (Du k))
  (hv : AnalysisBase.BoundedVariation.HasBVGradient Ω v Dv)
  (hL1 :
    Filter.Tendsto (fun k => MeasureTheory.eLpNorm (u k - v) 1 (MeasureTheory.volume.restrict Ω))
      Filter.atTop (nhds 0))
  (hvar :
    Filter.Tendsto (fun k => AnalysisBase.BoundedVariation.variation Ω (u k)) Filter.atTop
      (nhds (AnalysisBase.BoundedVariation.variation Ω v)))
  {φ : AnalysisBase.BoundedVariation.E d → AnalysisBase.BoundedVariation.E d} (hφ : Continuous φ)
  (hφc : HasCompactSupport φ) :
  (∀ (k : ℕ), (Du k).Integrable φ) ∧
    Dv.Integrable φ ∧
      Filter.Tendsto (fun k => ∫ᵛ (x : AnalysisBase.BoundedVariation.E d), φ x ∂[innerSL ℝ; Du k])
        Filter.atTop (nhds ∫ᵛ (x : AnalysisBase.BoundedVariation.E d), φ x ∂[innerSL ℝ; Dv])
```

**Proof record:** [[BV-Strict-Convergence-Weak-Derivatives.proof]]

## Lean dependencies

- [[BV-Derivative]]
- [[Bounded-Variation]]
<!-- generated:end -->
