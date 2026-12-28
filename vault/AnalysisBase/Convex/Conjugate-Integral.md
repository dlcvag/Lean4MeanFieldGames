---
type: "theorem"
title: "Fenchel conjugate of an integral functional on L^p"
summary: "For a Carathéodory integrand mapping L^p into L^1 on a sigma-finite space, the Fenchel conjugate of the integral functional equals the extended Lebesgue integral of the pointwise conjugate."
tags: ["analysis", "convex-analysis", "duality", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_integral"]
challenge: "Challenges.AnalysisBase.Convex.IntegralConjugate"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $(X, \mu)$ be a $\sigma$-finite measure space, let $E$ be a separable real inner product space, and let $1 \le p, q \le \infty$ be Hölder conjugate exponents.
Let $g : X \times E \to \mathbb{R}$ be a Carathéodory integrand — meaning that $x \mapsto g(x, \xi)$ is $\mu$-almost everywhere strongly measurable for every $\xi \in E$, and $\xi \mapsto g(x, \xi)$ is continuous on $E$ for $\mu$-almost every $x \in X$ — such that $x \mapsto g(x, u(x))$ is $\mu$-integrable for every $u \in L^p(\mu; E)$.
Define $G : L^p(\mu; E) \to \overline{\mathbb{R}}$ by $G(u) := \int_X g(x, u(x)) \, d\mu(x)$, and for each $x \in X$ and $y \in E$ let $g^*(x, y) \in \overline{\mathbb{R}}$ be the [[Fenchel-Conjugate]] of $\xi \mapsto g(x, \xi)$ evaluated at the linear functional $\xi \mapsto \langle y, \xi \rangle$.
Then for every $v \in L^q(\mu; E)$, the [[Fenchel-Conjugate]] $G^*$ evaluated at the pairing functional $\ell_v(u) := \int_X \langle v(x), u(x) \rangle \, d\mu(x)$ satisfies
$$
G^*(\ell_v)
= \int_X g^*(x, v(x))^+ \, d\mu(x) - \int_X g^*(x, v(x))^- \, d\mu(x)
$$
in $\overline{\mathbb{R}}$, where the two integrals on the right are lower Lebesgue integrals of the positive and negative parts in $[0, \infty]$.

## Why it matters

Interchanging Fenchel conjugation with integration is the fundamental step in computing dual problems of integral variational functionals in calculus of variations and mean-field games.

## Proof idea

Because $x \mapsto g(x, u(x))$ is $\mu$-integrable for every $u \in L^p(\mu; E)$, the Bochner integral $G(u)$ coincides with the difference of the positive-part and negative-part lower Lebesgue integrals of $g(x, u(x))$, and $u_0 = 0$ is an integrable basepoint. The formula then follows immediately from [[Conjugate-Extended-Integral]].

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter IV, §1.2, Proposition IV.1.2, printed p. 78 (eqs. (1.11)–(1.13)), together with Chapter IX, §2.1, Proposition IX.2.1, printed pp. 271–273.

Lean generalizes the domain from a bounded open $\Omega \subseteq \mathbb{R}^n$, target $\mathbb{R}^\ell$, and $1 < \alpha < \infty$ to any $\sigma$-finite measure space $(X, \mu)$, any separable real inner product space $E$, and all Hölder conjugate pairs $1 \le p, q \le \infty$ (via Mathlib's `(innerSL ℝ).lpPairing μ q p v`).

Vacuity check: on the primal side, `hint u` guarantees that `∫ x, g x (u x) ∂μ` is genuinely integrable and never defaults to `0`; on the dual side, using positive-part and negative-part `∫⁻` integrals in `EReal` avoids the Bochner-integral default `0` when $g^*(\cdot, v(\cdot))$ takes $+\infty$ or fails to be integrable, and since $g^*(x, v(x)) \ge -g(x, 0)$ with $g(\cdot, 0) \in L^1(\mu)$, the negative-part integral is always finite (`< ⊤`), so `⊤ - ⊤` never occurs.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.IntegralConjugate`

**Lean:** `AnalysisBase.Convex.conjugate_integral`, in `AnalysisBase.Convex.IntegralConjugate`

```lean
AnalysisBase.Convex.conjugate_integral.{u_1, u_2} {X : Type u_1} {E : Type u_2} [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} [MeasureTheory.SigmaFinite μ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {p q : ENNReal} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] [p.HolderConjugate q] {g : X → E → ℝ}
  (hmeas : ∀ (ξ : E), MeasureTheory.AEStronglyMeasurable (fun x => g x ξ) μ)
  (hcont : ∀ᵐ (x : X) ∂μ, Continuous (g x))
  (hint : ∀ (u : ↥(MeasureTheory.Lp E p μ)), MeasureTheory.Integrable (fun x => g x (↑↑u x)) μ)
  (v : ↥(MeasureTheory.Lp E q μ)) :
  AnalysisBase.Convex.conjugate (fun u => ↑(∫ (x : X), g x (↑↑u x) ∂μ))
      ((ContinuousLinearMap.lpPairing μ q p (innerSL ℝ)) v) =
    ↑(∫⁻ (x : X),
          (AnalysisBase.Convex.conjugate (fun ξ => ↑(g x ξ)) ((innerSL ℝ) (↑↑v x))).toENNReal ∂μ) -
      ↑(∫⁻ (x : X),
          (-AnalysisBase.Convex.conjugate (fun ξ => ↑(g x ξ)) ((innerSL ℝ) (↑↑v x))).toENNReal ∂μ)
```

**Proof record:** [[Conjugate-Integral.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
