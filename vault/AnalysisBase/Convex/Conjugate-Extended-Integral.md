---
type: "theorem"
title: "Fenchel conjugate of an extended integral functional on L^p"
summary: "For a Carathéodory integrand with finite negative-part integral on L^p and at least one integrable point, the Fenchel conjugate of the extended integral functional equals the extended integral of the pointwise conjugate."
tags: ["analysis", "convex-analysis", "duality", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_extended_integral"]
challenge: "Challenges.AnalysisBase.Convex.IntegralConjugate"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $(X, \mu)$ be a $\sigma$-finite measure space, let $E$ be a separable real inner product space, and let $1 \le p, q \le \infty$ be Hölder conjugate exponents.
Let $g : X \times E \to \mathbb{R}$ be a Carathéodory integrand ($x \mapsto g(x, \xi)$ is $\mu$-almost everywhere strongly measurable for every $\xi \in E$, and $\xi \mapsto g(x, \xi)$ is continuous on $E$ for $\mu$-almost every $x \in X$) such that:
- for every $u \in L^p(\mu; E)$, $\int_X (-g(x, u(x)))^+ \, d\mu(x) < \infty$; and
- there exists $u_0 \in L^p(\mu; E)$ such that $x \mapsto g(x, u_0(x))$ is $\mu$-integrable.

Define $G : L^p(\mu; E) \to \overline{\mathbb{R}}$ by
$$
G(u) := \int_X g(x, u(x))^+ \, d\mu(x) - \int_X (-g(x, u(x)))^+ \, d\mu(x),
$$
and for each $x \in X$ and $y \in E$ let $g^*(x, y)$ be the [[Fenchel-Conjugate]] of $\xi \mapsto g(x, \xi)$ at $\xi \mapsto \langle y, \xi \rangle$.
Then for every $v \in L^q(\mu; E)$, the [[Fenchel-Conjugate]] $G^*$ at the pairing functional $\ell_v(u) := \int_X \langle v(x), u(x) \rangle \, d\mu(x)$ satisfies
$$
G^*(\ell_v)
= \int_X g^*(x, v(x))^+ \, d\mu(x) - \int_X g^*(x, v(x))^- \, d\mu(x)
$$
in $\overline{\mathbb{R}}$.

## Why it matters

This extended-integral version handles superquadratic Lagrangians (such as $\lVert \xi \rVert^r$ on $L^p$ with $r > p$) that take $+\infty$ on part of $L^p$, and directly yields [[Conjugate-Integral]] as a special case.

## Proof idea

The inequality $G^*(\ell_v) \le \int_X g^*(x, v(x)) \, d\mu(x)$ follows pointwise from Fenchel–Young's inequality $\langle v(x), u(x) \rangle - g(x, u(x)) \le g^*(x, v(x))$ integrated against $\mu$ (shifting by the integrable lower bound $m_0(x) = \langle v(x), u_0(x) \rangle - g(x, u_0(x))$). For the reverse inequality, use a countable dense sequence in $E$ and a $\sigma$-finite exhaustion of $X$ to build piecewise modifications of $u_0$ in $L^p(\mu; E)$ whose pointwise scores increase monotonically to $g^*(x, v(x))$, and apply the monotone convergence theorem.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter IX, §2.1, Proposition IX.2.1 and Remark IX.2.1, printed pp. 271–273 (eqs. (2.1)–(2.15)).

Proposition IX.2.1 in the book treats $\overline{\mathbb{R}}$-valued normal integrands on a bounded open $\Omega \subseteq \mathbb{R}^n$ with $u_0 \in L^\infty$; Lean restricts to real-valued Carathéodory integrands (avoiding measurable selection) while generalizing to arbitrary $\sigma$-finite $(X, \mu)$, separable inner product spaces $E$, all Hölder conjugate $1 \le p, q \le \infty$, and $u_0 \in L^p(\mu; E)$, replacing $g \ge 0$ (or $g(x, \xi) \ge a(x) - b \lVert \xi \rVert^p$) by the direct lower-integrability condition `hneg`.

Vacuity check: `hneg` guarantees the primal negative-part integral is finite (`≠ ⊤`) for every $u \in L^p$, and `hu₀` ensures $g^*(x, v(x)) \ge \langle v(x), u_0(x) \rangle - g(x, u_0(x)) \in L^1(\mu)$, so the dual negative-part integral is also finite; thus neither side suffers `⊤ - ⊤` indeterminacy or Bochner-integral zero fallbacks.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.IntegralConjugate`

**Lean:** `AnalysisBase.Convex.conjugate_extended_integral`, in `AnalysisBase.Convex.IntegralConjugate`

```lean
AnalysisBase.Convex.conjugate_extended_integral.{u_1, u_2} {X : Type u_1} {E : Type u_2}
  [MeasurableSpace X] {μ : MeasureTheory.Measure X} [MeasureTheory.SigmaFinite μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {p q : ENNReal}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] {g : X → E → ℝ}
  (hmeas : ∀ (ξ : E), MeasureTheory.AEStronglyMeasurable (fun x => g x ξ) μ)
  (hcont : ∀ᵐ (x : X) ∂μ, Continuous (g x))
  (hneg : ∀ (u : ↥(MeasureTheory.Lp E p μ)), ∫⁻ (x : X), ENNReal.ofReal (-g x (↑↑u x)) ∂μ ≠ ⊤)
  (hu₀ : ∃ u₀, MeasureTheory.Integrable (fun x => g x (↑↑u₀ x)) μ) (v : ↥(MeasureTheory.Lp E q μ)) :
  AnalysisBase.Convex.conjugate
      (fun u =>
        ↑(∫⁻ (x : X), ENNReal.ofReal (g x (↑↑u x)) ∂μ) -
          ↑(∫⁻ (x : X), ENNReal.ofReal (-g x (↑↑u x)) ∂μ))
      ((ContinuousLinearMap.lpPairing μ q p (innerSL ℝ)) v) =
    ↑(∫⁻ (x : X),
          (AnalysisBase.Convex.conjugate (fun ξ => ↑(g x ξ)) ((innerSL ℝ) (↑↑v x))).toENNReal ∂μ) -
      ↑(∫⁻ (x : X),
          (-AnalysisBase.Convex.conjugate (fun ξ => ↑(g x ξ)) ((innerSL ℝ) (↑↑v x))).toENNReal ∂μ)
```

**Proof record:** [[Conjugate-Extended-Integral.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
