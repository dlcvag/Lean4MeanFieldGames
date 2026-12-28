---
type: "theorem"
title: "Riesz–Thorin Interpolation Theorem"
summary: "A real linear operator bounded on L¹(μ) and L∞(μ) on a finite measure space extends to a bounded linear operator on Lᵖ(μ) (1 < p < ∞) with norm at most ‖T₁‖^{1/p} ‖T∞‖^{1/q}."
tags: ["lp-spaces", "interpolation", "riesz-thorin", "complex-interpolation"]
aliases: ["Riesz-Thorin-Interpolation", "Brezis Theorem 4.32"]
lean: ["AnalysisBase.Lp.riesz_thorin_interpolation"]
challenge: "Challenges.AnalysisBase.Lp.RieszThorin"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a finite measure space, let $p, q \in [1, \infty]$ be Hölder conjugate exponents with $1 < p < \infty$ ($1 < p$ and $p \ne \infty$). Let $T_1 : L^1(\mu) \to L^1(\mu)$ and $T_\infty : L^\infty(\mu) \to L^\infty(\mu)$ be bounded real linear operators that agree $\mu$-almost everywhere on $L^\infty(\mu) \subseteq L^1(\mu)$, meaning that for every $f : \alpha \to \mathbb{R}$ belonging to both $L^1(\mu)$ and $L^\infty(\mu)$,

$$T_1 f = T_\infty f \qquad \mu\text{-almost everywhere.}$$

Then there exists a bounded real linear operator $T_p : L^p(\mu) \to L^p(\mu)$ such that:

1. for every $f : \alpha \to \mathbb{R}$ belonging to both $L^1(\mu)$ and $L^p(\mu)$, $T_p f = T_1 f$ $\mu$-almost everywhere;
2. its operator norm satisfies
   $$\|T_p\|_{\mathcal{L}(L^p, L^p)} \le \|T_1\|_{\mathcal{L}(L^1, L^1)}^{1/p} \, \|T_\infty\|_{\mathcal{L}(L^\infty, L^\infty)}^{1/q}.$$

## Why it matters

The Riesz–Thorin convexity theorem yields sharp log-convex operator norm bounds across $L^p$ scales with constant $1$, applying directly to convolution operators, Fourier transforms, and semigroups.

## Proof idea

First show that two-component complexification preserves the operator norm of a real bounded linear operator on $L^1(\mu)$ (by averaging $\lvert a \cos\theta + b \sin\theta \rvert$ over $\theta \in [0, 2\pi]$ via Tonelli's theorem) and on $L^\infty(\mu)$ (by testing rational angles $\theta \in \mathbb{Q}$). Next, for real simple functions $s, t$ in the unit balls of $L^p(\mu)$ and $L^q(\mu)$, form the holomorphic strip pairing $\Phi(z)$ on $0 \le \operatorname{Re} z \le 1$ and apply Hadamard's three-lines theorem to bound $\lvert \int (T_1 s) t \, d\mu \rvert \le \|T_1\|^{1/p} \|T_\infty\|^{1/q}$. Dual saturation on $L^q(\mu)$ yields the $L^p$ norm bound on simple functions, and continuous extension from the dense subspace of simple functions gives $T_p$ on $L^p(\mu)$.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 4, Section 4.5, Theorem 4.32, printed p. 117 (see also Problem 22, pp. 465–466).
- **Differences:** Matches Brezis Theorem 4.32, except that the book has one operator $T$ bounded on both $L^1$ and $L^\infty$, while the Lean statement has two operators $T_1$ and $T_\infty$ that agree almost everywhere on $L^\infty$ (which lies in $L^1$ for a finite measure), and concludes that a bounded $T_p$ exists extending $T_1$ on $L^1 \cap L^p$, where the book says that $T$ itself is bounded on $L^p$. The rest is as in the book: finite measure space (`[IsFiniteMeasure μ]`), real scalars (`ℝ`), $L^1$–$L^\infty$ endpoints, $1 < p < \infty$ with Hölder conjugate $q$, and sharp constant $1$. Because `Lp ℝ 1 μ`, `Lp ℝ p μ`, and `Lp ℝ ∞ μ` are distinct quotient types in Mathlib, agreement of the operators is stated via almost-everywhere equality on common representatives `f : α → ℝ`.
- **Vacuity check:** `1 < p`, `p ≠ ∞`, and `[ENNReal.HolderConjugate p q]` ensure `1 < p.toReal < ∞` and `1 < q.toReal < ∞`, so `1 / p.toReal` and `1 / q.toReal` never evaluate to junk values.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.32, p. 117] variant: Brezis assumes one linear operator $T$ bounded on $L^1(\Omega)$ and on $L^\infty(\Omega)$ for a finite measure space and concludes that $T$ is bounded on $L^p$ with $M_p \le M_1^{1/p} M_\infty^{1/p'}$, which is the same constant as here, without a proof (he refers to Problem 22, which gives the constant $2$). This note has two operators $T_1$ and $T_\infty$ that agree almost everywhere on $L^\infty$ and concludes that a bounded $T_p$ exists that agrees with $T_1$ on $L^1 \cap L^p$; real scalars only. Anchor: "Schur, M. Riesz, Thorin".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RieszThorin`

**Lean:** `AnalysisBase.Lp.riesz_thorin_interpolation`, in `AnalysisBase.Lp.RieszThorin`

```lean
AnalysisBase.Lp.riesz_thorin_interpolation.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {p q : ENNReal} [Fact (1 ≤ p)]
  [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ⊤)
  (T₁ : ↥(MeasureTheory.Lp ℝ 1 μ) →L[ℝ] ↥(MeasureTheory.Lp ℝ 1 μ))
  (T_top : ↥(MeasureTheory.Lp ℝ ⊤ μ) →L[ℝ] ↥(MeasureTheory.Lp ℝ ⊤ μ))
  (hT :
    ∀ (f : α → ℝ) (hf₁ : MeasureTheory.MemLp f 1 μ) (hf_top : MeasureTheory.MemLp f ⊤ μ),
      ↑↑(T₁ (MeasureTheory.MemLp.toLp f hf₁)) =ᵐ[μ] ↑↑(T_top (MeasureTheory.MemLp.toLp f hf_top))) :
  ∃ Tₚ,
    (∀ (f : α → ℝ) (hf₁ : MeasureTheory.MemLp f 1 μ) (hfₚ : MeasureTheory.MemLp f p μ),
        ↑↑(Tₚ (MeasureTheory.MemLp.toLp f hfₚ)) =ᵐ[μ] ↑↑(T₁ (MeasureTheory.MemLp.toLp f hf₁))) ∧
      ‖Tₚ‖ ≤ ‖T₁‖ ^ (1 / p.toReal) * ‖T_top‖ ^ (1 / q.toReal)
```

**Proof record:** [[Riesz-Thorin-Interpolation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
