---
type: "theorem"
title: "Uniform convergence of mollifications on compact sets"
summary: "Convolving a continuous function on $\\mathbb{R}^d$ with a sequence of smooth mollifiers yields $C^\\infty$ functions converging uniformly on every compact set."
tags: ["analysis", "lp-spaces", "convolution", "mollification"]
aliases: []
lean: ["AnalysisBase.Lp.convolution_uniform_convergence_on_compacts"]
challenge: "Challenges.AnalysisBase.Lp.Mollification"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $(\rho_n)_{n \in \mathbb{N}}$ be a sequence of functions $\rho_n : \mathbb{R}^d \to \mathbb{R}$ such that for every $n \in \mathbb{N}$:

1. $\rho_n \in C^\infty(\mathbb{R}^d)$;
2. $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$;
3. $\int_{\mathbb{R}^d} \rho_n(x)\,dx = 1$;
4. $\rho_n(x) \ge 0$ for all $x \in \mathbb{R}^d$.

If $f : \mathbb{R}^d \to \mathbb{R}$ is continuous and $K \subseteq \mathbb{R}^d$ is compact, then $\rho_n \star f \in C^\infty(\mathbb{R}^d)$ for every $n \in \mathbb{N}$, $\rho_n \star f \to f$ uniformly on $K$ as $n \to \infty$, and equivalently for every $\varepsilon > 0$ there exists $N$ such that $\Vert (\rho_n \star f)(x) - f(x) \Vert < \varepsilon$ for all $n \ge N$ and all $x \in K$.

## Why it matters

Uniform approximation of continuous functions by smooth mollifications on compact sets is the base step for proving $L^p$ convergence of mollifiers and smoothing arguments in PDEs.

## Proof idea

Smoothness of $\rho_n \star f$ follows from `HasCompactSupport.contDiff_convolution_left`. On the compact neighborhood $K' = K + \overline{B(0, 2)}$, $f$ is uniformly continuous. Writing $(\rho_n \star f)(x) - f(x) = \int \rho_n(y)(f(x - y) - f(x))\,dy$ and using $\rho_n \ge 0$, $\int \rho_n = 1$, and $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$ bounds $\lvert (\rho_n \star f)(x) - f(x) \rvert$ uniformly on $K$ for large $n$.

## Fidelity

This is Brezis (2011), Chapter 4, Section 4.4, Proposition 4.21, printed p. 108. Proposition 4.21 assumes $f \in C(\mathbb{R}^d)$, an arbitrary continuous function, and concludes uniform convergence on compact sets, so the hypotheses on $f$ and the uniform convergence match exactly (the sequence is indexed from $0$ with radius $1/(n+1)$, a reindexing of Brezis's $n \ge 1$). The Lean statement also packages two things that Proposition 4.21 does not state: the smoothness of $\rho_n \star f$, which is printed in Proposition 4.20 (p. 107), and the explicit $\varepsilon$–$N$ form alongside `TendstoUniformlyOn`.

Vacuity check: standard normalized bump mollifiers (`ContDiffBump.normed` of radius $1/(n+1)$) satisfy all hypotheses on $\rho_n$, and for each $n$ the integrand $y \mapsto \rho_n(y) f(x - y)$ is continuous with compact support, hence integrable.

## References

- [@brezisFunctionalAnalysisSobolev2010, Proposition 4.21, p. 108] generalized: the book uses smooth nonnegative normalized mollifiers with $\operatorname{supp}\rho_n\subset\overline{B(0,1/n)}$, $n\ge1$; ours uses the identical support condition after reindexing by $n+1$. Ours also states smoothness of $\rho_n\star f$ (Proposition 4.20, p. 107) and spells out the equivalent epsilon-N formulation of uniform convergence on compact sets. Anchor: "uniformly on compact".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Mollification`

**Lean:** `AnalysisBase.Lp.convolution_uniform_convergence_on_compacts`, in `AnalysisBase.Lp.Mollification`

```lean
AnalysisBase.Lp.convolution_uniform_convergence_on_compacts {d : ℕ}
  {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ_smooth : ∀ (n : ℕ), ContDiff ℝ (↑⊤) (ρ n))
  (hρ_supp : ∀ (n : ℕ), tsupport (ρ n) ⊆ Metric.closedBall 0 (1 / (↑n + 1)))
  (hρ_int : ∀ (n : ℕ), ∫ (x : EuclideanSpace ℝ (Fin d)), ρ n x = 1)
  (hρ_nonneg : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ ρ n x)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {K : Set (EuclideanSpace ℝ (Fin d))}
  (hK : IsCompact K) :
  (∀ (n : ℕ),
      ContDiff ℝ (↑⊤)
        (MeasureTheory.convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume)) ∧
    TendstoUniformlyOn
        (fun n x =>
          MeasureTheory.convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume x)
        f Filter.atTop K ∧
      ∀ (ε : ℝ),
        0 < ε →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∀ x ∈ K,
              ‖MeasureTheory.convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ)
                      MeasureTheory.volume x -
                    f x‖ <
                ε
```

**Proof record:** [[Convolution-Uniform-Convergence-On-Compacts.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
