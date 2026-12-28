---
type: "theorem"
title: "Convergence of mollifiers in $L^p(\\mathbb{R}^d)$"
summary: "Convolving $f \\in L^p(\\mathbb{R}^d)$ ($1 \\le p < \\infty$) with a sequence of smooth mollifiers produces smooth $L^p$ functions with nonincreasing $L^p$ norm that converge to $f$ in $L^p(\\mathbb{R}^d)$."
tags: ["analysis", "lp-spaces", "convolution", "mollification"]
aliases: []
lean: ["AnalysisBase.Lp.mollifier_tendsto_lp"]
challenge: "Challenges.AnalysisBase.Lp.Mollification"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $1 \le p < \infty$. Let $(\rho_n)_{n \in \mathbb{N}}$ be a sequence of functions $\rho_n : \mathbb{R}^d \to \mathbb{R}$ such that for every $n \in \mathbb{N}$:

1. $\rho_n \in C^\infty(\mathbb{R}^d)$;
2. $\operatorname{tsupport}(\rho_n) \subseteq \overline{B(0, 1/(n+1))}$;
3. $\int_{\mathbb{R}^d} \rho_n(x)\,dx = 1$;
4. $\rho_n(x) \ge 0$ for all $x \in \mathbb{R}^d$.

Then for every $f \in L^p(\mathbb{R}^d)$:

1. $\rho_n \star f \in C^\infty(\mathbb{R}^d)$ for all $n \in \mathbb{N}$;
2. $\rho_n \star f \in L^p(\mathbb{R}^d)$ for all $n \in \mathbb{N}$;
3. $\Vert \rho_n \star f \Vert_{L^p(\mathbb{R}^d)} \le \Vert f \Vert_{L^p(\mathbb{R}^d)}$ for all $n \in \mathbb{N}$;
4. $\Vert \rho_n \star f - f \Vert_{L^p(\mathbb{R}^d)} \to 0$ as $n \to \infty$.

## Why it matters

Strong $L^p$ approximation by smooth mollifications with uniform norm control is foundational for Sobolev approximation, weak-derivative calculus, and regularization of PDEs.

## Proof idea

Smoothness of $\rho_n \star f$ follows from `HasCompactSupport.contDiff_convolution_left` since $f \in L^p$ is locally integrable. Young's convolution inequality (via Minkowski's integral inequality from `AnalysisBase.Lp.MinkowskiIntegral` and $\int \rho_n = 1$) gives $\rho_n \star f \in L^p$ and $\Vert \rho_n \star f \Vert_{L^p} \le \Vert f \Vert_{L^p}$. Approximating $f$ in $L^p(\mathbb{R}^d)$ by a compactly supported continuous function $g$ and applying uniform convergence of $\rho_n \star g \to g$ on a fixed compact set containing their supports yields $\Vert \rho_n \star f - f \Vert_{L^p} \to 0$.

## Fidelity

Only the fourth conclusion is Brezis (2011), Chapter 4, Section 4.4, Theorem 4.22, printed p. 109. The first three are printed elsewhere: smoothness of $\rho_n \star f$ is Proposition 4.20 (printed p. 107, a $C_c^\infty$ kernel and a locally integrable function), and membership in $L^p$ with the norm bound is Young's Theorem 4.15 (printed p. 104), $\Vert \rho_n \star f \Vert_{L^p} \le \Vert \rho_n \Vert_{L^1} \Vert f \Vert_{L^p}$ with $\Vert \rho_n \Vert_{L^1} = 1$. The Lean statement packages the four conclusions together and matches Brezis in full generality for $1 \le p < \infty$ (`hp_one : 1 ≤ p`, `hp_top : p ≠ ∞`) and arbitrary sequences of smooth nonnegative normalized mollifiers with support shrinking in $\overline{B(0, 1/(n+1))}$.

Vacuity check: standard normalized bump mollifiers satisfy all hypotheses on $\rho_n$; since $1 \le p < \infty$, $f \in L^p(\mathbb{R}^d)$ is locally integrable and `eLpNorm` is the genuine $L^p$ seminorm.

**Why $p=\infty$ is excluded.** The fourth conclusion fails for $p=\infty$, and the first three need no exclusion. Take $d=1$, $f=1_{[0,\infty)}\in L^\infty(\mathbb{R})$ and any admissible $(\rho_n)$. Then $\rho_n\star f$ is continuous, so its value $a$ at $0$ is the limit of its values from both sides, while $f=0$ on $(-\infty,0)$ and $f=1$ on $[0,\infty)$; hence $\Vert\rho_n\star f-f\Vert_{L^\infty}\ge\max(a,1-a)\ge\tfrac12$ for every $n$. In general $\rho_n\star f\to f$ in $L^\infty$ only when $f$ is almost everywhere equal to a uniformly continuous function. Brezis's Theorem 4.22 is for $1\le p<\infty$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.22, p. 109] generalized: the mollifier assumptions are the same after reindexing: Brezis uses $n\ge1$ and $\operatorname{supp}\rho_n\subset\overline{B(0,1/n)}$, ours $n\ge0$ and the closed ball of radius $1/(n+1)$. Both cover $1\le p<\infty$. Ours includes the printed L^p convergence and additionally states smoothness (Proposition 4.20, p. 107), L^p membership and $\|\rho_n\star f\|_p\le\|f\|_p$ (Theorem 4.15, p. 104, using $\|\rho_n\|_1=1$). Anchor: "Assume f".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Mollification`

**Lean:** `AnalysisBase.Lp.mollifier_tendsto_lp`, in `AnalysisBase.Lp.Mollification`

```lean
AnalysisBase.Lp.mollifier_tendsto_lp {d : ℕ} {p : ENNReal} (hp_one : 1 ≤ p) (hp_top : p ≠ ⊤)
  {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ_smooth : ∀ (n : ℕ), ContDiff ℝ (↑⊤) (ρ n))
  (hρ_supp : ∀ (n : ℕ), tsupport (ρ n) ⊆ Metric.closedBall 0 (1 / (↑n + 1)))
  (hρ_int : ∀ (n : ℕ), ∫ (x : EuclideanSpace ℝ (Fin d)), ρ n x = 1)
  (hρ_nonneg : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ ρ n x)
  {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MeasureTheory.MemLp f p MeasureTheory.volume) :
  (∀ (n : ℕ),
      ContDiff ℝ (↑⊤)
        (MeasureTheory.convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume)) ∧
    (∀ (n : ℕ),
        MeasureTheory.MemLp
          (MeasureTheory.convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) p
          MeasureTheory.volume) ∧
      (∀ (n : ℕ),
          MeasureTheory.eLpNorm
              (MeasureTheory.convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ)
                MeasureTheory.volume)
              p MeasureTheory.volume ≤
            MeasureTheory.eLpNorm f p MeasureTheory.volume) ∧
        Filter.Tendsto
          (fun n =>
            MeasureTheory.eLpNorm
              (fun x =>
                MeasureTheory.convolution (ρ n) f (ContinuousLinearMap.lsmul ℝ ℝ)
                    MeasureTheory.volume x -
                  f x)
              p MeasureTheory.volume)
          Filter.atTop (nhds 0)
```

**Proof record:** [[Mollifier-Tendsto-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
