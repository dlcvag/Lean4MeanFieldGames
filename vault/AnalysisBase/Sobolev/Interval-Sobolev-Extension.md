---
type: "theorem"
title: "Sobolev Extension on a Bounded Interval"
summary: "Every W^{1,p}(a, b) function on a bounded open interval extends to W^{1,p}(ℝ) with L^p and W^{1,p} bounds depending only on b - a, via an explicit linear reflection-and-cutoff construction."
tags: ["sobolev-spaces", "extension-operator", "one-dimensional"]
aliases: ["Interval-Sobolev-Extension", "Brezis Theorem 8.6"]
lean: ["AnalysisBase.Sobolev.interval_sobolev_extension", "AnalysisBase.Sobolev.interval_sobolev_extension_reflection"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalExtension"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $L > 0$. There exists a constant $C > 0$ depending only on $L$ such that for every bounded open interval $(a, b) \subset \mathbb{R}$ with $b - a = L$, every exponent $p \in [1, \infty]$, and every pair of functions $u, g \in L^p(a, b)$ satisfying the weak derivative identity

$$\int_a^b u(x) \varphi'(x)\,dx = -\int_a^b g(x) \varphi(x)\,dx$$

for all $\varphi \in C_c^1(\mathbb{R})$ with $\operatorname{supp}\varphi \subseteq (a, b)$, there exist $U, G \in L^p(\mathbb{R})$ such that:

1. $\int_{\mathbb{R}} U(x) \varphi'(x)\,dx = -\int_{\mathbb{R}} G(x) \varphi(x)\,dx$ for all $\varphi \in C_c^1(\mathbb{R})$;
2. $U(x) = u(x)$ and $G(x) = g(x)$ for all $x \in (a, b)$;
3. $\|U\|_{L^p(\mathbb{R})} \le C \|u\|_{L^p(a, b)}$ and $\|U\|_{L^p(\mathbb{R})} + \|G\|_{L^p(\mathbb{R})} \le C\bigl(\|u\|_{L^p(a, b)} + \|g\|_{L^p(a, b)}\bigr)$.

Moreover, for any $a < b$, any $p \in [1, \infty]$, and any cutoff $\eta \in C_c^1(\mathbb{R})$ with $\operatorname{supp}\eta \subseteq (2a - b, 2b - a)$ and $\eta = 1$ on $[a, b]$, the explicit reflection-and-cutoff formulas

$$U(x) = \eta(x) \begin{cases} u(2a - x), & x < a, \\ u(x), & a \le x \le b, \\ u(2b - x), & x > b, \end{cases}$$

$$G(x) = \eta'(x) \begin{cases} u(2a - x), & x < a, \\ u(x), & a \le x \le b, \\ u(2b - x), & x > b \end{cases} + \eta(x) \begin{cases} -g(2a - x), & x < a, \\ g(x), & a \le x \le b, \\ -g(2b - x), & x > b \end{cases}$$

satisfy (1) and (2) and depend linearly on $(u, g)$ at every $x \in \mathbb{R}$.

## Why it matters

Extension operators reduce Sobolev density, embedding, and compactness theorems on bounded intervals to global problems on $\mathbb{R}$, where convolution with mollifiers can be applied directly without boundary interference.

## Proof idea

Reflect $u$ evenly across $a$ and $b$ and multiply by a smooth cutoff $\eta$ equal to $1$ on $[a, b]$ and supported in $(2a - b, 2b - a)$. Changing variables in the global test integral reduces the weak derivative identity on $\mathbb{R}$ to integration by parts on $(a, b)$ against the reflected test function $\psi(y) = (\eta \varphi)(y) - (\eta \varphi)(2a - y) - (\eta \varphi)(2b - y)$, which vanishes at $a$ and $b$. Choosing $\eta$ by affine rescaling of a fixed unit bump gives $L^\infty$ bounds $1$ on $\eta$ and $O(1/L)$ on $\eta'$, yielding a constant $C$ depending only on $L = b - a$.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Section 8.2, Theorem 8.6, printed p. 209.
- **Differences:** Brezis states Theorem 8.6 for an arbitrary open interval $I \subseteq \mathbb{R}$ (bounded or unbounded) and bundles the extension as a bounded linear operator $P : W^{1,p}(I) \to W^{1,p}(\mathbb{R})$. The Lean theorems restrict to bounded intervals $(a, b)$ and use inline $W^{1,p}$ hypotheses; linearity and the explicit reflection formula are stated in `interval_sobolev_extension_reflection`, while the uniform length-dependent norm bounds are stated in `interval_sobolev_extension`.
- **Vacuity check:** Since `MemLp u p (volume.restrict (Ioo a b))` and `1 ≤ p` imply `u` is integrable on `(a, b)`, and `φ` is `C¹` with compact support, all interval and global Bochner integrals are genuine and non-vacuous; `0 < L` ensures `a < b` and `0 < C`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalExtension`

**Lean:** `AnalysisBase.Sobolev.interval_sobolev_extension`, in `AnalysisBase.Sobolev.IntervalExtension`

```lean
AnalysisBase.Sobolev.interval_sobolev_extension {L : ℝ} (hL : 0 < L) :
  ∃ C,
    0 < C ∧
      ∀ {a b : ℝ},
        b - a = L →
          ∀ {p : ENNReal},
            1 ≤ p →
              ∀ {u g : ℝ → ℝ},
                MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Ioo a b)) →
                  MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)) →
                    (∀ (φ : ℝ → ℝ),
                        ContDiff ℝ 1 φ →
                          HasCompactSupport φ →
                            tsupport φ ⊆ Set.Ioo a b →
                              ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x) →
                      ∃ U G,
                        MeasureTheory.MemLp U p MeasureTheory.volume ∧
                          MeasureTheory.MemLp G p MeasureTheory.volume ∧
                            (∀ (φ : ℝ → ℝ),
                                ContDiff ℝ 1 φ →
                                  HasCompactSupport φ →
                                    ∫ (x : ℝ), U x * deriv φ x = -∫ (x : ℝ), G x * φ x) ∧
                              (∀ x ∈ Set.Ioo a b, U x = u x ∧ G x = g x) ∧
                                MeasureTheory.eLpNorm U p MeasureTheory.volume ≤
                                    ENNReal.ofReal C *
                                      MeasureTheory.eLpNorm u p
                                        (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
                                  MeasureTheory.eLpNorm U p MeasureTheory.volume +
                                      MeasureTheory.eLpNorm G p MeasureTheory.volume ≤
                                    ENNReal.ofReal C *
                                      (MeasureTheory.eLpNorm u p
                                          (MeasureTheory.volume.restrict (Set.Ioo a b)) +
                                        MeasureTheory.eLpNorm g p
                                          (MeasureTheory.volume.restrict (Set.Ioo a b)))
```

**Proof record:** [[Interval-Sobolev-Extension.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
