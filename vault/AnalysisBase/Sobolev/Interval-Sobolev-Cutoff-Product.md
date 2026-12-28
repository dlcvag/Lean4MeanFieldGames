---
type: "theorem"
title: "Product Rule with a C¹ Function in W^{1,p}(a, b)"
summary: "Multiplying a W^{1,p}(a, b) function by a C¹ function η yields a function in W^{1,p}(a, b) with weak derivative η' u + η u'."
tags: ["sobolev-spaces", "product-rule", "weak-derivative", "one-dimensional", "project-lemma"]
aliases: ["Interval-Sobolev-Cutoff-Product", "Brezis Lemma 8.3"]
lean: ["AnalysisBase.Sobolev.interval_sobolev_cutoff_product"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalExtension"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(a, b) \subset \mathbb{R}$ be a bounded open interval with $a < b$, let $p \in [1, \infty]$, and let $u, g \in L^p(a, b)$ satisfy

$$\int_a^b u(x) \varphi'(x)\,dx = -\int_a^b g(x) \varphi(x)\,dx$$

for every $\varphi \in C_c^1(\mathbb{R})$ with $\operatorname{supp}\varphi \subseteq (a, b)$. Then for every $\eta \in C^1(\mathbb{R})$, both $\eta u$ and $\eta' u + \eta g$ belong to $L^p(a, b)$, and for every $\varphi \in C_c^1(\mathbb{R})$ with $\operatorname{supp}\varphi \subseteq (a, b)$,

$$\int_a^b (\eta(x) u(x)) \varphi'(x)\,dx = -\int_a^b (\eta'(x) u(x) + \eta(x) g(x)) \varphi(x)\,dx.$$

## Why it matters

The cutoff product rule is the basic localization lemma for Sobolev spaces, allowing functions to be multiplied by smooth partitions of unity and cutoffs while preserving weak differentiability.

## Proof idea

Because $[a, b]$ is compact, $\eta$ and $\eta'$ are bounded and continuous on $[a, b]$, so $\eta u, \eta' u, \eta g \in L^p(a, b)$. For any test function $\varphi \in C_c^1(\mathbb{R})$ supported in $(a, b)$, the product $\psi = \eta \varphi$ is also a valid test function in $C_c^1(\mathbb{R})$ supported in $(a, b)$ with $\psi' = \eta' \varphi + \eta \varphi'$; applying the weak derivative identity to $\psi$ and splitting the integral yields the product rule.

## Fidelity

- **Source:** a project lemma, not printed in this form. It is the case $v = \eta$ of Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Corollary 8.10 (differentiation of a product, printed p. 215), on a bounded interval, where $\eta \in C^1(\mathbb{R})$ restricted to $(a, b)$ is bounded with bounded derivative.
- **Differences:** Brezis's Lemma 8.3 (printed p. 210) is a different statement: it takes $I = (0, 1)$ and one specific cutoff $\eta \in C^1(\mathbb{R})$ with $0 \le \eta \le 1$, equal to $1$ for $x < 1/4$ and to $0$ for $x > 3/4$, and concludes that the zero extension $\eta \tilde u$ lies in $W^{1,p}(0, \infty)$ with $(\eta \tilde u)' = \eta' \tilde u + \eta u'$. Here the interval is any bounded $(a, b)$, $\eta$ is any $C^1$ function, and the conclusion is the weak-derivative identity on $(a, b)$ itself, with no extension to a half-line.
- **Vacuity check:** `a < b`, `1 ≤ p`, and `MemLp` ensure `u` and `g` are integrable on `(a, b)`, so every interval integral against bounded continuous test functions is genuine and non-vacuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalExtension`

**Lean:** `AnalysisBase.Sobolev.interval_sobolev_cutoff_product`, in `AnalysisBase.Sobolev.IntervalExtension`

```lean
AnalysisBase.Sobolev.interval_sobolev_cutoff_product {a b : ℝ} (hab : a < b) {p : ENNReal}
  (hp : 1 ≤ p) {u g η : ℝ → ℝ}
  (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hg : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hweak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x)
  (hη : ContDiff ℝ 1 η) :
  MeasureTheory.MemLp (fun x => η x * u x) p (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
    MeasureTheory.MemLp (fun x => deriv η x * u x + η x * g x) p
        (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
      ∀ (φ : ℝ → ℝ),
        ContDiff ℝ 1 φ →
          HasCompactSupport φ →
            tsupport φ ⊆ Set.Ioo a b →
              ∫ (x : ℝ) in a..b, η x * u x * deriv φ x =
                -∫ (x : ℝ) in a..b, (deriv η x * u x + η x * g x) * φ x
```

**Proof record:** [[Interval-Sobolev-Cutoff-Product.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
