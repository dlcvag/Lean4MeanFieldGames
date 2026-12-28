---
type: "theorem"
title: "Duality Characterization of W^{1,p}(a, b)"
summary: "For 1 < p ≤ ∞ with conjugate exponent q, a function u ∈ L^p(a, b) belongs to W^{1,p}(a, b) if and only if |∫ u φ'| ≤ C ‖φ‖_{L^q(a, b)} for all φ ∈ C_c^1(a, b), with sharp norm correspondence."
tags: ["sobolev-spaces", "duality", "weak-derivative", "one-dimensional"]
aliases: ["Interval-Sobolev-Duality-Characterization", "Brezis Proposition 8.3"]
lean: ["AnalysisBase.Sobolev.interval_sobolev_duality_characterization"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalCharacterizations"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $(a, b) \subset \mathbb{R}$ be a bounded open interval with $a < b$, let $p, q \in [1, \infty]$ be Hölder conjugate exponents with $1 < p$, and let $u \in L^p(a, b)$. Then:

1. There exists $g \in L^p(a, b)$ satisfying $\int_a^b u(x) \varphi'(x)\,dx = -\int_a^b g(x) \varphi(x)\,dx$ for every $\varphi \in C_c^1(\mathbb{R})$ with $\operatorname{supp}\varphi \subseteq (a, b)$ if and only if there exists $C \ge 0$ such that
   $$\left\lvert \int_a^b u(x) \varphi'(x)\,dx \right\rvert \le C \|\varphi\|_{L^q(a, b)}$$
   for every $\varphi \in C_c^1(\mathbb{R})$ with $\operatorname{supp}\varphi \subseteq (a, b)$.
2. For any weak derivative $g \in L^p(a, b)$ of $u$, the bound holds with $C = \|g\|_{L^p(a, b)}$.
3. Conversely, for any $C \ge 0$ satisfying the duality bound, there exists a weak derivative $g \in L^p(a, b)$ of $u$ with $\|g\|_{L^p(a, b)} \le C$.

## Why it matters

The duality characterization turns weak differentiability in $W^{1,p}$ ($1 < p \le \infty$) into a linear functional bound on $L^q$, which is the standard tool for passing to limits and proving the translation characterization of $W^{1,p}(\mathbb{R})$.

## Proof idea

The forward bound follows immediately from Hölder's inequality applied to $\int_a^b g \varphi$. For the converse, the map $\varphi \mapsto -\int_a^b u \varphi'$ is a linear functional on the subspace of $L^q(a, b)$ formed by $C_c^1(a, b)$ test functions with norm at most $C$. Extending it by Hahn–Banach to $L^q(a, b)$ and applying the $L^q$–$L^p$ duality theorem (valid since $q < \infty$) yields a representing function $g \in L^p(a, b)$ with $\|g\|_{L^p(a, b)} \le C$.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Section 8.2, Proposition 8.3, printed p. 206.
- **Differences:** Brezis states Proposition 8.3 on any open interval $I \subseteq \mathbb{R}$; the Lean theorem restricts to a bounded open interval $(a, b)$ with $a < b$ and states the equivalence together with both sharp norm bounds explicitly.
- **Vacuity check:** Because `1 < p` and `[ENNReal.HolderConjugate p q]`, we have `q < ⊤`, and `MemLp u p (volume.restrict (Set.Ioo a b))` ensures `u * deriv φ` is integrable for every compactly supported `C¹` test function `φ`, so no integral is degenerate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalCharacterizations`

**Lean:** `AnalysisBase.Sobolev.interval_sobolev_duality_characterization`, in `AnalysisBase.Sobolev.IntervalCharacterizations`

```lean
AnalysisBase.Sobolev.interval_sobolev_duality_characterization {a b : ℝ} (hab : a < b)
  {p q : ENNReal} (hp : 1 < p) [p.HolderConjugate q] {u : ℝ → ℝ}
  (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Ioo a b))) :
  ((∃ g,
        MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
          ∀ (φ : ℝ → ℝ),
            ContDiff ℝ 1 φ →
              HasCompactSupport φ →
                tsupport φ ⊆ Set.Ioo a b →
                  ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x) ↔
      ∃ C,
        0 ≤ C ∧
          ∀ (φ : ℝ → ℝ),
            ContDiff ℝ 1 φ →
              HasCompactSupport φ →
                tsupport φ ⊆ Set.Ioo a b →
                  |∫ (x : ℝ) in a..b, u x * deriv φ x| ≤
                    C *
                      (MeasureTheory.eLpNorm φ q
                          (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal) ∧
    (∀ (g : ℝ → ℝ),
        MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)) →
          (∀ (φ : ℝ → ℝ),
              ContDiff ℝ 1 φ →
                HasCompactSupport φ →
                  tsupport φ ⊆ Set.Ioo a b →
                    ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x) →
            ∀ (φ : ℝ → ℝ),
              ContDiff ℝ 1 φ →
                HasCompactSupport φ →
                  tsupport φ ⊆ Set.Ioo a b →
                    |∫ (x : ℝ) in a..b, u x * deriv φ x| ≤
                      (MeasureTheory.eLpNorm g p
                            (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal *
                        (MeasureTheory.eLpNorm φ q
                            (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal) ∧
      ∀ (C : ℝ),
        0 ≤ C →
          (∀ (φ : ℝ → ℝ),
              ContDiff ℝ 1 φ →
                HasCompactSupport φ →
                  tsupport φ ⊆ Set.Ioo a b →
                    |∫ (x : ℝ) in a..b, u x * deriv φ x| ≤
                      C *
                        (MeasureTheory.eLpNorm φ q
                            (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal) →
            ∃ g,
              MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
                MeasureTheory.eLpNorm g p (MeasureTheory.volume.restrict (Set.Ioo a b)) ≤
                    ENNReal.ofReal C ∧
                  ∀ (φ : ℝ → ℝ),
                    ContDiff ℝ 1 φ →
                      HasCompactSupport φ →
                        tsupport φ ⊆ Set.Ioo a b →
                          ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x
```

**Proof record:** [[Interval-Sobolev-Duality-Characterization.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
