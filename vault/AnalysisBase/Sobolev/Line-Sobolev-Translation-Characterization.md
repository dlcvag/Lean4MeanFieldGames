---
type: "theorem"
title: "Translation Characterization of $W^{1,p}(\\mathbb{R})$"
summary: "For 1 < p ≤ ∞, a function u ∈ L^p(ℝ) belongs to W^{1,p}(ℝ) if and only if ‖u(· + h) - u‖_{L^p(ℝ)} ≤ C |h| for all h ∈ ℝ, with sharp constant C = ‖u'‖_{L^p(ℝ)}."
tags: ["sobolev-spaces", "difference-quotients", "weak-derivative", "one-dimensional"]
aliases: ["Line-Sobolev-Translation-Characterization", "Brezis Proposition 8.5", "Brezis Proposition 8.4"]
lean: ["AnalysisBase.Sobolev.line_sobolev_translation_characterization"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalCharacterizations"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $1 < p \le \infty$ and $u \in L^p(\mathbb{R})$.

1. There exists $g \in L^p(\mathbb{R})$ satisfying $\int_{\mathbb{R}} u(x) \varphi'(x)\,dx = -\int_{\mathbb{R}} g(x) \varphi(x)\,dx$ for every $\varphi \in C_c^1(\mathbb{R})$ if and only if there exists $C \ge 0$ such that
   $$\|u(\cdot + h) - u\|_{L^p(\mathbb{R})} \le C \lvert h \rvert \qquad \text{for all } h \in \mathbb{R}.$$
2. For any weak derivative $g \in L^p(\mathbb{R})$ of $u$, the translation estimate holds with $C = \|g\|_{L^p(\mathbb{R})}$.
3. Conversely, for any $C \ge 0$ satisfying the translation estimate, there exists a weak derivative $g \in L^p(\mathbb{R})$ of $u$ with $\|g\|_{L^p(\mathbb{R})} \le C$.

## Why it matters

The difference-quotient characterization of $W^{1,p}$ is the classical Nirenberg method for upgrading $L^p$ estimates on translations to Sobolev regularity in elliptic PDEs and optimal control.

## Proof idea

For $1 < p < \infty$, mollify $u$ by shrinking smooth bumps $\rho_n$. For $w = \rho_n \star u$, the fundamental theorem of calculus, Jensen's inequality on $[0, 1]$, and Fubini's theorem give $\|w(\cdot + h) - w\|_{L^p} \le \|w'\|_{L^p} \lvert h \rvert = \|\rho_n \star g\|_{L^p} \lvert h \rvert \le \|g\|_{L^p} \lvert h \rvert$. Letting $n \to \infty$ transfers the bound to $u$. For the converse, transfer the difference quotient from $u$ to $\varphi \in C_c^1(\mathbb{R})$ by change of variables, bound the pairing by $C \|\varphi\|_{L^q}$ via Hölder's inequality with $q = p/(p-1)$, pass to the limit $h_n = 1/(n+1) \to 0$ by dominated convergence, and conclude by $L^q$ duality.

At $p = \infty$, integrate the bounded weak derivative along each segment using the absolutely continuous representative of $u$. This gives the forward estimate with $C = \|g\|_{L^\infty}$. Conversely, the difference quotients at $h_n$ are bounded by $C$ in $L^\infty$. Weak-* compactness gives a subsequence converging against every $L^1$ function to a function $g$ with $\|g\|_{L^\infty} \le C$. Transferring the quotients to compactly supported tests and applying dominated convergence identifies $g$ as the weak derivative.

## Fidelity

- For $1 < p < \infty$, the equivalence and forward norm bound are those of Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Section 8.2, Proposition 8.5, printed p. 208. The theorem states the converse norm bound explicitly as well.
- At $p = \infty$, the three-part statement with sharp constants is the project's formulation on $\mathbb{R}$ of the equivalence in Proposition 8.4, printed pp. 207–208. Brezis states the bound for almost every pair of points in an interval. On $\mathbb{R}$, Fubini's theorem and the change of variables $y = x + h$ identify the pairwise bound with the translation estimate for almost every $h$. Continuity of translations in $L^1_{\mathrm{loc}}$ extends the estimate to every $h$. Brezis applies $(L^1)^* = L^\infty$ through Proposition 8.3 to obtain a weak derivative. The weak-* compactness argument is the project's proof of that step.
- The equivalence excludes $p = 1$ because step functions, such as $\mathbf{1}_{(0,1)}$, satisfy the $L^1$ translation estimate and have point masses in their distributional derivative. The `MemLp` conditions guarantee integrability of both weak-derivative pairings against compactly supported $C^1$ tests.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalCharacterizations`

**Lean:** `AnalysisBase.Sobolev.line_sobolev_translation_characterization`, in `AnalysisBase.Sobolev.IntervalCharacterizations`

```lean
AnalysisBase.Sobolev.line_sobolev_translation_characterization {p : ENNReal} (hp : 1 < p)
  {u : ℝ → ℝ} (hu : MeasureTheory.MemLp u p MeasureTheory.volume) :
  ((∃ g,
        MeasureTheory.MemLp g p MeasureTheory.volume ∧
          ∀ (φ : ℝ → ℝ),
            ContDiff ℝ 1 φ →
              HasCompactSupport φ → ∫ (x : ℝ), u x * deriv φ x = -∫ (x : ℝ), g x * φ x) ↔
      ∃ C,
        0 ≤ C ∧
          ∀ (h : ℝ),
            MeasureTheory.eLpNorm (fun x => u (x + h) - u x) p MeasureTheory.volume ≤
              ENNReal.ofReal (C * |h|)) ∧
    (∀ (g : ℝ → ℝ),
        MeasureTheory.MemLp g p MeasureTheory.volume →
          (∀ (φ : ℝ → ℝ),
              ContDiff ℝ 1 φ →
                HasCompactSupport φ → ∫ (x : ℝ), u x * deriv φ x = -∫ (x : ℝ), g x * φ x) →
            ∀ (h : ℝ),
              MeasureTheory.eLpNorm (fun x => u (x + h) - u x) p MeasureTheory.volume ≤
                ENNReal.ofReal ((MeasureTheory.eLpNorm g p MeasureTheory.volume).toReal * |h|)) ∧
      ∀ (C : ℝ),
        0 ≤ C →
          (∀ (h : ℝ),
              MeasureTheory.eLpNorm (fun x => u (x + h) - u x) p MeasureTheory.volume ≤
                ENNReal.ofReal (C * |h|)) →
            ∃ g,
              MeasureTheory.MemLp g p MeasureTheory.volume ∧
                MeasureTheory.eLpNorm g p MeasureTheory.volume ≤ ENNReal.ofReal C ∧
                  ∀ (φ : ℝ → ℝ),
                    ContDiff ℝ 1 φ →
                      HasCompactSupport φ → ∫ (x : ℝ), u x * deriv φ x = -∫ (x : ℝ), g x * φ x
```

**Proof record:** [[Line-Sobolev-Translation-Characterization.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
