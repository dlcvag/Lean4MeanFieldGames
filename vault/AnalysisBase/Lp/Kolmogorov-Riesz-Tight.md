---
type: "theorem"
title: "Kolmogorov–Riesz Compactness Under Tightness for $1 \\le p \\le \\infty$"
summary: "For 1 ≤ p ≤ ∞, a bounded, uniformly translation-equicontinuous family in Lᵖ(ℝᵈ) with uniformly vanishing Lᵖ tails outside bounded measurable sets has compact closure in Lᵖ(ℝᵈ)."
tags: ["lp-spaces", "compactness", "kolmogorov-riesz", "tightness"]
aliases: ["Kolmogorov-Riesz-Tight", "Brezis Corollary 4.27"]
lean: ["AnalysisBase.Lp.kolmogorov_riesz_tight"]
challenge: "Challenges.AnalysisBase.Lp.KolmogorovRieszCorollaries"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d \in \mathbb{N}$ and $1 \le p \le \infty$. Let $(f_i)_{i \in \iota}$ be a family of real-valued functions in $L^p(\mathbb{R}^d)$ with respect to Lebesgue measure. Suppose the family satisfies the following conditions.

1. The family is bounded in $L^p(\mathbb{R}^d)$.
2. For every real $\varepsilon > 0$, there exists $\delta > 0$ such that $\|f_i(\cdot + h) - f_i\|_{L^p(\mathbb{R}^d)} < \varepsilon$ for all $i \in \iota$ and all $h \in \mathbb{R}^d$ with $\|h\| < \delta$.
3. For every real $\varepsilon > 0$, there exists a bounded measurable set $\Omega \subseteq \mathbb{R}^d$ such that $\|f_i\|_{L^p(\mathbb{R}^d \setminus \Omega)} < \varepsilon$ for all $i \in \iota$.

Then the closure of the family $(f_i)_{i \in \iota}$ in $L^p(\mathbb{R}^d)$ is compact.

## Why it matters

Adding uniform tail decay (tightness) upgrades local precompactness to global precompactness in $L^p(\mathbb{R}^d)$ on all of Euclidean space, which is needed for global compactness arguments in PDE and mean field games on $\mathbb{R}^d$.

## Proof idea

For each $\varepsilon > 0$, enclose the bounded measurable set $\Omega$ from the tightness hypothesis in a closed ball. The tails outside this ball have $L^p$ norm less than $\varepsilon$. For finite $p$, the global Kolmogorov–Riesz characterization (`totallyBounded_iff_kolmogorov_riesz`) gives total boundedness.

At $p = \infty$, convolve with a nonnegative unit-mass mollifier supported in a ball smaller than the common translation scale. The translation hypothesis bounds the $L^\infty$ approximation error uniformly in the family. The mollified functions are uniformly bounded and equicontinuous, so Arzelà–Ascoli gives a finite net in the uniform norm on the closed ball. Choose net centers from the mollified family. On the ball, the net and mollification error control the differences between the original functions and the corresponding original centers. Off the ball, tightness bounds both tails. This gives total boundedness in $L^\infty(\mathbb{R}^d)$. Completeness of $L^p(\mathbb{R}^d)$ gives compactness of the closure for all the stated exponents.

## Fidelity

- Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 4, Section 4.5, Corollary 4.27, printed pp. 113–114, states the criterion for $1 \le p < \infty$. Its proof applies the local compactness theorem (Theorem 4.26, printed pp. 111–113), which also works with finite exponents. In equation (27) on p. 113, the lowercase $n$ in the tail norm is read as the ambient dimension $N$ used throughout the corollary.
- The project extends Corollary 4.27 to $p = \infty$ by adapting the mollification and Arzelà–Ascoli argument to the essential supremum norm and using the given tightness condition outside the ball.
- Remark 13 gives the converse for finite $p$. At $p = \infty$ in positive dimension, the singleton family consisting of the constant function $1$ is compact and fails tightness. A singleton consisting of the indicator of a half-space is also compact, and its $L^\infty$ translation difference has norm $1$ for every nonzero translation normal to the boundary. Thus compactness alone does not give the endpoint hypotheses.

## References

- [@brezisFunctionalAnalysisSobolev2010, Corollary 4.27, p. 113] generalized: ours also covers p = ∞ (the book has 1 ≤ p < ∞), uses real values and an indexed family rather than a set F; the hypotheses (boundedness, uniform translation equicontinuity, tails outside a bounded measurable set) are those of the book, with its tail condition (27). Anchor: "Then F has compact closure".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.KolmogorovRieszCorollaries`

**Lean:** `AnalysisBase.Lp.kolmogorov_riesz_tight`, in `AnalysisBase.Lp.KolmogorovRieszCorollaries`

```lean
AnalysisBase.Lp.kolmogorov_riesz_tight.{u_1} {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] {ι : Type u_1}
  {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  (hf : ∀ (i : ι), MeasureTheory.MemLp (f i) p MeasureTheory.volume)
  (h_bdd : Bornology.IsBounded (Set.range fun i => MeasureTheory.MemLp.toLp (f i) ⋯))
  (h_trans :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ δ,
          0 < δ ∧
            ∀ (h : EuclideanSpace ℝ (Fin d)),
              ‖h‖ < δ →
                ∀ (i : ι),
                  MeasureTheory.eLpNorm (fun x => f i (x + h) - f i x) p MeasureTheory.volume <
                    ENNReal.ofReal ε)
  (h_tight :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ Ω,
          Bornology.IsBounded Ω ∧
            MeasurableSet Ω ∧
              ∀ (i : ι),
                MeasureTheory.eLpNorm (f i) p (MeasureTheory.volume.restrict Ωᶜ) <
                  ENNReal.ofReal ε) :
  IsCompact (closure (Set.range fun i => MeasureTheory.MemLp.toLp (f i) ⋯))
```

**Proof record:** [[Kolmogorov-Riesz-Tight.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
