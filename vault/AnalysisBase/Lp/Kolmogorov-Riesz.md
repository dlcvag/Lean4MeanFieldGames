---
type: "theorem"
title: "The Kolmogorov--Riesz compactness theorem"
summary: "A family in Lp of Euclidean space is totally bounded if and only if it is bounded, has uniform tails, and is uniformly continuous under translation."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz"]
challenge: "Challenges.AnalysisBase.Lp.KolmogorovRiesz"
task: "KOLMOGOROV-RIESZ"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $1 \le p < \infty$, and let $(f_i)_{i \in I}$ be a family in the real space $L^p(\mathbb{R}^d)$. The family is totally bounded in $L^p(\mathbb{R}^d)$ if and only if all three of these hold: it is bounded; it has [[Uniform-Lp-Tails|uniform $L^p$ tails]]; and for every $\varepsilon > 0$ there is $\delta > 0$ with $\Vert f_i(\cdot + h) - f_i \Vert_{L^p} < \varepsilon$ for all $i$ and all $|h| < \delta$.

## Why it matters

It's the standard compactness criterion in $L^p$, and the route to Rellich and Aubin--Lions type results.

## Proof idea

Forward: approximate by a finite net, and use continuity of translation and tails for each net element. Backward: mollify uniformly using translation equicontinuity, cut off to a ball using the tails, and apply Arzel\`a--Ascoli.

## Fidelity

Brezis (2011), Theorem 4.26 and Corollary 4.27, printed pp. 111--113, give the backward direction for $1 \le p < \infty$, with the tails stated as condition (27). The theorem here is an equivalence for a family rather than a set, with real values, since it fails for infinite-dimensional targets. Tails are outside balls rather than the sibling's `UnifTight`, which is a different condition on an unbounded finite-measure set. The case $d = 0$ is allowed. The equivalence fails at $p = \infty$ for $d \ge 1$ (Brezis 2011, §4.5, Theorem 4.26, printed p. 111): the singleton family $f = \mathbf{1}_{[0, 1]^d}$ is totally bounded in $L^\infty(\mathbb{R}^d)$ yet satisfies $\Vert f(\cdot + h) - f\Vert_{L^\infty(\mathbb{R}^d)} = 1$ for every $h \ne 0$, and the singleton constant family $f = 1$ is totally bounded in $L^\infty(\mathbb{R}^d)$ yet fails `HasUniformLpTails ⊤`.

## References

- [@brezisFunctionalAnalysisSobolev2010, Corollary 4.27, p. 113] generalized: the book proves only the backward direction (boundedness, translation equicontinuity and tails give compact closure) for a set F; ours is an equivalence for an indexed family, stated as total boundedness in L^p(R^d) (equivalent to compact closure in the complete space), with d = 0 allowed. The converse is only mentioned there (Remark 13, p. 114). Anchor: "has compact closure in Lp".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.KolmogorovRiesz`

**Lean:** `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`, in `AnalysisBase.Lp.KolmogorovRiesz`

```lean
AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz.{u_1} {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
  (hp_top : p ≠ ⊤) {ι : Type u_1} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
  (hf : ∀ (i : ι), MeasureTheory.MemLp (f i) p MeasureTheory.volume) :
  TotallyBounded (Set.range fun i => MeasureTheory.MemLp.toLp (f i) ⋯) ↔
    Bornology.IsBounded (Set.range fun i => MeasureTheory.MemLp.toLp (f i) ⋯) ∧
      AnalysisBase.Lp.HasUniformLpTails p f ∧
        ∀ (ε : ℝ),
          0 < ε →
            ∃ δ,
              0 < δ ∧
                ∀ (h : EuclideanSpace ℝ (Fin d)),
                  ‖h‖ < δ →
                    ∀ (i : ι),
                      MeasureTheory.eLpNorm (fun x => f i (x + h) - f i x) p MeasureTheory.volume <
                        ENNReal.ofReal ε
```

**Proof record:** [[Kolmogorov-Riesz.proof]]

## Lean dependencies

- [[Uniform-Lp-Tails]]
<!-- generated:end -->
