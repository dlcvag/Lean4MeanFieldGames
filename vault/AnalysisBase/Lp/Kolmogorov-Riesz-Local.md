---
type: "theorem"
title: "Local Kolmogorov–Riesz Compactness Theorem"
summary: "The restriction of a bounded, uniformly translation-equicontinuous family in Lᵖ(ℝᵈ) (1 ≤ p < ∞) to any measurable set Ω of finite measure has compact closure in Lᵖ(Ω)."
tags: ["lp-spaces", "compactness", "kolmogorov-riesz"]
aliases: ["Kolmogorov-Riesz-Local", "Brezis Theorem 4.26"]
lean: ["AnalysisBase.Lp.kolmogorov_riesz_local"]
challenge: "Challenges.AnalysisBase.Lp.KolmogorovRieszCorollaries"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and $p \in [1, \infty)$ ($1 \le p$ and $p \ne \infty$). Let $(f_i)_{i \in \iota}$ be a family of functions in $L^p(\mathbb{R}^d)$ that is:

1. bounded in $L^p(\mathbb{R}^d)$;
2. uniformly translation-equicontinuous in $L^p(\mathbb{R}^d)$: for every real $\varepsilon > 0$, there exists $\delta > 0$ such that $\|f_i(\cdot + h) - f_i\|_{L^p(\mathbb{R}^d)} < \varepsilon$ for all $i \in \iota$ and all $h \in \mathbb{R}^d$ with $\|h\| < \delta$.

Then for every measurable set $\Omega \subseteq \mathbb{R}^d$ of finite Lebesgue measure ($\operatorname{vol}(\Omega) < \infty$), the closure of the restricted family $(f_i\vert_\Omega)_{i \in \iota}$ in $L^p(\Omega)$ is compact.

## Why it matters

This local form of the Kolmogorov–Riesz–Fréchet theorem yields precompactness in $L^p(\Omega)$ on any finite-measure domain (including unbounded sets of finite measure) without needing global tightness on $\mathbb{R}^d$, and is the direct engine behind Rellich–Kondrachov and convolution compactness.

## Proof idea

Averaging translations over a small ball $B(0, \delta)$ bounds $\int_A \lvert f_i \rvert^p$ uniformly in terms of the translation modulus and $\operatorname{vol}(A)$; taking $A = \Omega \setminus \overline{B}(0, R)$ shows that the $L^p(\Omega \setminus \overline{B}(0, R))$ norms are uniformly small for large $R$. Multiplying $(f_i)$ by a smooth bump $\chi$ equal to $1$ on $\overline{B}(0, R)$ produces a bounded, uniformly translation-equicontinuous, compactly supported family, which is totally bounded in $L^p(\mathbb{R}^d)$ by the global Kolmogorov–Riesz theorem. Restricting a finite $\varepsilon/2$-net to $\Omega$ gives a finite $\varepsilon$-net for $(f_i\vert_\Omega)$ in $L^p(\Omega)$, hence compact closure by completeness.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 4, Section 4.5, Theorem 4.26, printed pp. 111–113.
- **Differences:** Matches Theorem 4.26: all $1 \le p < \infty$ (including $p = 1$) on `EuclideanSpace ℝ (Fin d)`, and any measurable set $\Omega$ of finite Lebesgue measure, as in the book. The only change is that the bounded set $F$ is given as a family $(f_i)_{i \in \iota}$.
- **Vacuity check:** All hypotheses (`[Fact (1 ≤ p)]`, `p ≠ ⊤`, `MeasurableSet Ω`, `volume Ω < ⊤`, boundedness, and translation equicontinuity) are standard and non-vacuous.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.26, p. 111] exact: the book states it for a bounded set F in L^p(R^N) and restrictions F|Ω; ours is for an indexed family on `EuclideanSpace ℝ (Fin d)`, with the closure taken in L^p(Ω) for measurable Ω of finite measure, as printed. Anchor: "Kolmogorov–M. Riesz–Fréchet".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.KolmogorovRieszCorollaries`

**Lean:** `AnalysisBase.Lp.kolmogorov_riesz_local`, in `AnalysisBase.Lp.KolmogorovRieszCorollaries`

```lean
AnalysisBase.Lp.kolmogorov_riesz_local.{u_1} {d : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
  {ι : Type u_1} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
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
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩ_fin : MeasureTheory.volume Ω < ⊤) :
  IsCompact (closure (Set.range fun i => MeasureTheory.MemLp.toLp (f i) ⋯))
```

**Proof record:** [[Kolmogorov-Riesz-Local.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
