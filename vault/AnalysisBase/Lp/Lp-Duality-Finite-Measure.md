---
type: "theorem"
title: "The dual of $L^p$ on a finite measure space"
summary: "For 1 < p < infinity, every continuous linear functional on real Lp of a finite measure is integration against a function in the conjugate space, with the same norm."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_representer_of_finiteMeasure"]
challenge: "Challenges.AnalysisBase.Lp.Duality"
task: "LP-DUALITY-FINITE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(X, \mu)$ be a finite measure space, let $1 < p < \infty$, and let $q$ be its conjugate exponent, so that $\frac{1}{p} + \frac{1}{q} = 1$. For every continuous linear functional $\varphi$ on real-valued $L^p(\mu)$, there is a real-valued $g \in L^q(\mu)$ with $\Vert g \Vert_{L^q} = \Vert \varphi \Vert$ such that
$$
\varphi(f) = \int_X g \, f \, d\mu \quad \text{for every } f \in L^p(\mu).
$$

## Why it matters

It's the basis for reflexivity of $L^p$ and for weak compactness of bounded sets, and so for the existence proofs that depend on them.

## Proof idea

Define a signed measure by $A \mapsto \varphi(\mathbf{1}_A)$. It's absolutely continuous with respect to $\mu$, so Radon–Nikodym gives a density $g \in L^1$. The representation holds on simple functions, and truncating $g$ shows that $g \in L^q$ with the right norm. It then extends by density.

## Fidelity

This is the finite-measure case, for real values. Infinite measure and $p = 1$ are separate later targets. It's stated for an abstract finite measure because no geometry enters the proof, and one theorem then serves restricted Lebesgue measures, periodic cells and finite cylinders. It gives existence and the norm, and isn't packaged as an isometric equivalence. Brezis (2011), Theorem 4.11, printed p. 97, has the same representation and norm for $1 < p < \infty$, in his setting of a $\sigma$-finite measure space, and adds uniqueness. This was checked against the copy in `literature/books/foundations/`. The theorem fails at $p = \infty$ ($q = 1$), since the dual $(L^\infty)^*$ is strictly larger than $L^1$ (Brezis 2011, §4.3.C, printed pp. 101–102): on $[-1, 1]$ with Lebesgue measure, any Hahn–Banach extension to $L^\infty([-1, 1])$ of the continuous linear functional $f \mapsto f(0)$ on $C([-1, 1])$ is not represented by integration against any $g \in L^1([-1, 1])$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.11, p. 97] restricted: ours is for a finite measure space, the book's for a σ-finite one; the book also asserts uniqueness of u, which this note omits (existence and the norm equality only). Real values, 1 < p < ∞, as in the book. Anchor: "Riesz representation theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Duality`

**Lean:** `AnalysisBase.Lp.exists_representer_of_finiteMeasure`, in `AnalysisBase.Lp.Duality`

```lean
AnalysisBase.Lp.exists_representer_of_finiteMeasure.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {p q : ENNReal} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ⊤)
  (φ : ↥(MeasureTheory.Lp ℝ p μ) →L[ℝ] ℝ) :
  ∃ g, ‖g‖ = ‖φ‖ ∧ ∀ (f : ↥(MeasureTheory.Lp ℝ p μ)), φ f = ∫ (x : α), ↑↑g x * ↑↑f x ∂μ
```

**Proof record:** [[Lp-Duality-Finite-Measure.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
