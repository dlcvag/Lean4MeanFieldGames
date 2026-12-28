---
type: "theorem"
title: "Nemytskii operators are continuous"
summary: "A Caratheodory function with growth of order r/s gives a continuous map from Lr to Ls."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_nemytskii"]
challenge: "Challenges.AnalysisBase.Lp.Nemytskii"
task: "NEMYTSKII-CONTINUOUS"
sources: ["Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space, let $E$ be a normed abelian group, such as a normed space or $\mathbb{Z}$, and let $1 \le r, s < \infty$. Let $H : \Omega \times E \to \mathbb{R}$ be such that $x \mapsto H(x, v)$ is almost everywhere measurable for each $v$, $v \mapsto H(x, v)$ is continuous for almost every $x$, and, for almost every $x$ and all $v$, $|H(x, v)| \le a(x) + C |v|^{r/s}$, with $a \in L^s(\mu)$ and a constant $C$. If $u_n \to u$ in $L^r(\mu; E)$, then $H(\cdot, u_n) \to H(\cdot, u)$ in $L^s(\mu)$.

## Why it matters

It's the source of hemicontinuity of the MFG operators.

## Proof idea

Every subsequence has a further subsequence converging almost everywhere and dominated in $L^r$; continuity of $H$ in $v$ and dominated convergence give convergence in $L^s$ along it, so the whole sequence converges.

## Fidelity

Carathéodory conditions and the growth bound are stated almost everywhere, as in standard treatments. Measurability is almost-everywhere strong measurability, which for real values is a.e. measurability. Real exponents are used, so $r, s < \infty$ are implicit. This is the classical theorem of Krasnosel'skii on superposition operators. Ekeland and Témam (1999), Proposition IV.1.1, printed p. 77, proves the continuity: for a Carathéodory map on a Borel subset of $\mathbb{R}^n$ between Banach spaces, if the superposition maps $L^p$ into $L^r$, it's continuous there. They attribute it to Krasnosel'skii, Theorem 2.1, which also gives the mapping property from a growth bound like the one here; that reference isn't in `literature/`, so the mapping property is checked only by its proof. Compared with Ekeland and Témam, the measure here is any measure rather than Lebesgue measure on a Borel subset of $\mathbb{R}^n$, which section 14 of plan.md allows for $L^p$ estimates, the values are real, a special case of their Banach space $F$, and $E$ is any normed space: completeness isn't needed, and the composition is measurable because a member of $L^r$ is almost everywhere strongly measurable, so it's a limit of simple functions. Brezis (2011), Exercise 4.20, is the scalar case without dependence on $x$, on a finite measure space. Measurability here is almost-everywhere measurability, which for Lean is `AEStronglyMeasurable`; a Borel-measurable integrand satisfies it. The stationary and time-dependent papers both use the theorem to show that their operators are well defined and hemicontinuous. Because the Lean statement uses real exponents `r s : ℝ` inside `ENNReal.ofReal` and the real power `‖v‖ ^ (r / s)`, it has no $\infty$ endpoint as written (and substituting `0` for `⊤.toReal` would make `ENNReal.ofReal 0 = 0`, where `eLpNorm · 0 μ = 0` on measurable functions). Moreover, continuity into $L^\infty$ ($s = \infty$) fails even for uniformly bounded Carathéodory functions on $(0, 1)$ with Lebesgue measure (compare Ekeland and Témam 1999, Proposition IV.1.1, printed p. 77, which requires $1 \le r < \infty$ for the target space): $H(x, v) = \sin(v / x)$ satisfies $|H(x, v)| \le 1$, and $u_n(x) = 1/(n+1) \to 0 = u_0(x)$ in $L^\infty(0, 1)$, yet $\Vert H(\cdot, u_n) - H(\cdot, u_0)\Vert_{L^\infty(0, 1)} = \sup_{x \in (0, 1)} |\sin(1/((n+1)x))| = 1 \not\to 0$.

## References

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes that the superposition operator of a Carathéodory map g on Omega x E (Omega Borel in R^n with Lebesgue measure, E and F Banach) already maps L^p(Omega;E) into L^r(Omega;F), 1 <= p, r < infinity, and concludes norm continuity; it has no growth bound. Ours takes the growth bound |H| <= a + C|v|^(r/s) (which gives the mapping property, see Nemytskii-Lp) on any measure space with real values and E any normed abelian group, and concludes sequential continuity from L^r to L^s. Anchor: "following result of Krasnoselski".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Nemytskii`

**Lean:** `AnalysisBase.Lp.tendsto_nemytskii`, in `AnalysisBase.Lp.Nemytskii`

```lean
AnalysisBase.Lp.tendsto_nemytskii.{u_1, u_2} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {E : Type u_2} [NormedAddCommGroup E] {H : α → E → ℝ}
  (hmeas : ∀ (v : E), MeasureTheory.AEStronglyMeasurable (fun x => H x v) μ)
  (hcont : ∀ᵐ (x : α) ∂μ, Continuous (H x)) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) {a : α → ℝ}
  (ha : MeasureTheory.MemLp a (ENNReal.ofReal s) μ) {C : ℝ}
  (hgrowth : ∀ᵐ (x : α) ∂μ, ∀ (v : E), |H x v| ≤ a x + C * ‖v‖ ^ (r / s)) {u : ℕ → α → E}
  {u₀ : α → E} (hu : ∀ (n : ℕ), MeasureTheory.MemLp (u n) (ENNReal.ofReal r) μ)
  (hu₀ : MeasureTheory.MemLp u₀ (ENNReal.ofReal r) μ)
  (hlim :
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (u n - u₀) (ENNReal.ofReal r) μ) Filter.atTop
      (nhds 0)) :
  Filter.Tendsto
    (fun n => MeasureTheory.eLpNorm (fun x => H x (u n x) - H x (u₀ x)) (ENNReal.ofReal s) μ)
    Filter.atTop (nhds 0)
```

**Proof record:** [[Nemytskii-Continuous.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
