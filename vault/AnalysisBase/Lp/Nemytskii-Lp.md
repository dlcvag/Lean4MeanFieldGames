---
type: "theorem"
title: "Nemytskii operators map Lr into Ls"
summary: "A Caratheodory function with growth of order r/s composes Lr functions into Ls."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_nemytskii"]
challenge: "Challenges.AnalysisBase.Lp.Nemytskii"
task: "NEMYTSKII-LP"
sources: ["Ekeland"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space, let $E$ be a normed abelian group, such as a normed space or $\mathbb{Z}$, and let $1 \le r, s < \infty$. Let $H : \Omega \times E \to \mathbb{R}$ be such that $x \mapsto H(x, v)$ is almost everywhere measurable for each $v$, $v \mapsto H(x, v)$ is continuous for almost every $x$, and, for almost every $x$ and all $v$, $|H(x, v)| \le a(x) + C |v|^{r/s}$, with $a \in L^s(\mu)$ and a constant $C$. If $u \in L^r(\mu; E)$, then $x \mapsto H(x, u(x))$ is in $L^s(\mu)$.

## Why it matters

It's what makes the MFG operators well defined on Lebesgue spaces.

## Proof idea

Measurability by approximating $u$ with simple functions and using continuity in $v$; then the growth bound and Minkowski's inequality.

## Fidelity

Carathéodory conditions and the growth bound are stated almost everywhere, as in standard treatments. Measurability is almost-everywhere strong measurability, which for real values is a.e. measurability. Real exponents are used, so $r, s < \infty$ are implicit. This is the classical theorem of Krasnosel'skii on superposition operators. Ekeland and Témam (1999), Proposition IV.1.1, printed p. 77, proves the continuity: for a Carathéodory map on a Borel subset of $\mathbb{R}^n$ between Banach spaces, if the superposition maps $L^p$ into $L^r$, it's continuous there. They attribute it to Krasnosel'skii, Theorem 2.1, which also gives the mapping property from a growth bound like the one here; that reference isn't in `literature/`, so the mapping property is checked only by its proof. Compared with Ekeland and Témam, the measure here is any measure rather than Lebesgue measure on a Borel subset of $\mathbb{R}^n$, which section 14 of plan.md allows for $L^p$ estimates, the values are real, a special case of their Banach space $F$, and $E$ is any normed space: completeness isn't needed, and the composition is measurable because a member of $L^r$ is almost everywhere strongly measurable, so it's a limit of simple functions. Brezis (2011), Exercise 4.20, is the scalar case without dependence on $x$, on a finite measure space. Measurability here is almost-everywhere measurability, which for Lean is `AEStronglyMeasurable`; a Borel-measurable integrand satisfies it. The stationary and time-dependent papers both use the theorem to show that their operators are well defined and hemicontinuous.

## References

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the printed proposition, attributed to Krasnoselski, assumes a Carathéodory superposition operator already maps L^p(Omega;E) into L^r(Omega;F), for finite exponents at least one, and proves norm continuity; it does not state a growth-bound criterion for the mapping property. Ours proves membership from |H| <= a + C|v|^(r/s), with a in L^s, finite r,s >= 1, a.e. section hypotheses, any measure space, real output and any normed abelian input group. The printed setting is Lebesgue measure on a Borel subset of R^n and Banach input/output spaces. Anchor: "following result of Krasnoselski".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Nemytskii`

**Lean:** `AnalysisBase.Lp.memLp_nemytskii`, in `AnalysisBase.Lp.Nemytskii`

```lean
AnalysisBase.Lp.memLp_nemytskii.{u_1, u_2} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {E : Type u_2} [NormedAddCommGroup E] {H : α → E → ℝ}
  (hmeas : ∀ (v : E), MeasureTheory.AEStronglyMeasurable (fun x => H x v) μ)
  (hcont : ∀ᵐ (x : α) ∂μ, Continuous (H x)) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) {a : α → ℝ}
  (ha : MeasureTheory.MemLp a (ENNReal.ofReal s) μ) {C : ℝ}
  (hgrowth : ∀ᵐ (x : α) ∂μ, ∀ (v : E), |H x v| ≤ a x + C * ‖v‖ ^ (r / s)) {u : α → E}
  (hu : MeasureTheory.MemLp u (ENNReal.ofReal r) μ) :
  MeasureTheory.MemLp (fun x => H x (u x)) (ENNReal.ofReal s) μ
```

**Proof record:** [[Nemytskii-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
