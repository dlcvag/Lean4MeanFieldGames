---
type: "theorem"
title: "Functions of $W^{1,p}(\\Omega)\\cap C(\\overline\\Omega)$ vanishing on the boundary"
summary: "On a bounded Lipschitz domain and for 1 ≤ p < ∞, a function of W^{1,p}(Ω) that is continuous on the closure of Ω lies in W^{1,p}_0(Ω) if and only if it vanishes at every boundary point."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "boundary-values"]
aliases: ["Theorem 9.17 of Brezis"]
lean: ["AnalysisBase.Sobolev.mem_w1p0Submodule_iff_forall_frontier_eq_zero"]
challenge: "Challenges.AnalysisBase.Sobolev.BrezisZeroTrace"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]) and let $1\le p\lt\infty$. Let $u\in W^{1,p}(\Omega)$ ([[Sobolev-Spaces-Open-Sets]])
agree almost everywhere in $\Omega$ with a function $f$ that is continuous on $\overline\Omega$. Then
$$u\in W^{1,p}_0(\Omega)\iff f(z)=0\ \text{ for every }z\in\partial\Omega .$$

## Why it matters

It identifies the abstract space $W^{1,p}_0(\Omega)$ (closure of the test functions) with the
functions vanishing on the boundary in the elementary pointwise sense, whenever that sense is
available, that is, for continuous functions (for instance for $p>N$, by Morrey's theorem). It
justifies reading homogeneous Dirichlet conditions pointwise in the variational formulation.

## Proof idea

Brezis proves (i) ⇒ (ii) by cutting $u$ off near the zero set with $G(nu)/n$, $G\in C^1$ vanishing
for $|t|\le1$ and equal to $t$ for $|t|\ge2$, then multiplying by a cut-off and regularizing in a
chart ([[Chain-Rule-W1p]]); and (ii) ⇒ (i) by flattening the boundary and integrating the
derivative along vertical segments. The Lean proof of (i) ⇒ (ii) is closer to Brezis's: it is TauCeti's
`W1p.mem_w1p0Submodule_of_continuousOn_closure`, reached through the interface layer
(`w1p_mem_w1p0Submodule_of_continuousOn_closure`), which truncates $f$ near the zero set and
cuts it off, and needs no regularity of $\partial\Omega$. The proof of (ii) ⇒ (i) uses the trace
operator of [[Lipschitz-Domain-Trace]]: by [[Lipschitz-Domain-Zero-Trace]], $u\in W^{1,p}_0$ gives
a zero trace, the trace of the continuous $f$ is $f|_{\partial\Omega}$, so $f$ vanishes
$\sigma$-almost everywhere on $\partial\Omega$; every ball centred at a boundary point has positive
surface measure (proved from the graph chart), so the continuous $f$ vanishes at every boundary point.

## Fidelity

Source: Brezis (2011), Section 9.4, Theorem 9.17, printed p. 288, proof pp. 288–289. Differences:

- **Domain.** The theorem is stated for bounded open sets with Lipschitz boundary; Brezis has
  $\Omega$ of class $C^1$, bounded or not. Unbounded sets are not covered. Brezis's Remark 19 says
  that (i) ⇒ (ii) does not use the smoothness of $\Omega$; this is available in Lean for every
  bounded open $\Omega$ and $1\le p\lt\infty$ as `mem_w1p0Submodule_of_forall_frontier_eq_zero`
  (no boundary hypothesis). The direction (ii) ⇒ (i) uses the Lipschitz boundary.
- **Hypothesis on $u$.** Brezis: $u\in W^{1,p}(\Omega)\cap C(\overline\Omega)$. Lean: $u\in
  W^{1,p}(\Omega)$ with a function $f$ continuous on $\overline\Omega$ and equal to $u$ almost
  everywhere; "$u=0$ on $\partial\Omega$" is $f=0$ at every point of `frontier Ω`.
- **Range of $p$.** $1\le p<\infty$, as in Brezis. At $p=\infty$ the statement fails, see
  [[Lipschitz-Domain-Zero-Trace]].
- **$W^{1,p}_0$.** Brezis defines it as the closure of $C^1_c(\Omega)$; TauCeti's is the closure of
  the smooth compactly supported functions. They coincide (Brezis's Remark 18, printed p. 287).

**Junk values and vacuity.** The hypotheses are satisfiable (for example $u=0$, $f=0$). Both sides
of the equivalence are nontrivial: take $f=1$ on a ball for the failure of the right side, and
$f=\mathrm{dist}(\cdot,\partial\Omega)$ for its truth.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BrezisZeroTrace`

**Lean:** `AnalysisBase.Sobolev.mem_w1p0Submodule_iff_forall_frontier_eq_zero`, in `AnalysisBase.Sobolev.BrezisZeroTrace`

```lean
AnalysisBase.Sobolev.mem_w1p0Submodule_iff_forall_frontier_eq_zero {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} {p : ENNReal} [Fact (1 ≤ p)]
  (hb : Bornology.IsBounded ↑Ω) (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) (hp : p ≠ ⊤)
  (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p))
  {f : AnalysisBase.Domains.Ambient (n + 1) → ℝ} (hf : ContinuousOn f (closure ↑Ω))
  (huf : ↑↑(TauCeti.W1p.value u) =ᵐ[MeasureTheory.volume.restrict ↑Ω] f) :
  u ∈ AnalysisBase.Sobolev.w1p0Submodule MeasureTheory.volume Ω p ↔ ∀ z ∈ frontier ↑Ω, f z = 0
```

**Proof record:** [[Zero-Trace-Continuous-Functions.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
