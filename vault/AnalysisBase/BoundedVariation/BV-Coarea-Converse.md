---
type: "theorem"
title: "The converse coarea theorem for BV functions"
summary: "An integrable function belongs to BV when the integral of its superlevel-set variations is finite."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_coarea_converse"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Coarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let
$u:\mathbb R^d\to\mathbb R$ be Lebesgue integrable on $\Omega$. Use the Euclidean
setting, variation $V_\Omega$ and BV membership of [[Bounded-Variation]], and set
$E_t=\{x\in\mathbb R^d:u(x)>t\}$ for $t\in\mathbb R$. If
$$
\int_{\mathbb R}V_\Omega(\mathbf1_{E_t})\,dt<\infty,
$$
where $\mathbf1_{E_t}$ is the indicator and the integral is the extended nonnegative
Lebesgue integral, then $u\in BV(\Omega)$.

## Why it matters

Together with [[BV-Coarea-Formula]], this gives a criterion for bounded variation
using superlevel sets, useful when their geometry is known before the derivative of
the function is constructed.

## Proof idea

Use the signed layer-cake identity
$$
u(x)=\int_{\mathbb R}
\bigl(\mathbf1_{E_t}(x)-\mathbf1_{(-\infty,0)}(t)\bigr)\,dt.
$$
For a compactly supported unit $C^1$ test field $\varphi$, the $L^1$ hypothesis
justifies Fubini after multiplication by $\operatorname{div}\varphi$. The constant
correction integrates to zero in space because $\int_\Omega\operatorname{div}\varphi=0$.
Bound each level-set pairing by its variation and take the supremum over test fields:
$$
V_\Omega(u)\leq\int_{\mathbb R}V_\Omega(\mathbf1_{E_t})\,dt.
$$
The assumed finite bound, together with integrability of $u$, is exactly BV membership.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §5.5, Theorem 5.9(ii), printed p. 212 (PDF p. 228), states this converse; its
layer-cake proof begins on printed p. 213. Openness is the chapter's standing convention
on printed p. 193. The $L^1$ hypothesis and the finiteness assumption are both retained.
The conclusion is BV membership alone; the equality of variations is the separate
[[BV-Coarea-Formula]].

Lean uses the extended nonnegative divergence supremum
$V_\Omega(\mathbf1_{E_t})$ in place of the source's perimeter mass
$\|\partial E_t\|(\Omega)$. It does not assume global integrability of the indicators
or introduce a perimeter measure. Integrability of $u$ supplies almost everywhere
measurability; a private lemma in the proof module then establishes Borel measurability
of the level-set variation even before BV membership is known. Thus no separate
measurability hypothesis is added to the contract.

The ambient representative and test-field conventions are those of [[Bounded-Variation]].
Only values on $\Omega$ enter the restricted integrals, so ambient superlevel sets agree
there with the source's sets inside $\Omega$. Dimensions include $d=0$, where variation
vanishes. The explicit $L^1$ assumption and compactly supported test divergences ensure
that the signed pairings used in the proof are genuinely integrable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Coarea`

**Lean:** `AnalysisBase.BoundedVariation.bv_coarea_converse`, in `AnalysisBase.BoundedVariation.Coarea`

```lean
AnalysisBase.BoundedVariation.bv_coarea_converse {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ}
  (hu : MeasureTheory.Integrable u (MeasureTheory.volume.restrict Ω))
  (hper : ∫⁻ (t : ℝ), AnalysisBase.BoundedVariation.variation Ω ({x | t < u x}.indicator 1) < ⊤) :
  AnalysisBase.BoundedVariation.MemBV Ω u
```

**Proof record:** [[BV-Coarea-Converse.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
