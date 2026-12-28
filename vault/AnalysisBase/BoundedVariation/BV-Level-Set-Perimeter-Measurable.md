---
type: "theorem"
title: "Measurability of superlevel-set perimeter"
summary: "The variation of the superlevel-set indicator of a BV function is Borel measurable as a function of the level."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_levelSet_perimeter_measurable"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Coarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let
$u:\mathbb R^d\to\mathbb R$ belong to $BV(\Omega)$, with the Euclidean setting,
BV membership and variation $V_\Omega$ of [[Bounded-Variation]]. For each $t\in\mathbb R$,
write $E_t=\{x\in\mathbb R^d:u(x)>t\}$ and let $\mathbf1_{E_t}$ be its indicator.
Then the function
$$
\mathbb R\longrightarrow[0,\infty],\qquad
t\longmapsto V_\Omega(\mathbf1_{E_t})
$$
is Borel measurable.

## Why it matters

Measurability permits integration of the level-set variations in [[BV-Coarea-Formula]]
and the use of Fatou's lemma when passing from smooth functions to BV functions.

## Proof idea

For each compactly supported unit $C^1$ test field, dominated convergence makes its
pairing with $\mathbf1_{E_t}$ right-continuous in $t$. If the supremum of these pairings
exceeds a threshold at $t$, one test field witnesses the inequality throughout some
interval $[t,t+\delta)$. Every subset of $\mathbb R$ with this property is its interior
plus a countable set, hence Borel. Apply this observation to every strict upper-level
set of $t\mapsto V_\Omega(\mathbf1_{E_t})$.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §5.5, Lemma 5.1, printed p. 212 (PDF p. 228), states Lebesgue measurability.
Lean's conclusion is the stronger Borel measurability of an extended nonnegative-valued
function. Its proof uses right-continuity of individual test pairings, rather than the
source's countable dense family of test fields.

The source writes the relative perimeter as $\|\partial E_t\|(\Omega)$; Lean uses the
divergence supremum $V_\Omega(\mathbf1_{E_t})$ directly. It does not construct a perimeter
measure or assert that every indicator is integrable. The ambient representative and
test-field conventions are those of [[Bounded-Variation]]: only values on $\Omega$
contribute, so using the ambient superlevel set gives the same pairings as intersecting
it with $\Omega$. Dimensions include $d=0$, where the divergence and variation vanish.
The source's standing openness convention is on printed p. 193.

The printed lemma concerns the single domain $\Omega$. Applying it on an open subset
gives the corresponding local statement; no separate open-subset quantifier is present
in this Lean declaration. The proof's private measurability lemma needs only almost
everywhere measurability of $u$, but the public contract retains openness and BV
membership exactly as stated above.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Coarea`

**Lean:** `AnalysisBase.BoundedVariation.bv_levelSet_perimeter_measurable`, in `AnalysisBase.BoundedVariation.Coarea`

```lean
AnalysisBase.BoundedVariation.bv_levelSet_perimeter_measurable {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ} (hu : AnalysisBase.BoundedVariation.MemBV Ω u) :
  Measurable fun t => AnalysisBase.BoundedVariation.variation Ω ({x | t < u x}.indicator 1)
```

**Proof record:** [[BV-Level-Set-Perimeter-Measurable.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
