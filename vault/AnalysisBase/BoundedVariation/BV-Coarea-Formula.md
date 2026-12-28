---
type: "theorem"
title: "The coarea formula for BV functions"
summary: "The variation of a BV function equals the integral of its superlevel-set variations, which are finite for almost every level."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_coarea_formula"]
challenge: "Challenges.AnalysisBase.BoundedVariation.Coarea"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$, let $\Omega\subseteq\mathbb R^d$ be open, and let
$u:\mathbb R^d\to\mathbb R$ belong to $BV(\Omega)$, with the Euclidean setting,
BV membership and variation $V_\Omega$ of [[Bounded-Variation]]. For $t\in\mathbb R$,
set $E_t=\{x\in\mathbb R^d:u(x)>t\}$ and denote its indicator by $\mathbf1_{E_t}$.
Then
$$
V_\Omega(\mathbf1_{E_t})<\infty
\quad\text{for Lebesgue-almost every }t\in\mathbb R,
$$
and
$$
V_\Omega(u)=\int_{\mathbb R}V_\Omega(\mathbf1_{E_t})\,dt,
$$
where the right-hand side is the extended nonnegative Lebesgue integral.

## Why it matters

The identity expresses the variation of a function through the geometry of its
superlevel sets. It transfers estimates for sets to BV functions and, together with
[[BV-Coarea-Converse]], characterizes BV membership among integrable functions by
integrated level-set variation.

## Proof idea

The signed layer-cake formula and Fubini give the inequality from variation to
integrated level-set variation. For the reverse inequality, first approximate a step
function smoothly to obtain the level-set estimate for smooth functions on bounded
open sets. Mollify the zero extension of $u$ on an interior exhaustion of $\Omega$,
using scales that give summable $L^1$ errors and do not increase the relevant variation.
The layer-cake identity for the $L^1$ error gives convergence of almost every level-set
indicator. Lower semicontinuity of variation and Fatou's lemma pass the smooth estimate
to $u$. Monotone convergence along the exhaustion gives the identity on $\Omega$.
[[BV-Level-Set-Perimeter-Measurable]] and finiteness of $V_\Omega(u)$ then give the
almost-everywhere finiteness assertion.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §5.5, Theorem 5.9(i), printed p. 212 (PDF p. 228), gives the coarea identity and
almost-everywhere finite perimeter. Lean expresses both masses by divergence suprema
from [[Bounded-Variation]], rather than by the measures $\|Du\|$ and $\|\partial E_t\|$.
It states an equality of extended nonnegative numbers on the given open domain, not
an equality of measures. The printed theorem also displays the single domain;
open-subdomain identities follow by restriction and a new application of the theorem.

There is a distinction from the source's literal finite-perimeter wording. Definition
5.1(ii), printed p. 194, requires $\mathbf1_E\in BV(\Omega)$ and thus includes
$L^1(\Omega)$ integrability. The Lean conclusion only asserts finite variation of
almost every indicator. On an unbounded domain this need not imply integrability:
for $u=0$ on $\Omega=\mathbb R$ and every $t<0$, the indicator is the constant one,
whose variation is zero but whose integral is infinite. The Statement therefore gives
the precise finite-variation assertion. On a domain of finite measure the bounded
indicators are integrable and this distinction disappears.

Functions are ambient representatives with arbitrary values outside $\Omega$; the
source writes its superlevel sets inside the domain. Restricted integration makes these
representations agree. All $d\in\mathbb N$ are allowed, including the zero-dimensional
case with zero divergence. BV membership supplies integrability of $u$; superlevel
indicators are bounded and almost everywhere measurable, so their compact-test
pairings are integrable even when the indicators themselves are not globally integrable.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.Coarea`

**Lean:** `AnalysisBase.BoundedVariation.bv_coarea_formula`, in `AnalysisBase.BoundedVariation.Coarea`

```lean
AnalysisBase.BoundedVariation.bv_coarea_formula {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω)
  {u : AnalysisBase.BoundedVariation.E d → ℝ} (hu : AnalysisBase.BoundedVariation.MemBV Ω u) :
  (∀ᵐ (t : ℝ), AnalysisBase.BoundedVariation.variation Ω ({x | t < u x}.indicator 1) < ⊤) ∧
    AnalysisBase.BoundedVariation.variation Ω u =
      ∫⁻ (t : ℝ), AnalysisBase.BoundedVariation.variation Ω ({x | t < u x}.indicator 1)
```

**Proof record:** [[BV-Coarea-Formula.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
