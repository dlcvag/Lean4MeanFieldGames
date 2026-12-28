---
type: "theorem"
title: "One-dimensional Sobolev functions and absolute continuity"
summary: "A prescribed locally Lp weak derivative is equivalent to an absolutely continuous representative with that classical derivative almost everywhere."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous"]
challenge: "Challenges.AnalysisBase.Sobolev.SobolevLines"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude", "codex"]
---

## Statement

Let $1 \le p \le \infty$ and let $u,g:\mathbb{R}\to\mathbb{R}$ belong to
$L^p_{\mathrm{loc}}(\mathbb{R})$: both functions belong to $L^p(K)$ for every compact
$K\subseteq\mathbb{R}$, with respect to restricted Lebesgue measure. Then
$$
\int_{\mathbb{R}}u(t)\varphi'(t)\,dt
=-\int_{\mathbb{R}}g(t)\varphi(t)\,dt
\qquad\text{for every }\varphi\in C_c^1(\mathbb{R})
$$
if and only if there exists $v:\mathbb{R}\to\mathbb{R}$ such that $u=v$
Lebesgue-almost everywhere, $v$ is absolutely continuous on $[a,b]$ for every
$a,b\in\mathbb{R}$ with $a\le b$, and the classical derivative $v'(t)$ exists and equals
$g(t)$ for Lebesgue-almost every $t\in\mathbb{R}$. Here $C_c^1$ denotes the continuously
differentiable functions with compact support.

## Why it matters

This connects the weak derivative used in Sobolev spaces to a representative on which the
fundamental theorem of calculus and integration by parts apply. The corresponding directional
statement in higher dimensions is [[Sobolev-Restricted-To-Lines]].

## Proof idea

Set $P(t)=\int_0^t g(s)\,ds$. Local integrability of $g$ makes $P$ absolutely continuous
on every compact interval, with derivative $g$ almost everywhere. If $g$ is the weak derivative
of $u$, then $u-P$ has zero weak derivative. Testing against primitives of smooth functions
of integral zero shows that $u-P$ is almost everywhere a constant $c$. Take $v=c+P$.
Conversely, integration by parts for $v$ and a compactly supported test function gives the
weak derivative identity, which is unchanged when $v$ is replaced by $u$ almost everywhere.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015),
Section 4.9.1, Theorem 4.20, printed p. 188 (PDF p. 204), is the source. Its forward direction
identifies the precise representative $u^*$ as locally absolutely continuous; its converse
assumes an almost-everywhere equal locally absolutely continuous representative with locally
$L^p$ derivative and concludes membership in $W^{1,p}_{\mathrm{loc}}(\mathbb{R})$.

The Lean declaration fixes both $u$ and a candidate derivative $g$, assumes that both are
locally $L^p$, and gives an equivalence between the weak derivative identity and existence of
a representative with classical derivative equal to this $g$ almost everywhere. The source
proof also establishes that derivative identification. Lean does not identify its witness
with the precise representative, so this contract does not include that part of the printed
theorem. The real-valued setting, whole real line, local absolute continuity
and $C_c^1$ tests agree with the source.

Local $L^p$ membership is written directly as Mathlib's `MemLp` for Lebesgue measure restricted
to every compact set. Absolute continuity uses `AbsolutelyContinuousOnInterval`, and
`HasDerivAt` asserts existence of the derivative as well as its value. No project definition
occurs in the signature. Since $p\ge1$, the hypotheses imply local integrability; compact
support makes both test pairings integrable. The $C^1$ test hypothesis makes `deriv` an actual
derivative. Thus neither the integrals nor the derivative rely on a default zero value.

The source states Theorem 4.20 for $1\le p<\infty$, and its proof mollifies and uses convergence in $W^{1,p}_{\mathrm{loc}}$, which fails at $p=\infty$. The endpoint $p=\infty$ is ours: the Lean statement has no hypothesis $p\ne\infty$, and the exponent now lies in $[1,\infty]$. It follows from the case $p=1$, where the source applies, because the statement uses only local integrability and $L^\infty_{\mathrm{loc}}\subset L^1_{\mathrm{loc}}$ (the conclusion mentions neither $p$ nor any $L^p$ norm), and the Lean proof never uses a bound on $p$ beyond $p\ge1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevLines`

**Lean:** `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous`, in `AnalysisBase.Sobolev.SobolevLines`

```lean
AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous {p : ENNReal} (hp : 1 ≤ p)
  {u g : ℝ → ℝ}
  (hu : ∀ (K : Set ℝ), IsCompact K → MeasureTheory.MemLp u p (MeasureTheory.volume.restrict K))
  (hg : ∀ (K : Set ℝ), IsCompact K → MeasureTheory.MemLp g p (MeasureTheory.volume.restrict K)) :
  (∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ (t : ℝ), u t * deriv φ t = -∫ (t : ℝ), g t * φ t) ↔
    ∃ v,
      u =ᵐ[MeasureTheory.volume] v ∧
        (∀ (a b : ℝ), a ≤ b → AbsolutelyContinuousOnInterval v a b) ∧
          ∀ᵐ (t : ℝ), HasDerivAt v (g t) t
```

**Proof record:** [[Sobolev-One-Variable-Absolutely-Continuous.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
