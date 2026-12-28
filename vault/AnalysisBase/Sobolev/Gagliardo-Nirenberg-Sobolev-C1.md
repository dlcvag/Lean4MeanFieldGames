---
type: "theorem"
title: "Gagliardo–Nirenberg–Sobolev inequality for compactly supported $C^1$ functions"
summary: "The critical Lebesgue norm of a compactly supported C¹ function is controlled by the Lebesgue norm of its derivative."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a natural number and let $1 \le p < n$. Set
$$
p^* = \frac{np}{n-p}.
$$
There is a real constant $C>0$, depending only on $n$ and $p$, such that every
continuously differentiable function $u:\mathbb R^n\to\mathbb R$ with compact
topological support satisfies
$$
\|u\|_{L^{p^*}(\mathbb R^n)} \le C\|Du\|_{L^p(\mathbb R^n)}.
$$
Here topological support means $\overline{\{x:u(x)\ne0\}}$, all norms use Lebesgue
measure, and $Du(x)$ is the Fréchet derivative with its operator norm for the
Euclidean norm on $\mathbb R^n$. For real-valued $u$, this is the Euclidean norm
of the gradient.

## Why it matters

This is the critical exponent estimate behind [[Sobolev-Bounded-Support-C1]] and
[[Sobolev-Interpolated-C1]]. It supplies the classical compactly supported case
needed before extending Sobolev estimates to weakly differentiable functions.

## Proof idea

Apply Mathlib's `eLpNorm_le_eLpNorm_fderiv_of_eq` on Euclidean space. Convert the
extended nonnegative exponent to a finite nonnegative exponent and verify
$1/p^*=1/p-1/n$. Increase Mathlib's nonnegative constant by one to obtain a
strictly positive real constant.

## Fidelity

Evans (2010), §5.6.1, Theorem 1, printed p. 277, states the compactly supported
$C^1$ inequality. Brezis (2011), Theorem 9.9, printed p. 278, states its extension
to $W^{1,p}(\mathbb R^n)$; the present declaration covers only globally $C^1$
functions with compact support, not arbitrary Sobolev equivalence classes.

Lean represents $\mathbb R^n$ by `EuclideanSpace ℝ (Fin n)` and the derivative by
`fderiv ℝ u`, valued in continuous linear maps. Its operator norm equals the
Euclidean gradient norm. Exponents and `eLpNorm` values lie in $[0,\infty]$;
$1\le p<n$ forces $n\ge2$ and finite $p$ and $p^*$, with a strictly positive
denominator $n-p$. Continuous differentiability and compact support make the
norms finite and ensure that `fderiv` is the actual derivative. Thus no junk
derivative or infinite right-hand side is needed for the estimate. The constant
is asserted to exist uniformly in $u$; no optimal value is asserted. There are
no project-defined predicates in the signature.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`

**Lean:** `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

```lean
AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1 {n : ℕ} {p : ENNReal} (hp : 1 ≤ p)
  (hpn : p < ↑n) :
  ∃ C,
    0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u →
          HasCompactSupport u →
            MeasureTheory.eLpNorm u (↑n * p / (↑n - p)) MeasureTheory.volume ≤
              ENNReal.ofReal C * MeasureTheory.eLpNorm (fderiv ℝ u) p MeasureTheory.volume
```

**Proof record:** [[Gagliardo-Nirenberg-Sobolev-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
