---
type: "theorem"
title: "Norm bound for the vector-valued Lp pairing"
summary: "A vector field in the conjugate Lp space defines a bounded functional with norm at most its Lp norm."
tags: ["analysis", "lp-spaces", "duality"]
aliases: []
lean: ["AnalysisBase.Lp.norm_inner_lpPairing_le"]
challenge: "Challenges.AnalysisBase.Lp.VectorPairing"
task: "NORM-INNER-LPPAIRING-LE"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $(\Omega,\mu)$ be any measure space and $E$ a real inner product space, not necessarily
complete. Let $p,q\in[1,\infty]$ be Hölder conjugate exponents, so $1/p+1/q=1$ with
$1/\infty=0$. For every $g\in L^q(\mu;E)$, the native bounded linear functional
$$
F_g:L^p(\mu;E)\longrightarrow\mathbb R,\qquad
F_g(f)=\int_\Omega\langle g(x),f(x)\rangle\,d\mu(x)
$$
satisfies $\|F_g\|\leq\|g\|_{L^q}$.

## Why it matters

Vector coefficients of weak spatial derivatives define genuine dual elements, with the norm
control needed to assemble the Gomes–Üçer operator and its regularization.

## Proof idea

Mathlib's continuous bilinear Hölder map sends $(g,f)$ to the integrable scalar inner product.
The Bochner integral has norm at most the $L^1$ norm, and the inner-product bilinear map has
operator norm at most one. Taking the operator norm in $f$ proves the estimate.
This follows the existing scalar pairing proof in `AnalysisBase.Lp.norm_lpPairing_le`.

## Fidelity

The source is Gomes–Üçer (2026), `main.tex` lines 1472–1485 (integrability and boundedness of
the coefficient pairings) and 1516–1517 (the regularized operator), as recorded in
`GU_EARLY_PLAN.md`, section 10, deliverable B1. The plan gives no separate book line reference
for B1. This is a reusable abstract bound extracted from that application, not a separately
numbered theorem of the paper. It allows arbitrary measures and real inner product spaces,
including endpoint conjugate exponents; no finite-measure or completeness assumption is added.

The formal statement is the plan's exact B1 signature renamed into `AnalysisBase.Lp`.
The functional is Mathlib's `(innerSL ℝ).lpPairing`, so integrability and bounded linearity
come from the native construction. There is no appeal to the default value of an undefined
integral and no claim of norm equality or representation of every dual functional.

## References

- [@gomesExistenceStructureFirstOrder2026, Proposition 3.2, proof, p. 24] variant: the paper uses only that the regularization terms $|D\upsilon|^{\gamma-2} D\upsilon \cdot D\nu$ are integrable by H\"older's inequality with conjugate exponents (and, in Proposition 3.1 on p. 23, the same for the flux pairing). Ours is the abstract norm bound $\Vert F_g \Vert \le \Vert g \Vert_{L^q}$ for the vector pairing on any measure space, for every pair of Hölder conjugate exponents including the endpoints, and a real inner product space. The paper states no such bound. Anchor: "Hölder's inequality with conjugate exponents".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.VectorPairing`

**Lean:** `AnalysisBase.Lp.norm_inner_lpPairing_le`, in `AnalysisBase.Lp.VectorPairing`

```lean
AnalysisBase.Lp.norm_inner_lpPairing_le.{u_1, u_2} {Ω : Type u_1} {E : Type u_2} [MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ENNReal}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (g : ↥(MeasureTheory.Lp E q μ)) :
  ‖(ContinuousLinearMap.lpPairing μ q p (innerSL ℝ)) g‖ ≤ ‖g‖
```

**Proof record:** [[Norm-Inner-LpPairing-Le.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
