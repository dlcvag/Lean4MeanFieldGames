---
type: "theorem"
title: "Conjugate of a normalized norm power"
summary: "The conjugate of the normalized r-th power of a norm is the normalized conjugate power of the dual norm."
tags: ["analysis", "convexity", "power-growth"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_norm_rpow"]
challenge: "Challenges.AnalysisBase.Convex.PowerConjugate"
task: "CONJUGATE-NORM-RPOW"
sources: ["Ekeland"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $E$ be a real normed space, let $r>1$, and put $r'=r/(r-1)$. For every
continuous real linear functional $p\in E^*$, the [[Fenchel-Conjugate|Fenchel conjugate]]
of $x\mapsto \|x\|^r/r$ satisfies
$$
\left(\frac{\|\cdot\|^r}{r}\right)^*(p)
=\sup_{x\in E}\left(p(x)-\frac{\|x\|^r}{r}\right)
=\frac{\|p\|^{r'}}{r'}.
$$
The conjugate takes values in the extended reals, and the displayed value is finite.
Neither completeness of $E$ nor attainment of the norm of $p$ is assumed.

## Why it matters

The formula gives the basic comparison function for [[Conjugate-Power-Bounds|dual power growth estimates]], including Hamiltonian and Lagrangian growth in variational MFG problems.

## Proof idea

Young's inequality and the operator norm estimate give the upper bound. For the reverse
bound, write the finite conjugate as $B$ and put $t=\|p\|^{r'/r}$. Evaluate its defining
supremum at $t x$ and $-t x$ for every unit vector $x$. The resulting estimates imply
$t\|p\|\le B+t^r/r$ by the definition of the operator norm. The equality case of Young's
inequality gives $t\|p\|=t^r/r+\|p\|^{r'}/r'$. This argument does not choose a vector
at which $p$ attains its norm, and also covers the zero space and zero functional.

## Fidelity

The signature is exactly G2 of `GR_VARIATIONAL_PLAN.md`, with the namespace changed to
`AnalysisBase.Convex` and every binder retained. The plan's source B1 is Ekeland–Temam,
I §4, printed p. 17, formulas (4.5) and (4.7)–(4.9), and Proposition I.4.2 / Remark I.4.1,
printed pp. 19–20, for norm-power conjugacy and its elementary transformations.

Paper correspondence: Gomes–Ricciardi (2026), `final_version.tex`, lines 634–640.
This is the abstract norm-power ingredient, with continuous dual norm in place of the
paper's Euclidean norm. It requires no norm-attaining functional hypothesis. No new
bibliography key or definition is introduced.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerConjugate`

**Lean:** `AnalysisBase.Convex.conjugate_norm_rpow`, in `AnalysisBase.Convex.PowerConjugate`

```lean
AnalysisBase.Convex.conjugate_norm_rpow.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (r : ℝ) (hr : 1 < r) (p : StrongDual ℝ E) :
  AnalysisBase.Convex.conjugate (fun x => ↑(‖x‖ ^ r / r)) p = ↑(‖p‖ ^ (r / (r - 1)) / (r / (r - 1)))
```

**Proof record:** [[Conjugate-Norm-Rpow.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
