---
type: "theorem"
title: "Uniform power bounds for conjugates"
summary: "Uniform two-sided power growth transfers to the conjugate exponent without a convexity assumption."
tags: ["analysis", "convexity", "power-growth"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_power_bounds"]
challenge: "Challenges.AnalysisBase.Convex.PowerConjugate"
task: "CONJUGATE-POWER-BOUNDS"
sources: ["Ekeland"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $Z$ be any parameter set, $E$ a real normed space, and $H:Z\times E\to\mathbb R$.
Suppose $r>1$, $C>0$, and, for every $z\in Z$ and $x\in E$,
$$
C^{-1}\|x\|^r-C\le H(z,x)\le C(\|x\|^r+1).
$$
Put $r'=r/(r-1)$ and let $H_z^*$ be the [[Fenchel-Conjugate|Fenchel conjugate]] of
$x\mapsto H(z,x)$ on the continuous real dual $E^*$. There is a constant $K>0$ such
that, for every $z\in Z$ and $p\in E^*$,
$$
K^{-1}\|p\|^{r'}-K\le H_z^*(p)\le K(\|p\|^{r'}+1).
$$
Both inequalities are in the extended reals. No convexity, continuity, measurability,
or topology on the parameter set is assumed.

## Why it matters

A single constant controls the conjugates for all parameters. These estimates supply
finite dual costs and the dual exponent needed in Hamiltonian and action estimates.

## Proof idea

Taking a conjugate reverses pointwise inequalities. Compare $H_z$ with its upper and
lower power bounds, and use [[Conjugate-Norm-Rpow|normalized norm-power conjugacy]]
after scaling and adding constants. Enlarge the resulting positive constants to a
single $K$ that gives both asserted bounds.

## Fidelity

The signature is exactly G2 of `GR_VARIATIONAL_PLAN.md`, with the namespace changed to
`AnalysisBase.Convex` and every binder retained. This is a derived comparison, rather
than an assertion that the book states this parameterized theorem verbatim. Source B1
in the plan is Ekeland–Temam, I §4, printed p. 17, formulas (4.5) and (4.7)–(4.9), and
Proposition I.4.2 / Remark I.4.1, printed pp. 19–20: order reversal, scaling, translation,
and norm-power conjugacy.

Paper correspondence: Gomes–Ricciardi (2026), `final_version.tex`, lines 608–616 and
633–636. Convexity of the Hamiltonian is unnecessary for this growth comparison and
is consequently not an assumption. The full real normed-space statement is retained,
without a norm-attainment assumption. No new bibliography key or definition is introduced.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerConjugate`

**Lean:** `AnalysisBase.Convex.conjugate_power_bounds`, in `AnalysisBase.Convex.PowerConjugate`

```lean
AnalysisBase.Convex.conjugate_power_bounds.{u_1, u_2} {Z : Type u_1} {E : Type u_2}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Z → E → ℝ) (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
  (hbound : ∀ (z : Z) (x : E), C⁻¹ * ‖x‖ ^ r - C ≤ H z x ∧ H z x ≤ C * (‖x‖ ^ r + 1)) :
  ∃ K,
    0 < K ∧
      ∀ (z : Z) (p : StrongDual ℝ E),
        ↑(K⁻¹ * ‖p‖ ^ (r / (r - 1)) - K) ≤ AnalysisBase.Convex.conjugate (fun x => ↑(H z x)) p ∧
          AnalysisBase.Convex.conjugate (fun x => ↑(H z x)) p ≤ ↑(K * (‖p‖ ^ (r / (r - 1)) + 1))
```

**Proof record:** [[Conjugate-Power-Bounds.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
