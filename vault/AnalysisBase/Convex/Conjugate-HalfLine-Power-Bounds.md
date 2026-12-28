---
type: "theorem"
title: "Positive-part power bounds for a half-line conjugate"
summary: "The conjugate of a power-growing cost on nonnegative densities has conjugate-power growth in the positive part of the dual variable."
tags: ["analysis", "convexity", "power-growth"]
aliases: []
lean: ["AnalysisBase.Convex.conjugate_halfLine_power_bounds"]
challenge: "Challenges.AnalysisBase.Convex.PowerConjugate"
task: "CONJUGATE-HALFLINE-POWER-BOUNDS"
sources: ["Ekeland"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $Z$ be any parameter set and $F:Z\times\mathbb R\to\mathbb R$. Suppose $q>1$,
$C>0$, $F(z,0)=0$ for every $z$, and, for every $z\in Z$ and $m\ge0$,
$$
C^{-1}m^q-C\le F(z,m)\le C(m^q+1).
$$
Extend each $F_z$ to an extended-real function by setting $\widetilde F_z(m)=F(z,m)$
for $m\ge0$ and $\widetilde F_z(m)=+\infty$ for $m<0$. Set $q'=q/(q-1)$ and
$s_+=\max(s,0)$. There is a constant $K>0$ such that, for every $z\in Z$ and
$s\in\mathbb R$,
$$
K^{-1}(s_+)^{q'}-K\le\widetilde F_z^*(s)\le K((s_+)^{q'}+1),
\qquad
\widetilde F_z^*(s)=\sup_{m\ge0}(sm-F(z,m)).
$$
Here $s$ represents the continuous linear functional $m\mapsto sm$, and the
[[Fenchel-Conjugate|conjugate]] and inequalities use extended-real values. No convexity,
continuity, measurability, or topology on $Z$ is assumed.

## Why it matters

Density costs are finite only for nonnegative densities. Their dual growth is therefore
controlled by the positive part of the dual variable, as required for the coupling
conjugate in the variational formulation.

## Proof idea

Apply the full-space bounds to the even extension $m\mapsto F(z,|m|)$. For $s\ge0$,
replacing $m$ by $|m|$ can only increase $sm$, so its conjugate equals the half-line
conjugate. For $s<0$, monotonicity bounds the conjugate by its value at zero.
Evaluation at $m=0$, using $F(z,0)=0$, gives a zero lower bound. The same constant
from the full-space estimates works in both ranges.

## Fidelity

The signature is exactly G2 of `GR_VARIATIONAL_PLAN.md`, with the namespace changed to
`AnalysisBase.Convex` and every binder retained. This comparison is derived from the
half-line supremum and source B1: Ekeland–Temam, I §4, printed p. 17, formulas (4.5)
and (4.7)–(4.9), and Proposition I.4.2 / Remark I.4.1, printed pp. 19–20.

Paper correspondence: Gomes–Ricciardi (2026), `final_version.tex`, lines 638–640 and
649–659. The plan recommends positive-part growth globally. For example, $F(m)=m^2/2$
on $m\ge0$, extended by $+\infty$ to $m<0$, has conjugate
$F^*(s)=(\max(s,0))^2/2$. This is zero for every $s\le0$, so growth in $|s|^{q'}$
from below cannot hold globally. The example also rules out global strict convexity;
see [[Conjugate-HalfLine-Threshold]]. No new bibliography key or definition is introduced.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerConjugate`

**Lean:** `AnalysisBase.Convex.conjugate_halfLine_power_bounds`, in `AnalysisBase.Convex.PowerConjugate`

```lean
AnalysisBase.Convex.conjugate_halfLine_power_bounds.{u_1} {Z : Type u_1} (F : Z → ℝ → ℝ) (q C : ℝ)
  (hq : 1 < q) (hC : 0 < C) (hzero : ∀ (z : Z), F z 0 = 0)
  (hbound : ∀ (z : Z) (m : ℝ), 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m ∧ F z m ≤ C * (m ^ q + 1)) :
  ∃ K,
    0 < K ∧
      ∀ (z : Z) (s : ℝ),
        ↑(K⁻¹ * max s 0 ^ (q / (q - 1)) - K) ≤
            AnalysisBase.Convex.conjugate (fun m => if 0 ≤ m then ↑(F z m) else ⊤)
              (s • ContinuousLinearMap.id ℝ ℝ) ∧
          AnalysisBase.Convex.conjugate (fun m => if 0 ≤ m then ↑(F z m) else ⊤)
              (s • ContinuousLinearMap.id ℝ ℝ) ≤
            ↑(K * (max s 0 ^ (q / (q - 1)) + 1))
```

**Proof record:** [[Conjugate-HalfLine-Power-Bounds.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
<!-- generated:end -->
