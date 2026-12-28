---
type: "theorem"
title: "Lasry–Lions monotonicity implies antitonicity in density"
summary: "If a Hamiltonian pair is Lasry–Lions monotone, then the Hamiltonian is nonincreasing in positive density."
tags: ["mfg", "uniqueness", "monotonicity"]
aliases: []
lean: ["MFG.Uniqueness.lasryLions_antitone_in_m"]
challenge: "Challenges.MFG.Uniqueness.LasryLionsMonotone"
sources: ["ferreiraSolvingMeanFieldGames2025", "gomesExistenceStructureFirstOrder2026"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $D_p H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$. Suppose $(H, D_p H)$ satisfies the [[Lasry-Lions-Monotone-Condition|Lasry–Lions monotonicity condition]]. Then for all $x, p \in \mathbb{R}^d$ and all real numbers $m_1, m_2$ with $0 < m_1$, $0 < m_2$, and $m_1 \le m_2$,
$$
H(x, p, m_2) \le H(x, p, m_1).
$$

## Why it matters

It isolates the density-monotonicity slice of the coupled Lasry–Lions condition, showing that higher density cannot increase the Hamiltonian at fixed position and momentum.

## Proof idea

Take $p_1 = p_2 = p$ in the Lasry–Lions monotonicity inequality so that the momentum sum vanishes, leaving $(-H(x, p, m_1) + H(x, p, m_2))(m_1 - m_2) \ge 0$; dividing by $m_1 - m_2 < 0$ when $m_1 < m_2$ yields $H(x, p, m_2) \le H(x, p, m_1)$.

## Fidelity

Sources: Ferreira–Gomes–Üçer (2025), Remark 2.2, printed p. 8; Gomes–Üçer (2026), Remark 2.1, printed p. 11.

The Lean statement restricts to positive densities `0 < m₁` and `0 < m₂` (matching `IsLasryLionsMonotone`) and does not require `DpH` to be the gradient of `H`. Vacuity check: no `fderiv`, integral, or division occurs; the hypothesis `IsLasryLionsMonotone H DpH` is satisfiable (for example, `H = 0` and `DpH = 0`). The challenge `Challenges.MFG.Uniqueness.LasryLionsMonotone` states this theorem. The predicate `IsLasryLionsMonotone` now lives in `MFG.Spec.Uniqueness.Basic`, as logged in `docs/SPEC_CHANGES.md`.

**Scope: a pointwise case of the sources' almost-everywhere condition.** In both sources the Lasry–Lions inequality is assumed only almost everywhere in the location variable: for almost every $x$ in Ferreira–Gomes–Üçer (Assumption `onH.monotone` and Remark 2.2), and for almost every $(t,x)$ in Gomes–Üçer (Assumption `onH.monotone` and Remark 2.1). The hypothesis here, `IsLasryLionsMonotone H DpH`, asks for the inequality at every $x$, so this note proves a pointwise case: it applies to a Hamiltonian that satisfies the condition at every point, and says nothing about one that satisfies it only outside a null set. For example, on the torus take $d=1$, $H(x,p,m)=-m$ for $x\ne0$, $H(0,p,m)=m$ and $D_pH=0$: the sources' hypothesis holds, the inequality fails at $x=0$ with $p_1=p_2$, $m_1=1$, $m_2=2$, and the all-point hypothesis of this note is not met. The conclusion is therefore the sources' remark only at points where the condition holds. It is a restricted case in the sense of section 7 of `plan.md`, and the source's almost-everywhere statement has no note of its own yet.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.LasryLionsMonotone`

**Lean:** `MFG.Uniqueness.lasryLions_antitone_in_m`, in `MFG.Uniqueness.LasryLionsMonotone`

```lean
MFG.Uniqueness.lasryLions_antitone_in_m {d : ℕ}
  {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  (hLL : MFG.Uniqueness.IsLasryLionsMonotone H DpH) (x p : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ℝ}
  (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hle : m₁ ≤ m₂) : H x p m₂ ≤ H x p m₁
```

**Proof record:** [[Lasry-Lions-Antitone-In-Density.proof]]

## Lean dependencies

- [[Lasry-Lions-Monotone-Condition]]
<!-- generated:end -->
