---
type: "theorem"
title: "Lasry–Lions monotonicity implies momentum-gradient monotonicity"
summary: "If a Hamiltonian pair is Lasry–Lions monotone, then its momentum-gradient field is monotone in momentum at every positive density."
tags: ["mfg", "uniqueness", "monotonicity"]
aliases: []
lean: ["MFG.Uniqueness.lasryLions_dpH_monotone_in_p"]
challenge: "Challenges.MFG.Uniqueness.LasryLionsMonotone"
sources: ["ferreiraSolvingMeanFieldGames2025", "gomesExistenceStructureFirstOrder2026"]
authored_by: ["antigravity"]
---

## Statement

Let $d$ be a natural number, let $H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}$, and let $D_p H : \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R} \to \mathbb{R}^d$. Suppose $(H, D_p H)$ satisfies the [[Lasry-Lions-Monotone-Condition|Lasry–Lions monotonicity condition]]. Then for all $x, p_1, p_2 \in \mathbb{R}^d$ and every real number $m > 0$,
$$
0 \le \sum_{i=1}^d \bigl((D_p H(x, p_1, m))_i - (D_p H(x, p_2, m))_i\bigr)(p_{1,i} - p_{2,i}).
$$

## Why it matters

It isolates the momentum-monotonicity slice of the coupled Lasry–Lions condition, which corresponds to convexity of $H$ in the momentum variable when $D_p H$ is the momentum gradient of $H$.

## Proof idea

Set $m_1 = m_2 = m > 0$ in the Lasry–Lions monotonicity inequality so that the Hamiltonian difference term vanishes, factor out $m > 0$ from the sum, and cancel $m$.

## Fidelity

Sources: Ferreira–Gomes–Üçer (2025), Remark 2.2, printed p. 8; Gomes–Üçer (2026), Remark 2.1, printed p. 11.

Because `IsLasryLionsMonotone` does not assume that `DpH` is the Fréchet gradient of `H` in `p`, the conclusion is monotonicity of the vector field `p ↦ DpH x p m` rather than convexity of `p ↦ H x p m` (compare `MFG.Systems.antitone_convex_of_coupled_monotone`, which assumes `HasGradientAt`). Vacuity check: no `fderiv`, integral, or division occurs; the hypotheses are satisfiable (for example, `H = 0`, `DpH = 0`). The challenge `Challenges.MFG.Uniqueness.LasryLionsMonotone` states this theorem. The predicate `IsLasryLionsMonotone` now lives in `MFG.Spec.Uniqueness.Basic`, as logged in `docs/SPEC_CHANGES.md`.

**Scope: a pointwise case of the sources' almost-everywhere condition.** In both sources the Lasry–Lions inequality is assumed only almost everywhere in the location variable: for almost every $x$ in Ferreira–Gomes–Üçer (Assumption `onH.monotone` and Remark 2.2), and for almost every $(t,x)$ in Gomes–Üçer (Assumption `onH.monotone` and Remark 2.1). The hypothesis here, `IsLasryLionsMonotone H DpH`, asks for the inequality at every $x$, so this note proves a pointwise case: it applies to a Hamiltonian that satisfies the condition at every point, and says nothing about one that satisfies it only outside a null set. For example, on the torus take $d=1$, $H(x,p,m)=-m$ for $x\ne0$, $H(0,p,m)=m$ and $D_pH=0$: the sources' hypothesis holds, the inequality fails at $x=0$ with $p_1=p_2$, $m_1=1$, $m_2=2$, and the all-point hypothesis of this note is not met. The conclusion is therefore the sources' remark only at points where the condition holds. It is a restricted case in the sense of section 7 of `plan.md`, and the source's almost-everywhere statement has no note of its own yet.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.LasryLionsMonotone`

**Lean:** `MFG.Uniqueness.lasryLions_dpH_monotone_in_p`, in `MFG.Uniqueness.LasryLionsMonotone`

```lean
MFG.Uniqueness.lasryLions_dpH_monotone_in_p {d : ℕ}
  {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {DpH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  (hLL : MFG.Uniqueness.IsLasryLionsMonotone H DpH) (x p₁ p₂ : EuclideanSpace ℝ (Fin d)) {m : ℝ}
  (hm : 0 < m) : 0 ≤ ∑ i, ((DpH x p₁ m).ofLp i - (DpH x p₂ m).ofLp i) * (p₁.ofLp i - p₂.ofLp i)
```

**Proof record:** [[Lasry-Lions-Momentum-Gradient-Monotone.proof]]

## Lean dependencies

- [[Lasry-Lions-Monotone-Condition]]
<!-- generated:end -->
