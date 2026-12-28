---
type: "theorem"
title: "Ekeland's variational principle for Gâteaux-differentiable functions"
summary: "Near any epsilon-minimizer of a bounded-below lower semicontinuous Gâteaux-differentiable function on a Banach space lies a point with smaller value, distance at most sqrt(epsilon), and derivative norm at most sqrt(epsilon)."
tags: ["analysis", "convex-analysis", "variational-principles"]
aliases: []
lean: ["AnalysisBase.Convex.ekeland_gateaux_sqrt"]
challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space and let $F : E \to \mathbb{R}$ be lower semicontinuous, bounded below, and Gâteaux-differentiable everywhere with derivative $F' : E \to E^*$ (meaning that for every $x, v \in E$, the function $t \mapsto F(x + t v)$ has derivative $F'(x)(v)$ at $t = 0$).
Then for every $\varepsilon > 0$ and every $u \in E$ satisfying $F(u) \le \inf_{x \in E} F(x) + \varepsilon$, there exists $v \in E$ such that
$$
F(v) \le F(u), \qquad \lVert u - v \rVert \le \sqrt{\varepsilon}, \qquad \text{and} \qquad \lVert F'(v) \rVert \le \sqrt{\varepsilon}.
$$

## Why it matters

This quantitative form of Ekeland's variational principle produces an almost-critical point localized within $\sqrt{\varepsilon}$ of any $\varepsilon$-minimizer without requiring compactness or Palais–Smale hypotheses.

## Proof idea

Apply Ekeland's variational principle with slope parameter $\delta = \sqrt{\varepsilon} > 0$ at $u$ to obtain $v \in E$ satisfying $F(v) + \delta \lVert u - v \rVert \le F(u)$ and $F(v) \le F(w) + \delta \lVert v - w \rVert$ for all $w \in E$. The first inequality with $\inf F \le F(v)$ gives $F(v) \le F(u)$ and $\lVert u - v \rVert \le \varepsilon / \delta = \sqrt{\varepsilon}$. Taking $w = v + t \xi$ with $t \to 0^+$ in the second inequality yields $F'(v)(\xi) \ge -\delta \lVert \xi \rVert$ for all $\xi \in E$, hence $\lVert F'(v) \rVert \le \delta = \sqrt{\varepsilon}$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §6.2, Corollary I.6.1, printed p. 30 (eqs. (6.14)–(6.17)).

Following the library's convention (avoiding bare `fderiv`), Gâteaux differentiability is stated via an explicit `F' : E → StrongDual ℝ E` satisfying `HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0` for all `x, v`. Boundedness below is `BddBelow (Set.range F)`.

Vacuity check: since $E$ is a normed space (hence nonempty, containing $0$) and `Set.range F` is bounded below, `sInf (Set.range F)` is the genuine infimum of $F$ on $E$ and never defaults to $0$; `hε : 0 < ε` ensures `Real.sqrt ε > 0`; and `hderiv` certifies genuine Gâteaux differentiability at every point. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.EkelandTemamComplements`

**Lean:** `AnalysisBase.Convex.ekeland_gateaux_sqrt`, in `AnalysisBase.Convex.EkelandTemamComplements`

```lean
AnalysisBase.Convex.ekeland_gateaux_sqrt.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {F' : E → StrongDual ℝ E}
  (hlsc : LowerSemicontinuous F) (hbdd : BddBelow (Set.range F))
  (hderiv : ∀ (x v : E), HasDerivAt (fun t => F (x + t • v)) ((F' x) v) 0) {ε : ℝ} (hε : 0 < ε)
  {u : E} (hu : F u ≤ sInf (Set.range F) + ε) : ∃ v, F v ≤ F u ∧ ‖u - v‖ ≤ √ε ∧ ‖F' v‖ ≤ √ε
```

**Proof record:** [[Ekeland-Gateaux-Almost-Minimizer.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
