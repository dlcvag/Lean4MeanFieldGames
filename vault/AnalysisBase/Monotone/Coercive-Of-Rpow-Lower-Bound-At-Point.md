---
type: "theorem"
title: "Coercivity from a power lower bound at any base point"
summary: "If c‖z − φ‖^ρ − C₁‖z − φ‖ − C₀ ≤ ⟨A z − A φ, z − φ⟩ on K with c > 0, ρ > 1 and φ ∈ K, then A is coercive on K."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound_at"]
challenge: "Challenges.AnalysisBase.Monotone.StrictUniqueness"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $X$ be a real normed space, $K \subseteq X$, $A : X \to X'$ and $\varphi \in K$. Let $c > 0$, $\rho > 1$ and $C_1, C_0 \in \mathbb{R}$, and suppose
$$
c\,\|z - \varphi\|^\rho - C_1 \|z - \varphi\| - C_0 \le \langle Az - A\varphi, z - \varphi\rangle \qquad (z \in K).
$$
Then $A$ is [[Coercive-Operator|coercive]] on $K$: $\langle Av - A\varphi, v - \varphi\rangle / \|v\| \to +\infty$ as $\|v\| \to \infty$ in $K$.

## Why it matters

[[IsCoerciveOperator-Of-Rpow-Lower-Bound]] needs $0 \in K$; sets such as cones of nonnegative densities with a boundary constraint may not contain $0$, and this version is anchored at any admissible point.

## Proof idea

Replacing $C_1, C_0$ by $\max(C_1, 0), \max(C_0, 0)$ only weakens the hypothesis, so take them nonnegative. Given $M$, for $t = \|z - \varphi\|$ large, $c t^\rho \ge (M_+ + C_1 + C_0 + 1)\, t$, so the pairing is at least $M t$; this holds once $\|z\| \ge R$. Then for $\|v\| \ge \max(R, 2\|\varphi\|, 1)$, $\|v - \varphi\| \ge \|v\|/2$, and the bound with $2M_+$ in place of $M$ gives a pairing of at least $M\|v\|$.

## Fidelity

The error constants $C_1, C_0$ may have any sign. The conclusion is the library's `IsCoerciveOperator`, which asks for some base point $v_0 \in K$; the proof takes $v_0 = \varphi$. That definition divides by $\|v\|$ rather than by $\|v - \varphi\|$; the two normalizations are equivalent as $\|v\| \to \infty$, and the second step above passes from one to the other. No printed source states this result: it is a project lemma (section 7 of `plan.md`), and the panel's agreement is the evidence that it is the statement wanted. Its Lean proof was adapted from an unpublished formalization, which is not cited as a source for the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.StrictUniqueness`

**Lean:** `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound_at`, in `AnalysisBase.Monotone.StrictUniqueness`

```lean
AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound_at.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} {A : X → StrongDual ℝ X} {φ : X} (hφ : φ ∈ K)
  {c ρ C₁ C₀ : ℝ} (hc : 0 < c) (hρ : 1 < ρ)
  (hlb : ∀ z ∈ K, c * ‖z - φ‖ ^ ρ - C₁ * ‖z - φ‖ - C₀ ≤ (A z - A φ) (z - φ)) :
  AnalysisBase.Monotone.IsCoerciveOperator K A
```

**Proof record:** [[Coercive-Of-Rpow-Lower-Bound-At-Point.proof]]

## Lean dependencies

- [[Coercive-Operator]]
<!-- generated:end -->
