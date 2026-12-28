---
type: "theorem"
title: "Coercivity from an eventual superlinear lower bound"
summary: "An operator pairing bounded below by a positive superlinear norm power is coercive."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound"]
challenge: "Challenges.AnalysisBase.Monotone.AffineVariationalInequality"
task: "ISCOERCIVEOPERATOR-OF-RPOW-LOWER-BOUND"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $X$ be a real normed space, $K\subseteq X$ with $0\in K$, and $A:X\to X'$ a map into
its continuous dual. Let $r,c,C,R\in\mathbb R$ with $r>1$ and $c>0$. Suppose
$$
c\|x\|^r-C\leq\langle A(x)-A(0),x\rangle
\qquad\text{for all }x\in K\text{ such that }R\leq\|x\|.
$$
Then $A$ is [[Coercive-Operator|coercive]] on $K$. More explicitly, the admissible reference
point $0$ witnesses
$$
\frac{\langle A(x)-A(0),x\rangle}{\|x\|}\longrightarrow+\infty
\quad\text{as }\|x\|\longrightarrow\infty,\quad x\in K.
$$
There are no sign restrictions on $C$ or $R$, and no convexity, closedness, monotonicity,
continuity, completeness or reflexivity assumptions.

## Why it matters

It converts the superlinear energy estimate for the regularized Gomes–Üçer operator into
the coercivity hypothesis of the VI existence theorem.

## Proof idea

Given a desired lower bound $M$, eventually $\|x\|\geq\max(1,R)$ and
$c\|x\|^{r-1}\geq M+|C|$, since $r-1>0$. Multiplying by the positive norm and using
$C\leq|C|\leq|C|\|x\|$ gives the required quotient bound. The proof adapts
`Papers.FerreiraGomesUcer2025.PilotReprove.coercive_of_power_lower_bound`, adding the eventual
radius condition and treating arbitrary $C$ internally by its absolute value. It imports no
paper module.

## Fidelity

The source is Gomes–Üçer (2026), `main.tex`, `eq:coercive.Aepsi` and its conclusion at
lines 1534–1546, as recorded for V2 in `GU_EARLY_PLAN.md`, section 9. No separate book line
reference is supplied there. This is the reusable superlinear criterion extracted from the
paper's application, not the full coercivity estimate for the PDE operator.

Every planned binder and hypothesis is retained. The bound need only hold beyond $R$.
Following the plan's points 3–4 for the owner, the reference point is admissible, the
denominator is its coordinate norm, and constants in a later regularized application may
depend on fixed positive $\varepsilon$; no uniformity as $\varepsilon\downarrow0$ is asserted.
The abstract result requires no cylinder norm comparisons, which remain obligations for
that later application.

For bounded $K$, coercivity has the intended empty-filter interpretation. The hypothesis
$0\in K$ excludes an empty admissible set, and the asymptotic proof only divides by strictly
positive norms, so division by zero is not used to establish the estimate.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.AffineVariationalInequality`

**Lean:** `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound`, in `AnalysisBase.Monotone.AffineVariationalInequality`

```lean
AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hzero : 0 ∈ K) {A : X → StrongDual ℝ X}
  {r c C R : ℝ} (hr : 1 < r) (hc : 0 < c)
  (hbound : ∀ x ∈ K, R ≤ ‖x‖ → c * ‖x‖ ^ r - C ≤ (A x - A 0) x) :
  AnalysisBase.Monotone.IsCoerciveOperator K A
```

**Proof record:** [[IsCoerciveOperator-Of-Rpow-Lower-Bound.proof]]

## Lean dependencies

- [[Coercive-Operator]]
<!-- generated:end -->
