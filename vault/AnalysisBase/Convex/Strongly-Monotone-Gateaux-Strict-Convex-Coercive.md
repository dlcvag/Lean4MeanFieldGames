---
type: "theorem"
title: "Strict Convexity, Lower Semicontinuity, and Coercivity from Strong Monotonicity"
summary: "A Gateaux-differentiable functional with strongly monotone derivative on a convex set is strictly convex, lower semicontinuous, satisfies a quadratic lower bound, and is coercive."
tags: ["analysis", "convex", "optimization", "uzawa"]
aliases: ["Lemma VII.1.1"]
lean: ["AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv"]
challenge: "Challenges.AnalysisBase.Convex.Uzawa"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a real normed space, let $A \subseteq V$ be a convex subset, and let $J : V \to \mathbb{R}$ be Gâteaux differentiable on $A$ with derivative $J' : V \to V^*$ (meaning the directional derivative of $t \mapsto J(u + t w)$ at $0$ is $\langle J'(u), w \rangle$ for all $u \in A$ and $w \in V$). Suppose $J'$ is strongly monotone on $A$ with constant $\alpha > 0$:

$$\langle J'(u) - J'(v), u - v \rangle \ge \alpha \|u - v\|^2 \quad \text{for all } u, v \in A.$$

Then:
- $J$ is strictly convex on $A$;
- $J$ is lower semicontinuous on $A$;
- $J$ satisfies the quadratic lower bound $J(u) \ge J(v) + \langle J'(v), u - v \rangle + \frac{\alpha}{2} \|u - v\|^2$ for all $u, v \in A$;
- $J$ is coercive on $A$: for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ such that every $u \in A$ with $\|u\| > R$ satisfies $J(u) > M$.

## Why it matters

Strong monotonicity of $J'$ is the standard hypothesis guaranteeing existence, uniqueness, and strong convergence in primal–dual algorithms such as Uzawa's method.

## Proof idea

Along any segment $v + t(u - v)$ in $A$, strong monotonicity makes the derivative of $t \mapsto J(v + t(u - v)) - J(v) - t \langle J'(v), u - v \rangle - \frac{\alpha}{2} t^2 \|u - v\|^2$ nonnegative on $(0, 1)$, yielding the quadratic lower bound. Strict convexity, lower semicontinuity (via continuity of $J'(v)$), and coercivity follow directly from this bound.

## Fidelity

This is Ekeland and Témam (1999), Chapter VII, Section 1.1, Lemma 1.1, printed pp. 187–188, equations (1.6)–(1.7) and (1.10)–(1.11). The Lean statement works in an arbitrary real normed space $V$ rather than a Hilbert space since neither completeness nor an inner product is used, and strengthens convexity to strict convexity (which the book immediately uses in Lemma 1.2 on p. 188). Coercivity is written in $\varepsilon$–$R$ form so it stays valid when $A$ is bounded or empty. Vacuity check: Gâteaux differentiability uses `HasDerivAt` at $0$ with explicit `J' : V → StrongDual ℝ V`, not `fderiv`; satisfied by $J(u) = \|u\|^2$ on $\mathbb{R}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Uzawa`

**Lean:** `AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv`, in `AnalysisBase.Convex.Uzawa`

```lean
AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Set V} (hA_conv : Convex ℝ A) {J : V → ℝ}
  {J' : V → StrongDual ℝ V}
  (hJ_deriv : ∀ u ∈ A, ∀ (w : V), HasDerivAt (fun t => J (u + t • w)) ((J' u) w) 0) {α : ℝ}
  (hα : 0 < α) (hJ_mono : ∀ u ∈ A, ∀ v ∈ A, α * ‖u - v‖ ^ 2 ≤ (J' u - J' v) (u - v)) :
  StrictConvexOn ℝ A J ∧
    LowerSemicontinuousOn J A ∧
      (∀ u ∈ A, ∀ v ∈ A, J v + (J' v) (u - v) + α / 2 * ‖u - v‖ ^ 2 ≤ J u) ∧
        ∀ (M : ℝ), ∃ R, ∀ u ∈ A, R < ‖u‖ → M < J u
```

**Proof record:** [[Strongly-Monotone-Gateaux-Strict-Convex-Coercive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
