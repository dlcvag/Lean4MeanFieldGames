---
type: "theorem"
title: "Contraction Bound for Symmetric Coercive Operators"
summary: "If A is a bounded symmetric coercive linear operator on a real inner product space, then I - rho_1 A is a strict contraction whenever 0 < rho_1 and rho_1 ||A|| < 2."
tags: ["analysis", "convex", "optimization", "arrow-hurwicz"]
aliases: ["Arrow-Hurwicz Contraction Step", "Proposition VII.1.2 (contraction)"]
lean: ["AnalysisBase.Convex.norm_id_sub_smul_lt_one_of_symmetric_coercive"]
challenge: "Challenges.AnalysisBase.Convex.Uzawa"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a real inner product space and let $A \in \mathcal{L}(V)$ be a bounded linear operator that is symmetric ($\langle A u, v \rangle = \langle u, A v \rangle$ for all $u, v \in V$) and coercive with constant $\alpha > 0$ ($\langle A v, v \rangle \ge \alpha \|v\|^2$ for all $v \in V$). Then for every $\rho_1 > 0$ with $\rho_1 \|A\| < 2$,

$$\|I - \rho_1 A\|_{\mathcal{L}(V)} < 1.$$

## Why it matters

This contraction bound ensures that admissible primal and dual step sizes $(\rho_1, \rho_2)$ always exist in the Arrow–Hurwicz algorithm for symmetric coercive quadratic Lagrangians.

## Proof idea

For any unit vector $v \in V$, symmetry and coercivity bound the Rayleigh quotient $\langle (I - \rho_1 A) v, v \rangle$ strictly between $-1$ and $1$ (using $0 < \rho_1 \alpha \le \rho_1 \|A\| < 2$). For a symmetric operator $T = I - \rho_1 A$, the operator norm equals $\sup_{\|v\|=1} \lvert \langle T v, v \rangle \rvert$, giving $\|T\| \le \max(1 - \rho_1 \alpha, \rho_1 \|A\| - 1) < 1$.

## Fidelity

This isolates the contraction step inside the proof of Ekeland and Témam (1999), Chapter VII, Section 1.2, Proposition 1.2, printed pp. 191–192, equations (1.34)–(1.35). Writing $\rho_1 \|A\| < 2$ avoids division by $\|A\|$ and handles the trivial space $V = \{0\}$ cleanly. Vacuity check: satisfied by $A = I$ on $\mathbb{R}$ with $\alpha = 1$ and $\rho_1 = 1$, where $\|I - A\| = 0 < 1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Uzawa`

**Lean:** `AnalysisBase.Convex.norm_id_sub_smul_lt_one_of_symmetric_coercive`, in `AnalysisBase.Convex.Uzawa`

```lean
AnalysisBase.Convex.norm_id_sub_smul_lt_one_of_symmetric_coercive.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →L[ℝ] V) {α : ℝ} (hα : 0 < α)
  (hA_symm : ∀ (u v : V), inner ℝ (A u) v = inner ℝ u (A v))
  (hA_coer : ∀ (v : V), α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
  (hρ₁_max : ρ₁ * ‖A‖ < 2) : ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖ < 1
```

**Proof record:** [[Arrow-Hurwicz-Contraction-Step.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
