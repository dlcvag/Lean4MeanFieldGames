---
type: "theorem"
title: "Strong duality and attainment for coercive cone-constrained programs"
summary: "On a reflexive normed space, a coercive lower semicontinuous convex program with closed cone constraints under Slater's condition has primal and dual solutions, zero duality gap, and complementary slackness."
tags: ["analysis", "convex-analysis", "duality", "cone-constraints"]
aliases: []
lean: ["AnalysisBase.Convex.cone_strong_duality_of_reflexive_coercive"]
challenge: "Challenges.AnalysisBase.Convex.ConeConstraints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces with $V$ reflexive (the canonical embedding $V \to V^{**}$ is surjective).
Let $A \subseteq V$ be closed and convex, let $K \subseteq Y$ be a closed pointed convex cone with dual cone $K^*$, let $J : V \to \mathbb{R}$ be convex, lower semicontinuous, and coercive on $A$ (for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ such that $J(u) > M$ whenever $u \in A$ and $\lVert u \rVert > R$), and let $B : V \to Y$ be $K$-convex on $A$ and scalarwise lower semicontinuous on $A$ against $K^*$.
Assume Slater's condition: there exists $u_0 \in A$ such that $-B(u_0) \in \operatorname{int} K$.
Then there exist $\bar{u} \in V$ and $\bar{q} \in Y^*$ such that:
- $\bar{u} \in A$, $-B(\bar{u}) \in K$, and $J(\bar{u}) \le J(u)$ for all $u \in A$ with $-B(u) \in K$;
- $\bar{q} \in K^*$ and $\inf_{u \in A} (J(u) + q(B(u))) \le \inf_{u \in A} (J(u) + \bar{q}(B(u)))$ in $\overline{\mathbb{R}}$ for all $q \in K^*$;
- strong duality holds in $\overline{\mathbb{R}}$:
$$
\inf_{\substack{u \in A \\ -B(u) \in K}} J(u)
= \sup_{q \in K^*} \inf_{u \in A} \bigl(J(u) + q(B(u))\bigr);
$$
- and complementary slackness holds: $\bar{q}(B(\bar{u})) = 0$.

## Why it matters

This is the main infinite-dimensional strong duality and primal-dual existence theorem for cone-constrained convex optimization in reflexive spaces, directly applicable to variational inequalities and constrained PDE control problems.

## Proof idea

By [[Cone-Constraint-Sets-Closed-Convex]], the primal feasible set $C_0 = \{ u \in A : -B(u) \in K \}$ is closed, convex, and nonempty (containing $u_0$). Since $J$ is convex, lower semicontinuous, and coercive on $A$, reflexivity of $V$ yields a primal minimizer $\bar{u} \in C_0$. Thus the primal infimum is finite and equals $J(\bar{u})$. Applying [[Cone-Slater-Stability]] gives a subgradient $p^* \in \partial h(0)$; setting $\bar{q} := -p^*$ yields $\bar{q} \in K^*$, $J(\bar{u}) \le J(u) + \bar{q}(B(u))$ for all $u \in A$, complementary slackness $\bar{q}(B(\bar{u})) = 0$, and strong duality.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §5, Proposition III.5.2, printed p. 66 (eqs. (5.10)–(5.14), (5.23)–(5.27)).

**Important correction to the printed header:** On p. 66, the printed statement of Proposition III.5.2 lists conditions (5.10), (5.11), (5.13), and (5.24), omitting (5.12) (scalarwise lower semicontinuity of $B$ against $K^*$), even though its proof immediately invokes Lemma III.5.2 (which requires (5.12)). Without (5.12), the theorem is false: on $V = Y = \mathbb{R}$, $K = [0, \infty)$, $A = [1, \infty)$, $J(u) = u^2$, $B(1) = 1$, $B(u) = -1$ for $u > 1$, Slater holds at $u_0 = 2$ but the feasible set $(1, \infty)$ is not closed and primal attainment fails. Lean includes `hB_lsc` (5.12), drops the redundant feasibility hypothesis (5.13) (implied by Slater), requires reflexivity only on $V$ (not $Y$), and uses nonnegative multipliers $q = -p^* \in K^*$ (footnote (1), p. 68).

Vacuity check: all infima and suprema are taken in `EReal`, so dual objectives unbounded below evaluate to $\perp$ rather than defaulting to `0 : ℝ`. All hypotheses are consistent and standard. No project-specific definition enters the statement.

**Scope: the normed case of the source.** Ekeland and Témam state Proposition III.5.2 with $V$ a reflexive Banach space and $Y$ a real locally convex space, the two in duality with $V^*$ and $Y^*$ (the standing setting of printed p. 63). This note proves only the case in which $V$ is a reflexive normed space (hence Banach), $Y$ is a real normed space, and $V^*$, $Y^*$ are the continuous duals. The restriction therefore concerns $Y$ only. It does not cover a locally convex $Y$ that is not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConeConstraints`

**Lean:** `AnalysisBase.Convex.cone_strong_duality_of_reflexive_coercive`, in `AnalysisBase.Convex.ConeConstraints`

```lean
AnalysisBase.Convex.cone_strong_duality_of_reflexive_coercive.{u_1, u_2} {V : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hV : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ V)) {A : Set V}
  (hA_closed : IsClosed A) (hA_conv : Convex ℝ A) (K : PointedCone ℝ Y) (hK_closed : IsClosed ↑K)
  (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J) (hJ_lsc : LowerSemicontinuousOn J A) (B : V → Y)
  (hB_conv :
    ∀ u ∈ A,
      ∀ v ∈ A, ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → a • B u + b • B v - B (a • u + b • v) ∈ K)
  (hB_lsc :
    ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip ↑K, LowerSemicontinuousOn (fun u => q (B u)) A)
  (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior ↑K) (hcoer : ∀ (M : ℝ), ∃ R, ∀ u ∈ A, R < ‖u‖ → M < J u) :
  ∃ u_bar q_bar,
    u_bar ∈ A ∧
      -B u_bar ∈ K ∧
        (∀ u ∈ A, -B u ∈ K → J u_bar ≤ J u) ∧
          q_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip ↑K ∧
            (∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip ↑K,
                ⨅ u ∈ A, ↑(J u + q (B u)) ≤ ⨅ u ∈ A, ↑(J u + q_bar (B u))) ∧
              ⨅ u ∈ {u | u ∈ A ∧ -B u ∈ K}, ↑(J u) =
                  ⨆ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip ↑K, ⨅ u ∈ A, ↑(J u + q (B u)) ∧
                q_bar (B u_bar) = 0
```

**Proof record:** [[Cone-Strong-Duality-Coercive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
