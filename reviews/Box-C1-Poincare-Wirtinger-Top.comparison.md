# Independent comparison for `Box-C1-Poincare-Wirtinger-Top`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

This is a `project-lemma` (ruled by the 22 November 2026 decision in `plan.md` section 7) providing the $p = \infty$ endpoint companion to `Box-C1-Poincare-Wirtinger` (Evans 2010, §5.8.1, Theorem 1 gives Poincaré–Wirtinger for $1 \le p \le \infty$ on bounded connected $C^1$ domains; here the domain is a closed box $Q = \prod_{j=1}^n [a_j, b_j]$ with $a_j \le b_j$ and $u \in C^1$ near $Q$, with explicit constant matching the finite-$p$ statement).

## Proof sketch (project-lemma verification)

- If $n = 0$, `Fin 0 → ℝ` is a singleton of volume $1$, so `u x = ⨍ y in Icc a b, u y` and the left-hand side is $0$.
- If $n \ge 1$ and $a_j = b_j$ for some $j$, then `volume (Icc a b) = 0`, so `volume.restrict (Icc a b) = 0` and `eLpNorm _ ⊤ 0 = 0 ≤ RHS`.
- Otherwise $a_j < b_j$ for every $j$. Since $u$ is $C^1$ at every point of `Icc a b`, each coordinate derivative $\partial_i u(x) = Du(x) e_i$ is continuous on the compact box `Icc a b` (which is the closure of its nonempty interior `Ioo a b`), so $|\partial_i u(x)| \le M_i := \|\partial_i u\|_{L^\infty(Q)}$ for every $x \in Q$. For any $x, y \in Q$, connecting $x$ to $y$ by $n$ axis-aligned segments inside $Q$ and applying the mean value theorem on each segment gives
  $$|u(x) - u(y)| \le \sum_{i=1}^n (b_i - a_i) M_i \le \left(\sum_{j=1}^n (b_j - a_j)\right) \sum_{i=1}^n M_i.$$
  Averaging in $y \in Q$ gives the same bound for $|u(x) - \bar u|$, and multiplying by $2^n \ge 1$ and taking the essential supremum over $x \in Q$ yields the inequality.

## Constants and witnesses

The explicit constant $2^n \sum_{j=1}^n (b_j - a_j)$ depends only on the dimension $n$ and box side lengths $b_j - a_j$, matching `Box-C1-Poincare-Wirtinger`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of the box $Q \subset \mathbb{R}^n$. |
| `{a b : Fin n → ℝ}` | source | Lower and upper corner vectors defining the closed box $Q = \prod [a_j, b_j]$. |
| `(hle : a ≤ b)` | source | Nonempty box condition $a_j \le b_j$ ensuring $b_j - a_j \ge 0$. |
| `{u : (Fin n → ℝ) → ℝ}` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$. |
| `(hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)` | ruled | $C^1$ regularity near $Q$ (project-lemma stepping-stone restriction, decided 22 November 2026 in plan.md section 7, matching `Box-C1-Poincare-Wirtinger` and ensuring `fderiv` is genuine on $Q$). |

## Note vs. Lean and Challenge check

The note's Statement, Proof idea, and Fidelity sections accurately describe `AnalysisBase.Sobolev.box_c1_poincare_wirtinger_top` in `Challenges.AnalysisBase.Sobolev.BoxPoincare`, including its `project-lemma` status, the $V = 0$ and $n = 0$ cases, and the relation to `Box-C1-Poincare-Wirtinger`. No discrepancies or coherence warnings.
