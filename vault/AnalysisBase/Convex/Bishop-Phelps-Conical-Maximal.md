---
type: "theorem"
title: "Maximal element for the Bishop–Phelps conical ordering"
summary: "A closed nonempty subset of E × ℝ whose second coordinates are bounded below admits a maximal element for the Bishop–Phelps conical partial order."
tags: ["analysis", "convex-analysis", "variational-principles"]
aliases: []
lean: ["AnalysisBase.Convex.exists_cone_maximal"]
challenge: "Challenges.AnalysisBase.Convex.EkelandTemamComplements"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space, let $m > 0$, and let $S \subseteq E \times \mathbb{R}$ be a closed nonempty subset whose set of second coordinates $\{ a \in \mathbb{R} : \exists u \in E,\, (u, a) \in S \}$ is bounded below.
Then there exists $p = (u, a) \in S$ that is maximal for the conical partial order $(x, s) \preceq (y, t) \iff (t - s) + m \lVert y - x \rVert \le 0$: for every $q = (v, b) \in S$,
$$
(b - a) + m \lVert v - u \rVert \le 0 \implies q = p.
$$

## Why it matters

This Bishop–Phelps conical maximality principle is the geometric engine behind Ekeland's variational principle and the Bishop–Phelps theorem on density of support functionals.

## Proof idea

Equip the closed subset $S \subseteq E \times \mathbb{R}$ with the induced complete metric and apply Ekeland's variational principle to the continuous bounded-below height functional $(u, a) \mapsto a$ with slope $\delta := \min(m, 1/2) > 0$. Any $q \in S$ with $(q_2 - p_2) + m \lVert q_1 - p_1 \rVert \le 0$ satisfies $\delta \operatorname{dist}(p, q) \le p_2 - q_2$, contradicting the strict Ekeland minimality inequality unless $q = p$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §6.1, Proposition I.6.1, printed p. 29 (eqs. (6.1)–(6.2)).

**Printed omission fixed:** Proposition I.6.1 on p. 29 omits the hypothesis $S \ne \emptyset$ (which is tacitly used in its Zorn-lemma proof; $S = \emptyset$ is closed with second coordinates vacuously bounded below yet has no maximal element). Lean explicitly includes `hS_ne : S.Nonempty`. The conical partial order is stated inline without introducing a custom order instance on `E × ℝ`.

Vacuity check: all hypotheses are satisfiable, and no partial functions, integrals, or `fderiv` defaults appear. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.EkelandTemamComplements`

**Lean:** `AnalysisBase.Convex.exists_cone_maximal`, in `AnalysisBase.Convex.EkelandTemamComplements`

```lean
AnalysisBase.Convex.exists_cone_maximal.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {S : Set (E × ℝ)} (hS_closed : IsClosed S)
  (hS_ne : S.Nonempty) (hbdd : BddBelow (Prod.snd '' S)) {m : ℝ} (hm : 0 < m) :
  ∃ p ∈ S, ∀ q ∈ S, q.2 - p.2 + m * ‖q.1 - p.1‖ ≤ 0 → q = p
```

**Proof record:** [[Bishop-Phelps-Conical-Maximal.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
