# Fidelity audit of `Lipschitz-Boundary`

## Premises from the source

- **Evans and Gariepy (2015), §4.2, Definition 4.4 (p. 150)**:
  - Standing assumption of Chapter 4 (§4.1): $U \subseteq \mathbb{R}^n$ is an open set ($n \ge 1$).
  - Definition 4.4: $\partial U$ is **Lipschitz** if for each $x \in \partial U$, there exist $r > 0$ and a Lipschitz continuous mapping $\gamma : \mathbb{R}^{n-1} \to \mathbb{R}$ such that, upon rotating and relabeling the coordinate axes if necessary,
    $$U \cap Q(x, r) = \{y \mid \gamma(y_1, \dots, y_{n-1}) < y_n\} \cap Q(x, r),$$
    where $Q(x, r) := \{y \mid |y_i - x_i| < r,\ i = 1, \dots, n\}$.
- **Evans (2010), Appendix C.1 (p. 710)**:
  - Standing assumption: $U \subseteq \mathbb{R}^n$ is an open set ($n \ge 1$).
  - Definition: $\partial U$ is $C^k$ ($k \ge 1$) if for each $x^0 \in \partial U$ there exist $r > 0$ and a $C^k$ function $\gamma : \mathbb{R}^{n-1} \to \mathbb{R}$ such that, upon relabeling and reorienting the coordinate axes if necessary,
    $$U \cap B(x^0, r) = \{x \in B(x^0, r) \mid x_n > \gamma(x_1, \dots, x_{n-1})\}.$$

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` (ambient dimension $n + 1$, or $n$ in `Ambient` / `ChartSpace`) | `source` | Dimension $n + 1 \ge 1$ of $\mathbb{R}^{n+1}$ (Evans & Gariepy $n \ge 1$). |
| `{E : Type*}` in `graphRegion` | `typing` | Polymorphic base type for the graph helper, instantiated at `Ambient n`. |
| `φ : E → ℝ` in `graphRegion` | `source` | Graph function $\gamma$. |
| `LipschitzChart.motion : Ambient (n + 1) ≃ᵃⁱ[ℝ] ChartSpace n` | `source` | Rigid motion (rotation/reflection + translation) reorienting coordinates. |
| `LipschitzChart.graph : Ambient n → ℝ` | `source` | Graph function $\gamma : \mathbb{R}^n \to \mathbb{R}$. |
| `LipschitzChart.lip : ℝ≥0` | `source` | Lipschitz constant of $\gamma$. |
| `LipschitzChart.radius : ℝ` | `source` | Chart ball radius $r$. |
| `LipschitzChart.lipschitz : LipschitzWith lip graph` | `source` | $\gamma$ is Lipschitz continuous. |
| `LipschitzChart.radius_pos : 0 < radius` | `source` | $r > 0$. |
| `c : LipschitzChart n` in `LipschitzChart.Fits` | `source` | Local graph chart. |
| `Ω : Set (Ambient (n + 1))` in `Fits`, `HasLipschitzBoundary`, `HasC1Boundary` | `source` | Set $U \subseteq \mathbb{R}^{n+1}$; openness is kept as a separate hypothesis on theorems, as recorded in the note. |
| `x : Ambient (n + 1)` in `Fits` | `source` | Boundary point $x \in \partial\Omega$. |

## Definition verdicts

- **Body:** Accurate. `graphRegion` is the strict epigraph $\{(t, y) : \varphi(y) < t\}$. `Fits` requires $m(\Omega \cap B_r(x)) = \mathrm{graphRegion}(\varphi) \cap m(B_r(x))$, which is equivalent to Evans–Gariepy's cube condition (balls and cubes are mutually cofinal and `Fits` is preserved under shrinking $r$) and to Evans's ball condition (rigid motions differ from axis rotations/relabelings only by a translation, which shifts $\varphi$ by a constant and translates its argument without changing Lipschitzness or $C^1$ regularity). For `HasC1Boundary`, requiring `graph` to be both globally Lipschitz and $C^1$ is locally equivalent to being $C^1$ by multiplying $\gamma - \gamma(y_0)$ by a smooth compactly supported cutoff equal to $1$ near $y_0$.
- **Carrier / type:** `Ambient (n + 1) = EuclideanSpace ℝ (Fin (n + 1))` and `ChartSpace n = WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`, matching `plan.md` §14.
- **Representative independence:** Depends only on `Ω : Set (Ambient (n + 1))`, with no equivalence-class representatives.
- **Characterization:** Characterizes the exact class of open sets with Lipschitz (resp. $C^1$) boundary in Evans–Gariepy §4.2 and Evans Appendix C.1, including the one-dimensional case $n = 0$.
- **Arbitrary choices:** None. No `Classical.choose` or junk values appear.

## Source vs. note vs. Lean

- Source against note: All geometric conditions, the ball-vs-cube equivalence, rigid-motion equivalence, global Lipschitzness in the $C^1$ case, and the omission of openness from the predicate itself are accurately stated and explained in the note's Statement and Fidelity sections.
- Note against Lean: Every declaration listed in `lean:` (`Ambient`, `ChartSpace`, `graphRegion`, `LipschitzChart` and its constructor/fields, `Fits`, `HasLipschitzBoundary`, `HasC1Boundary`) matches the note's Statement.
- Vacuity: Non-vacuous; `AnalysisBase.Domains.LipschitzBoundary` provides half-space and ball witnesses.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings (no argumentless `Prop` in closure, no missing links) for `Lipschitz-Boundary`.

Verdict: PASS
