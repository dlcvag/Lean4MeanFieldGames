Verdict: PASS

## Source reconstruction (`project-lemma`)

`Coercive-VI-Solution-Bound` (`vault/AnalysisBase/Monotone/Coercive-VI-Solution-Bound.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma whose Lean proof is adapted from the `FerreiraGomesUcer2025` formalization, with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Apply `IsCoerciveOperator.exists_radius_for_single_midpoint h` (`Coercive-Single-Midpoint-Bound`) to obtain a base point `v₀ ∈ K` and a radius `R : ℝ` such that every `u : X` satisfying both `m = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀ ∈ K` and `0 ≤ A m (m - u)` has `‖u‖ ≤ R`. Now take any `u ∈ K` solving the weak (Minty) variational inequality `∀ v ∈ K, 0 ≤ A v (v - u)`. Because `hK : Convex ℝ K` (`u ∈ K`, `v₀ ∈ K`, `0 ≤ 1/2`, `1/2 + 1/2 = 1`), the midpoint `m` belongs to `K`. Testing the weak variational inequality at `v = m ∈ K` gives `0 ≤ A m (m - u)`, so `exists_radius_for_single_midpoint` immediately yields `‖u‖ ≤ R`. (Notice that monotonicity of `A` is not used.)

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Monotone/Coercive-VI-Solution-Bound.md`):** States that on a convex set $K \subseteq X$, if $A : X \to X'$ is coercive on $K$, there exists $R$ such that every $u \in K$ satisfying $\langle A v, v - u \rangle \ge 0$ for all $v \in K$ obeys $\lVert u \rVert \le R$.
- **Challenge (`Challenges/AnalysisBase/Monotone/CoerciveBound.lean:41-43`):** Declares `AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_vi`.
- **Match:** Exact correspondence between note, challenge statement, and `IsCoerciveOperator` (`lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`).

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $X = \mathbb{R}$, $K = \mathbb{R}$, $A(v)(w) = v w$, where `u = 0` is the unique weak-VI solution (`v (v - u) ≥ 0` for all `v`) and satisfies `|u| ≤ 1`.
- **Junk values:** Division in `IsCoerciveOperator` only occurs for `m ∈ K` with `‖m‖ ≥ R₀ ≥ 1 > 0` inside the midpoint bound, and `∃ v₀ ∈ K` ensures `K` is nonempty.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}` | typing | Normed space carrier in `IsCoerciveOperator.exists_radius_for_vi`. |
| `[NormedAddCommGroup X]` | typing | Normed additive group structure on `X`. |
| `[NormedSpace ℝ X]` | typing | Real normed space structure on `X`. |
| `{K : Set X}` | ruled (plan.md section 7) | Domain subset of `X` in the `project-lemma`. |
| `(hK : Convex ℝ K)` | ruled (plan.md section 7) | Convexity needed so midpoints `(u + v₀)/2` stay in `K`. |
| `{A : X → StrongDual ℝ X}` | ruled (plan.md section 7) | Operator from `X` to its topological dual. |
| `(h : IsCoerciveOperator K A)` | ruled (plan.md section 7) | Coercivity predicate (`lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`, supplying `v₀ ∈ K` and `Tendsto` of normalized pairing along `cobounded X ⊓ 𝓟 K`). |
