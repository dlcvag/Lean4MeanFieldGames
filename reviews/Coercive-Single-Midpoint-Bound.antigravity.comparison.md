Verdict: PASS

## Source reconstruction (`project-lemma`)

`Coercive-Single-Midpoint-Bound` (`vault/AnalysisBase/Monotone/Coercive-Single-Midpoint-Bound.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma whose Lean proof was adapted from the `FerreiraGomesUcer2025` formalization, with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Unfold `h : IsCoerciveOperator K A` (`lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`) to obtain a base point `v₀ ∈ K` such that
$$\frac{(A m - A v_0)(m - v_0)}{\lVert m \rVert} \longrightarrow +\infty \qquad \text{along } \mathrm{cobounded}\, X \sqcap \mathcal{P}(K).$$
By `eventually_cobounded_inf_principal_iff`, choose $R_0 \ge 1$ such that every $m \in K$ with $\lVert m \rVert \ge R_0$ satisfies
$$\frac{(A m - A v_0)(m - v_0)}{\lVert m \rVert} \ge \lVert A v_0 \rVert (1 + \lVert v_0 \rVert) + 1$$
(note that if $K$ is bounded, `cobounded X ⊓ 𝓟 K = ⊥`, so choosing any $R_0 \ge 1$ strictly above $\sup_{m \in K} \lVert m \rVert$ still works vacuously and bounds every $m \in K$). Put $R = 2 R_0 + \lVert v_0 \rVert$.

Take any $u \in X$ such that $m = \frac{1}{2} u + \frac{1}{2} v_0 \in K$ and $0 \le A(m)(m - u)$. Notice that $m - u = \frac{1}{2}(v_0 - u) = -(m - v_0)$, so linearity of $A(m)$ gives $A(m)(m - v_0) = -A(m)(m - u) \le 0$. Therefore
$$(A m - A v_0)(m - v_0) \le -(A v_0)(m - v_0) \le \lVert A v_0 \rVert (\lVert m \rVert + \lVert v_0 \rVert).$$
If $\lVert m \rVert \ge R_0$ (in particular $\lVert m \rVert \ge 1$), dividing by $\lVert m \rVert > 0$ gives
$$\frac{(A m - A v_0)(m - v_0)}{\lVert m \rVert} \le \lVert A v_0 \rVert \left(1 + \frac{\lVert v_0 \rVert}{\lVert m \rVert}\right) \le \lVert A v_0 \rVert (1 + \lVert v_0 \rVert),$$
contradicting the choice of $R_0$. Thus $\lVert m \rVert < R_0$, and since $u = 2 m - v_0$, the triangle inequality gives $\lVert u \rVert \le 2\lVert m \rVert + \lVert v_0 \rVert < 2 R_0 + \lVert v_0 \rVert = R$.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Monotone/Coercive-Single-Midpoint-Bound.md`):** States that for $A : X \to X'$ coercive on $K$, there exist $v_0 \in K$ and $R$ such that every $u$ whose midpoint $m = (u + v_0)/2 \in K$ satisfies $\langle A m, m - u \rangle \ge 0$ has $\lVert u \rVert \le R$, without requiring convexity of $K$.
- **Challenge (`Challenges/AnalysisBase/Monotone/CoerciveBound.lean:30-36`):** Declares `AnalysisBase.Monotone.IsCoerciveOperator.exists_radius_for_single_midpoint`.
- **Match:** Exact correspondence between note and challenge statement (and the note matches `IsCoerciveOperator` in `lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`).

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $X = \mathbb{R}$, $K = \mathbb{R}$, $A(v)(w) = v w$, $v_0 = 0$: midpoint $m = u / 2$ satisfies $0 \le (u/2)(-u/2) \implies u = 0$, bounded by $R = 1$.
- **Junk values:** Division by $\lVert m \rVert$ in `IsCoerciveOperator` only enters on `cobounded X ⊓ 𝓟 K` for $\lVert m \rVert \ge R_0 \ge 1 > 0$, avoiding division by $0$; empty `K` is ruled out by `∃ v₀ ∈ K` inside `h`.
- **Coherence:** No coherence warnings reported for this note.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{X : Type*}` | typing | Normed space carrier in `IsCoerciveOperator.exists_radius_for_single_midpoint`. |
| `[NormedAddCommGroup X]` | typing | Normed additive group structure on `X`. |
| `[NormedSpace ℝ X]` | typing | Real normed space structure on `X`. |
| `{K : Set X}` | ruled (plan.md section 7) | Domain subset of `X` in the `project-lemma`. |
| `{A : X → StrongDual ℝ X}` | ruled (plan.md section 7) | Operator from `X` to its topological dual. |
| `(h : IsCoerciveOperator K A)` | ruled (plan.md section 7) | Coercivity predicate (`lean/AnalysisBase/Spec/Monotone/Basic.lean:39-41`, supplying `v₀ ∈ K` and `Tendsto` of normalized pairing along `cobounded X ⊓ 𝓟 K`). |
