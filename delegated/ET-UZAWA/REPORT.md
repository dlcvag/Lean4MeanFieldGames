# Report: `ET-UZAWA` — Convergence of Uzawa's and Arrow–Hurwicz's Algorithms

## Summary of What Was Stated and Proved

Implemented `lean/AnalysisBase/Convex/Uzawa.lean` (`namespace AnalysisBase.Convex`) and the matching proposal document `docs/proposals/ET-UZAWA.md` for Section VII.1 of Ekeland and Témam, *Convex Analysis and Variational Problems* (1999, printed pp. 186–193, PDF pp. 201–208; PDF offset `+15`):

1. **Lemma VII.1.1 (printed pp. 187–188, PDF pp. 202–203)** — `AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv` (proposed note: `Strongly-Monotone-Gateaux-Strict-Convex-Coercive`):
   - For a Gâteaux-differentiable functional `J : V → ℝ` on a convex subset `A` of a real normed space `V` (including every real Hilbert space) whose derivative `J' : V → StrongDual ℝ V` is strongly monotone on `A` with constant `α > 0`, proved strict convexity on `A`, lower semicontinuity on `A`, the quadratic lower bound `(1.10)`, and coercivity `(1.11)`.

2. **Proposition VII.1.1 (printed pp. 189–190, PDF pp. 204–205)** — `AnalysisBase.Convex.uzawa_tendsto` (proposed note: `Uzawa-Algorithm-Convergence`):
   - Proved strong convergence `Tendsto u atTop (𝓝 u_bar)` of Uzawa's primal-dual algorithm for `L(u, p) = J u + ⟪p, Φ u⟫` on `A × B`, taking existence of a saddle point `(u_bar, p_bar) ∈ A × B` as a hypothesis (in place of Lemma VII.1.2, per `TASK.md`) and writing the primal minimization and dual metric projection steps as hypotheses on two sequences `u : ℕ → V`, `p : ℕ → Z` under the division-free step-size condition `0 < ρ_min ≤ ρ n ≤ ρ_max` with `c ^ 2 * ρ_max < 2 * α`.

3. **Proposition VII.1.2 (printed pp. 191–193, PDF pp. 206–208)** — `AnalysisBase.Convex.norm_id_sub_smul_lt_one_of_symmetric_coercive` (proposed note: `Arrow-Hurwicz-Contraction-Step`) and `AnalysisBase.Convex.arrow_hurwicz_tendsto` (proposed note: `Arrow-Hurwicz-Algorithm-Convergence`):
   - Proved via polarization and the parallelogram law that for any symmetric coercive operator `A : V →L[ℝ] V` (`0 < α`, `α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫`) on a real inner product space and any `0 < ρ₁` with `ρ₁ * ‖A‖ < 2`, `‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖ < 1`, establishing admissibility of positive step sizes `(ρ₁, ρ₂)`.
   - Proved strong convergence `Tendsto u atTop (𝓝 u_bar)` of the Arrow–Hurwicz iteration `u (n + 1) = u n - ρ₁ • (A (u n) - ℓ + Φ.adjoint (p n))` and metric projection `p (n + 1)` of `p n + ρ₂ • Φ (u (n + 1))` onto `B` for the quadratic Lagrangian `L(u, p) = (1 / 2) * ⟪A u, u⟫ - ⟪ℓ, u⟫ + ⟪p, Φ u⟫` on `V × B`, under `0 < ρ₁`, `0 < ρ₂`, and `ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖ContinuousLinearMap.id ℝ V - ρ₁ • A‖)`.

## Misprints and Gaps Caught in Ekeland–Témam Section VII.1

All issues below are documented in detail (with counterexamples) in `docs/proposals/ET-UZAWA.md`:

1. **Exponent misprint in `(1.9)` (printed p. 187):** Equation `(1.9)` writes `‖Φ(u) - Φ(v)‖_Z ≤ c ‖u - v‖_V^2` while calling `Φ` Lipschitz; on a convex set `A` the exponent `2` would force `Φ` to be constant, and `(1.12)` on p. 188 and `(1.29)`–`(1.31)` on p. 190 use `‖Φ(u) - Φ(v)‖_Z ≤ c ‖u - v‖_V`. Fixed to `‖Φ u - Φ v‖ ≤ c * ‖u - v‖`.
2. **Missing factor of `1 / 2` in `(1.36)` (printed p. 191):** Equation `(1.36)` prints `J(v) = ⟨A v, v⟩ - 2 ⟨ℓ, v⟩`, whose derivative `2(A v - ℓ)` contradicts `(1.39) A \bar{u} - ℓ + Φ* \bar{p} = 0` and `(1.41)`. **Counterexample:** `V = Z = ℝ`, `B = {1}`, `A = id`, `ℓ = 0`, `Φ = id` gives saddle point `(-1/2, 1)` for `u^2 + p u`, whereas `(1.41)` converges to `-1` for all `ρ₁ ∈ (0, 2)`. Fixed to `(1 / 2) * ⟪A u, u⟫ - ⟪ℓ, u⟫`.
3. **Saddle-point existence on unbounded `B` in `(1.33)` (printed p. 191):** `(1.33)` drops boundedness of `B` (`(1.5)`), yet p. 191 claims Lemma 1.2 gives a saddle point on `V × B`. **Counterexample:** `V = Z = ℓ²(ℕ)`, `B = Z`, `A = id`, `(Φ u)_k = u_k / (k + 1)`, `ℓ_k = 1 / (k + 1) ∈ ℓ²(ℕ)` has no saddle point because `Φ \bar{u} = 0 ⟹ \bar{u} = 0` and `Φ* \bar{p} = ℓ ⟹ \bar{p}_k = 1 ∉ ℓ²(ℕ)`. Taking existence of a saddle point `(u_bar, p_bar)` as a hypothesis (matching `uzawa_tendsto` and `TASK.md`) resolves this cleanly.

## What Mathlib and the Library Already Had

- **Mathlib:** `IsSaddlePointOn` (`Mathlib.Order.SaddlePoint`), `norm_eq_iInf_iff_real_inner_le_zero` (`Mathlib.Analysis.InnerProductSpace.Projection.Minimal`), `ContinuousLinearMap.adjoint` and `ContinuousLinearMap.adjoint_inner_left` (`Mathlib.Analysis.InnerProductSpace.Adjoint`), `monotoneOn_of_deriv_nonneg`, `HasDerivAt.tendsto_slope_zero_right`, and `tendsto_atTop_ciInf`.
- **Library (`lean/AnalysisBase/`):** Gâteaux differentiability conventions via `HasDerivAt` and `StrongDual ℝ V` (`lean/AnalysisBase/Convex/EkelandTemamBasics.lean`), saddle-point optimality (`lean/AnalysisBase/Convex/Minimax.lean`), and metric projection patterns (`lean/AnalysisBase/Monotone/Stampacchia.lean`). Neither Uzawa's algorithm, the Arrow–Hurwicz algorithm, nor Lemma VII.1.1 existed previously in Mathlib or the library.

## What Is Left Out and Why

- **Lemma VII.1.2 (printed p. 188):** Explicitly excluded by `TASK.md` ("take the existence of a saddle point `(ū, p̄)` as a hypothesis, say so in the docstring, and don't prove Lemma VII.1.2").
- **Remark VII.1.3 (printed p. 193, weak cluster points of `p^n`):** Unnumbered remark without proof in the book, not requested in `TASK.md`.

## New Definitions Requiring Approval

- **None.** Zero new public `def`, `structure`, `class`, or `abbrev` declarations were introduced.

## Uncertainties / Design Notes

- Lemma VII.1.1 and `uzawa_tendsto` are stated for `[NormedAddCommGroup V] [NormedSpace ℝ V]` (and `[NormedAddCommGroup Z] [InnerProductSpace ℝ Z]` in `uzawa_tendsto`) rather than requiring `[InnerProductSpace ℝ V] [CompleteSpace V] [CompleteSpace Z]`, because completeness and an inner product on `V` are never used once `J' : V → StrongDual ℝ V` and the sequences `u, p` are given; this avoids `mathlibStandardSet` unused-typeclass-instance warnings while applying without change to any real Hilbert spaces `V, Z`.
- Proposition VII.1.2 is split into two public theorems (`norm_id_sub_smul_lt_one_of_symmetric_coercive` and `arrow_hurwicz_tendsto`) so that both the admissibility of step sizes under `(1.34)`–`(1.35)` (`0 < ρ₁`, `ρ₁ * ‖A‖ < 2`) and the sharp convergence condition `ρ₁ * ρ₂ * ‖Φ‖ ^ 2 < 2 * (1 - ‖I - ρ₁ • A‖)` are stated cleanly with no unused hypotheses.
