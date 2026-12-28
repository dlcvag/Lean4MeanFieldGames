Verdict: PASS
Rechecked on 20 December 2026; `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026), consistent with ST1 and Øksendal p. 15.

# Fidelity Audit: `Linear-Filtering-Problem`

- **Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Problem.md`
- **Lean declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblem`, `AnalysisBase.Stochastic.IsLinearFilteringProblem.mk`
- **Spec:** `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean`
- **Source:** MR2001996 — B. Øksendal, *Stochastic Differential Equations* (6th ed., 2003), Section 6.2, equations (6.2.3)–(6.2.4), printed pp. 86 and 88.

## Premises first (from the source)

Before comparing the note or the Lean declaration, the source specifies:

- **Probability space and noise (p. 86):** $(\Omega, \mathcal{F}, P)$ is the probability space corresponding to a 2-dimensional Brownian motion $(U_t, V_t)$ started at $0$ (special case $p = r = 1$).
- **System and observations (p. 88):**
  - **(6.2.3) linear system:** $dX_t = F(t) X_t\,dt + C(t)\,dU_t$, with $F(t), C(t) \in \mathbb{R}$.
  - **(6.2.4) linear observations:** $dZ_t = G(t) X_t\,dt + D(t)\,dV_t$, with $G(t), D(t) \in \mathbb{R}$.
- **Conditions (p. 88):**
  - $F, C, G, D$ are bounded on bounded intervals (and tacitly measurable so that the integrals are defined);
  - $Z_0 = 0$;
  - $X_0$ is normally distributed and independent of $\{U_t\}$ and $\{V_t\}$;
  - $D(t)$ is bounded away from $0$ on bounded intervals (i.e., for every $T \ge 0$ there is $\delta > 0$ with $\lvert D(t) \rvert \ge \delta$ for all $t \le T$);
  - $X, Z$ are continuous Itô processes (continuous-version convention, p. 33).
- **Note:** `IsLinearFilteringProblem.mk` is the auto-generated constructor taking the same parameters and fields as `IsLinearFilteringProblem`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type u_1}` | typing | Sample space universe-polymorphic carrier type. |
| `{mΩ : MeasurableSpace Ω}` | standing | Ambient $\sigma$-algebra on the sample space (p. 86). |
| `(X : NNReal → Ω → ℝ)` | source | Real-valued state process $X_t$ for $t \ge 0$. |
| `(Z : NNReal → Ω → ℝ)` | source | Real-valued observation process $Z_t$ for $t \ge 0$. |
| `(U : NNReal → Ω → ℝ)` | source | First coordinate $U_t$ of the 2D Brownian motion $(U, V)$. |
| `(V : NNReal → Ω → ℝ)` | source | Second coordinate $V_t$ of the 2D Brownian motion $(U, V)$. |
| `(F : NNReal → ℝ)` | source | Deterministic drift coefficient $F(t) \in \mathbb{R}$ in (6.2.3). |
| `(C : NNReal → ℝ)` | source | Deterministic diffusion coefficient $C(t) \in \mathbb{R}$ in (6.2.3). |
| `(G : NNReal → ℝ)` | source | Deterministic observation drift coefficient $G(t) \in \mathbb{R}$ in (6.2.4). |
| `(D : NNReal → ℝ)` | source | Deterministic observation diffusion coefficient $D(t) \in \mathbb{R}$ in (6.2.4). |
| `(ℱ : MeasureTheory.Filtration NNReal mΩ)` | standing | Ambient filtration $(\mathcal{F}_t)_{t \ge 0}$ with respect to which $(U, V)$ is a Brownian motion and $X, Z$ are adapted. |
| `(P : MeasureTheory.Measure Ω)` | standing | Underlying measure on $(\Omega, m\Omega)$. |
| `brownian : IsFilteredPreBrownianMotion (fun t ω ↦ !₂[U t ω, V t ω]) ℱ P` | source | $(U, V)$ is a 2-dimensional Brownian motion for $\mathcal{F}$ started at $0$ (p. 86). |
| `ae_continuous_U : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of `U` (Øksendal p. 15, consistent with ST1 and ST7). |
| `ae_continuous_V : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `system : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) U ℱ P` | source | System SDE (6.2.3) $dX_t = F(t) X_t\,dt + C(t)\,dU_t$, with $X$ jointly measurable, adapted, and a.e. continuous. |
| `observation : IsContinuousItoProcess Z (fun t ω ↦ G t * X t ω) (fun t _ ↦ D t) V ℱ P` | source | Observation SDE (6.2.4) $dZ_t = G(t) X_t\,dt + D(t)\,dV_t$, with $Z$ jointly measurable, adapted, and a.e. continuous. |
| `observation_zero : ∀ ω, Z 0 ω = 0` | source | Initial condition $Z_0 = 0$ (p. 88). |
| `hasGaussianLaw_initial : HasGaussianLaw (X 0) P` | source | $X_0$ is normally distributed (possibly degenerate, matching Appendix A). |
| `measurable_F : Measurable F` | standing | Measurability of $F$, tacit in the source and needed for integration. |
| `measurable_C : Measurable C` | standing | Measurability of $C$, tacit in the source. |
| `measurable_G : Measurable G` | standing | Measurability of $G$, tacit in the source. |
| `measurable_D : Measurable D` | standing | Measurability of $D$, tacit in the source. |
| `bounded : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, abs(F t) ≤ M ∧ abs(C t) ≤ M ∧ abs(G t) ≤ M ∧ abs(D t) ≤ M` | source | Boundedness of $F, C, G, D$ on every bounded interval $[0, T]$ (p. 88). |
| `bounded_away_D : ∀ T : ℝ≥0, ∃ δ > 0, ∀ t ≤ T, δ ≤ abs(D t)` | source | $\lvert D(t) \rvert$ bounded below by a positive constant on every bounded interval $[0, T]$ (p. 88). |

## Separate definition verdicts

1. **Body:** **PASS.** Every field corresponds directly to a condition of Section 6.2 (pp. 86, 88) and Øksendal's standing convention (p. 15): `brownian`, `ae_continuous_U`, and `ae_continuous_V` give the 2D Brownian motion $(U, V)$ started at $0$ with a.s. continuous paths (ST7); `system` and `observation` give (6.2.3) and (6.2.4) as continuous Itô processes; `observation_zero` gives $Z_0 = 0$; `hasGaussianLaw_initial` gives Gaussian $X_0$ (independent of $(U, V)$ because $X$ is adapted to $\mathcal{F}$ so $X_0$ is $\mathcal{F}_0$-measurable); `measurable_F/C/G/D`, `bounded`, and `bounded_away_D` give the coefficient assumptions.
2. **Carrier / type:** **PASS.** `IsLinearFilteringProblem ... : Prop` is a propositional structure over real-valued processes on `NNReal × Ω`, real deterministic functions on `NNReal`, a filtration `Filtration NNReal mΩ`, and a measure `Measure Ω`.
3. **Representative independence (well-definedness):** **PASS.** The predicate acts directly on the supplied processes and coefficients without taking quotients. `observation_zero` is pointwise `∀ ω, Z 0 ω = 0` (documented in the note's Fidelity section), `ae_continuous_U`/`ae_continuous_V` enforce a.s. path continuity of the drivers (ST7), and `IsContinuousItoProcess` enforces a.e. path continuity and a.s. integral equations at each $t \ge 0$.
4. **Characterization:** **PASS.** The fields capture the full defining structure of the one-dimensional linear filtering problem (6.2.3)–(6.2.4), not merely a weak consequence. Deliberate generalizations/clarifications (general filtration $\mathcal{F}$, possibly degenerate Gaussian $X_0$, explicit measurability of coefficients, a.s. path continuity of $(U, V)$ per ST7 without requiring joint measurability of $(U, V)$) are standard and documented in the note's `## Fidelity` section.
5. **Arbitrary choice / junk values:** **PASS.** No `Classical.choose` is used. There are no partial divisions or matrix inverses; `bounded_away_D` provides a strict positive lower bound `δ > 0` on `abs(D t)`. Integrability of the drift and diffusion terms is enforced inside `IsContinuousItoProcess`.

## Coherence and notes

- `IsLinearFilteringProblem.mk` is the auto-generated constructor with the exact same parameters and fields.
- All documented differences in the vault note's `## Fidelity` section accurately match the Lean definition. No `excess` fields, no vacuity issues, and no hidden arbitrary choices.
