Verdict: PASS
Rechecked on 20 December 2026; `IsLinearFilteringProblemMultidim` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026), consistent with ST1 and Øksendal p. 15.

# Fidelity Audit: `Linear-Filtering-Problem-Multidim`

- **Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Problem-Multidim.md`
- **Lean declarations:** `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim`, `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim.mk`
- **Spec:** `lean/AnalysisBase/Spec/Stochastic/LinearFilteringMultidim.lean`
- **Source:** MR2001996 — B. Øksendal, *Stochastic Differential Equations* (6th ed., 2003), Section 6.3, equations (6.3.1)–(6.3.2), printed p. 107, together with the standing conditions of Section 6.2, printed pp. 86 and 88.

## Premises first (from the source)

Before comparing the note or the Lean declaration, the source specifies:

- **Dimensions and space (pp. 86, 107):** On a probability space $(\Omega, \mathcal{F}, P)$ corresponding to a $(p + r)$-dimensional Brownian motion $(U_t, V_t)$ started at $0$, with state $X_t \in \mathbb{R}^n$, observations $Z_t \in \mathbb{R}^m$, and deterministic matrix functions $F(t) \in \mathbb{R}^{n \times n}$, $C(t) \in \mathbb{R}^{n \times p}$, $G(t) \in \mathbb{R}^{m \times n}$, $D(t) \in \mathbb{R}^{m \times r}$:
  - **(6.3.1) linear system:** $dX_t = F(t) X_t\,dt + C(t)\,dU_t$,
  - **(6.3.2) linear observations:** $dZ_t = G(t) X_t\,dt + D(t)\,dV_t$.
- **Conditions carried over from Section 6.2 (p. 88):** $F, C, G, D$ are bounded on bounded intervals (and tacitly measurable so the integrals are defined), $Z_0 = 0$, $X_0$ is normally distributed and independent of $\{U_t\}$ and $\{V_t\}$, and the processes $X, Z$ are Itô processes (continuous-path convention).
- **Multidimensional non-degeneracy condition on $D$ (p. 107):** $D(t) D(t)^T$ is invertible for all $t$, and $(D(t) D(t)^T)^{-1}$ is bounded on every bounded $t$-interval.
- **Note:** The constructor `IsLinearFilteringProblemMultidim.mk` packages exactly the same parameters and structure fields as `IsLinearFilteringProblemMultidim`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type u_1}` | typing | Sample space universe-polymorphic carrier type. |
| `{mΩ : MeasurableSpace Ω}` | standing | Ambient $\sigma$-algebra on the sample space (p. 86). |
| `{n m p r : ℕ}` | source | Dimensions of state $X \in \mathbb{R}^n$, observation $Z \in \mathbb{R}^m$, and driving Brownian motions $U \in \mathbb{R}^p$, $V \in \mathbb{R}^r$ (p. 107). |
| `(X : NNReal → Ω → EuclideanSpace ℝ (Fin n))` | source | State process $X_t \in \mathbb{R}^n$ for $t \ge 0$. |
| `(Z : NNReal → Ω → EuclideanSpace ℝ (Fin m))` | source | Observation process $Z_t \in \mathbb{R}^m$ for $t \ge 0$. |
| `(U : NNReal → Ω → EuclideanSpace ℝ (Fin p))` | source | System Brownian motion $U_t \in \mathbb{R}^p$ for $t \ge 0$. |
| `(V : NNReal → Ω → EuclideanSpace ℝ (Fin r))` | source | Observation Brownian motion $V_t \in \mathbb{R}^r$ for $t \ge 0$. |
| `(F : NNReal → Matrix (Fin n) (Fin n) ℝ)` | source | Drift matrix $F(t) \in \mathbb{R}^{n \times n}$ in (6.3.1). |
| `(C : NNReal → Matrix (Fin n) (Fin p) ℝ)` | source | Diffusion matrix $C(t) \in \mathbb{R}^{n \times p}$ in (6.3.1). |
| `(G : NNReal → Matrix (Fin m) (Fin n) ℝ)` | source | Observation matrix $G(t) \in \mathbb{R}^{m \times n}$ in (6.3.2). |
| `(D : NNReal → Matrix (Fin m) (Fin r) ℝ)` | source | Observation noise matrix $D(t) \in \mathbb{R}^{m \times r}$ in (6.3.2). |
| `(ℱ : MeasureTheory.Filtration NNReal mΩ)` | standing | Ambient filtration $(\mathcal{F}_t)_{t \ge 0}$ with respect to which $(U, V)$ is a Brownian motion and $X, Z$ are adapted Itô processes. |
| `(P : MeasureTheory.Measure Ω)` | standing | Underlying measure on $(\Omega, m\Omega)$ (note `IsFilteredPreBrownianMotion` carries probability measure structure when used in theorems). |
| `brownian : IsFilteredPreBrownianMotion (fun t ω ↦ WithLp.toLp 2 (Fin.append (U t ω).ofLp (V t ω).ofLp)) ℱ P` | source | $(U, V)$ is a $(p + r)$-dimensional Brownian motion for $\mathcal{F}$ started at $0$ (p. 86). |
| `ae_continuous_U : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of `U` (Øksendal p. 15, consistent with ST1 and ST7). |
| `ae_continuous_V : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `system : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j) U ℱ P` | source | System equation (6.3.1) $dX_t = F(t) X_t\,dt + C(t)\,dU_t$, expanded coordinate-wise. |
| `measurable_state : Measurable (Function.uncurry X)` | standing | Joint measurability of $(t, \omega) \mapsto X_t(\omega)$ required for the Lebesgue and Itô integrals. |
| `adapted_state : Adapted ℱ X` | standing | Adaptedness of $X$ to $\mathcal{F}$ (ensures $X_0$ is $\mathcal{F}_0$-measurable and hence independent of $(U, V)$). |
| `ae_continuous_state : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω` | standing | Source's continuous-version convention for Itô processes (stated explicitly here because `IsItoProcessMultidim` does not bundle continuity). |
| `observation : IsItoProcessMultidim Z (fun k t ω ↦ ∑ j, G t k j * X t ω j) (fun k l t _ ↦ D t k l) V ℱ P` | source | Observation equation (6.3.2) $dZ_t = G(t) X_t\,dt + D(t)\,dV_t$, expanded coordinate-wise. |
| `measurable_observation : Measurable (Function.uncurry Z)` | standing | Joint measurability of $(t, \omega) \mapsto Z_t(\omega)$. |
| `adapted_observation : Adapted ℱ Z` | standing | Adaptedness of $Z$ to $\mathcal{F}$. |
| `ae_continuous_observation : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω` | standing | Source's continuous-version convention for Itô processes. |
| `observation_zero : ∀ ω, Z 0 ω = 0` | source | Initial condition $Z_0 = 0$ (p. 88). |
| `hasGaussianLaw_initial : HasGaussianLaw (X 0) P` | source | $X_0$ is normally distributed in $\mathbb{R}^n$ (possibly degenerate, matching Appendix A). |
| `measurable_F : ∀ i j, Measurable fun t ↦ F t i j` | standing | Entrywise measurability of $F$, tacit in the source and required for integration. |
| `measurable_C : ∀ i j, Measurable fun t ↦ C t i j` | standing | Entrywise measurability of $C$, tacit in the source. |
| `measurable_G : ∀ k j, Measurable fun t ↦ G t k j` | standing | Entrywise measurability of $G$, tacit in the source. |
| `measurable_D : ∀ k l, Measurable fun t ↦ D t k l` | standing | Entrywise measurability of $D$, tacit in the source. |
| `bounded : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, abs(F t i j) ≤ M) ∧ (∀ i j, abs(C t i j) ≤ M) ∧ (∀ k j, abs(G t k j) ≤ M) ∧ ∀ k l, abs(D t k l) ≤ M` | source | Entrywise boundedness of $F, C, G, D$ on every bounded interval $[0, T]$ (equivalent to any matrix norm bound in finite dimensions). |
| `isUnit_mul_transpose : ∀ t, IsUnit (D t * (D t)ᵀ)` | source | Invertibility of $D(t) D(t)^T$ for every $t \ge 0$ (p. 107). |
| `bounded_inv : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ k l, abs((D t * (D t)ᵀ)⁻¹ k l) ≤ M` | source | Entrywise boundedness of $(D(t) D(t)^T)^{-1}$ on every bounded interval $[0, T]$ (p. 107). |

## Separate definition verdicts

1. **Body:** **PASS.** Each field encodes the corresponding condition of (6.3.1)–(6.3.2), pp. 86, 88, 107, and Øksendal's standing convention (p. 15): `Fin.append` packs $(U, V)$ into $\mathbb{R}^{p + r}$, `ae_continuous_U` and `ae_continuous_V` give a.s. path continuity of the driving Brownian motions (ST7), matrix-vector products are written accurately as coordinate sums `∑ j, F t i j * X t ω j` and `∑ j, G t k j * X t ω j`, entrywise boundedness matches norm boundedness in finite dimensions, and `isUnit_mul_transpose` with `bounded_inv` matches the condition on $D(t) D(t)^T$ verbatim.
2. **Carrier / type:** **PASS.** `IsLinearFilteringProblemMultidim ... : Prop` is a propositional predicate on `EuclideanSpace ℝ (Fin _)` processes, `Matrix (Fin _) (Fin _) ℝ` coefficients, `Filtration NNReal mΩ`, and `Measure Ω`, matching the source's Euclidean and matrix setting.
3. **Representative independence (well-definedness):** **PASS.** The predicate imposes conditions directly on the supplied processes, filtration, measure, and coefficient functions; there is no quotienting issue. Note `observation_zero` asks `∀ ω, Z 0 ω = 0` pointwise (stronger only by a null set than a.s., documented in the note's Fidelity section), and `ae_continuous_U`/`ae_continuous_V`/`ae_continuous_state`/`ae_continuous_observation` use a.e. equality.
4. **Characterization:** **PASS.** The structure fields characterize (6.3.1)–(6.3.2) with the Section 6.2–6.3 hypotheses rather than merely giving a weak necessary condition. The slight generalizations/clarifications (general filtration $\mathcal{F}$, possibly degenerate Gaussian $X_0$, explicit measurability of coefficients, a.s. path continuity of $U, V$ per ST7 without requiring joint measurability of $(U, V)$, explicit a.e. path continuity of $X, Z$) are standard and documented in the note's `## Fidelity` section.
5. **Arbitrary choice / junk values:** **PASS.** No `Classical.choose` is used. In `bounded_inv`, the matrix inverse `(D t * (D t)ᵀ)⁻¹` is guarded by `isUnit_mul_transpose : ∀ t, IsUnit (D t * (D t)ᵀ)`, so it is always the genuine two-sided inverse and never hits Mathlib's non-invertible junk value `0`. All stochastic and Lebesgue integrals are inside `IsItoProcessMultidim`, which bundles integrability hypotheses.

## Coherence and notes

- `IsLinearFilteringProblemMultidim.mk` is the auto-generated structure constructor with the exact same fields and binds no extra hypotheses.
- All documented differences in the vault note's `## Fidelity` section accurately reflect the Lean definition. No `excess` fields, no vacuity issues, and no hidden arbitrary choices.
