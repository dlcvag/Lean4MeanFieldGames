Verdict: PASS
Rechecked on 20 December 2026; challenge text is unchanged, and `IsLinearFilteringProblem` now includes `ae_continuous_U` and `ae_continuous_V` per owner ruling ST7 (`docs/SPEC_CHANGES.md`, 20 Dec 2026).

# Fidelity Audit: `Linear-Filtering-Observation-Space`

- **Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Observation-Space.md`
- **Lean declaration:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.mem_closure_span_observations_iff`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/LinearFilteringObservationSpace.lean`
- **Spec:** `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean`
- **Source:** MR2001996 — B. Øksendal, *Stochastic Differential Equations* (6th ed., 2003), Section 6.2, Step 2, Lemma 6.2.4, printed pp. 92–93 (with standing assumptions from pp. 86, 88).

## Premises first (from the source)

Before comparing the note or the Lean declaration, the source states:

- **Standing setting (Section 6.2, pp. 86, 88):** On a probability space $(\Omega, \mathcal{F}, P)$ with a filtration $(\mathcal{F}_t)_{t \ge 0}$, we have the one-dimensional linear filtering problem (6.2.3)–(6.2.4):
  - $dX_t = F(t) X_t\,dt + C(t)\,dU_t$,
  - $dZ_t = G(t) X_t\,dt + D(t)\,dV_t$, $Z_0 = 0$,
  where $(U_t, V_t)$ is a 2-dimensional Brownian motion started at $0$, $X_0$ is normally distributed and independent of $\{U_t\}$ and $\{V_t\}$, the deterministic functions $F, C, G, D$ are measurable (tacitly required for the integrals) and bounded on bounded intervals, and $D(t)$ is bounded away from $0$ on bounded intervals.
- **Definition of $L(Z, T)$ (Step 2, p. 92):** For $T \ge 0$, $L(Z, T)$ is the closure in $L^2(P)$ of all linear combinations $c_0 + c_1 Z_{t_1} + \dots + c_k Z_{t_k}$ with $0 \le t_i \le T$ and $c_j \in \mathbb{R}$.
- **Lemma 6.2.4 (p. 93):**
  $$L(Z, T) = \left\{c_0 + \int_0^T f(t)\,dZ_t \;:\; f \in L^2[0, T],\; c_0 \in \mathbb{R}\right\},$$
  where the integral against the Itô process $Z$ is written out as $\int_0^T f(t) G(t) X_t\,dt + \int_0^T f(t) D(t)\,dV_t$ (as in the proof of (6.2.11) on p. 93).
- **Quantifiers:** Universally quantified over the probability space, filtration, processes $(X, Z, U, V)$, coefficients $(F, C, G, D)$ satisfying the linear filtering problem conditions, $T \ge 0$, and $Y \in L^2(P)$. The conclusion asserts existence of $c_0 \in \mathbb{R}$ and $f \in L^2[0, T]$ giving an a.s. equality with $Y$, and conversely.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type u_1}` | typing | Sample space universe-polymorphic carrier type for the probability space. |
| `{mΩ : MeasurableSpace Ω}` | standing | Ambient $\sigma$-algebra on the probability space (Section 6.2, p. 86). |
| `{P : MeasureTheory.Measure Ω}` | standing | Underlying measure on $(\Omega, m\Omega)$. |
| `[MeasureTheory.IsProbabilityMeasure P]` | standing | $P$ is a probability measure (Section 6.2, p. 86). |
| `{X Z U V : NNReal → Ω → ℝ}` | source | State process $X$, observation process $Z$, and 2D driving Brownian motion components $U, V$ on $[0, \infty)$. |
| `{F C G D : NNReal → ℝ}` | source | Deterministic coefficient functions of (6.2.3)–(6.2.4). |
| `{ℱ : MeasureTheory.Filtration NNReal mΩ}` | standing | Ambient filtration $(\mathcal{F}_t)_{t \ge 0}$ with respect to which Brownian motion and Itô integrals are defined. |
| `(h : IsLinearFilteringProblem X Z U V F C G D ℱ P)` | source | Bundles the linear filtering problem hypotheses (6.2.3)–(6.2.4); individual fields expanded below. |
| `h.brownian : IsFilteredPreBrownianMotion (fun t ω ↦ !₂[U t ω, V t ω]) ℱ P` | source | $(U, V)$ is a 2-dimensional Brownian motion for $\mathcal{F}$ started at $0$ (p. 86). |
| `h.ae_continuous_U : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motion `U` (Øksendal p. 15, consistent with ST1 and ST7). |
| `h.ae_continuous_V : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST7) | Almost-sure path continuity of the driving Brownian motion `V` (Øksendal p. 15, consistent with ST1 and ST7). |
| `h.system : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) U ℱ P` | source | System SDE (6.2.3) $dX_t = F(t)X_t\,dt + C(t)\,dU_t$ with jointly measurable, adapted, a.e. continuous paths (pp. 86, 88). |
| `h.observation : IsContinuousItoProcess Z (fun t ω ↦ G t * X t ω) (fun t _ ↦ D t) V ℱ P` | source | Observation SDE (6.2.4) $dZ_t = G(t)X_t\,dt + D(t)\,dV_t$ with jointly measurable, adapted, a.e. continuous paths (pp. 86, 88). |
| `h.observation_zero : ∀ ω, Z 0 ω = 0` | source | Initial condition $Z_0 = 0$ (p. 88). |
| `h.hasGaussianLaw_initial : HasGaussianLaw (X 0) P` | source | $X_0$ is normally distributed (possibly degenerate, matching Appendix A). |
| `h.measurable_F : Measurable F` | standing | Measurability of $F$ required for Lebesgue/Itô integrals and left tacit by the source. |
| `h.measurable_C : Measurable C` | standing | Measurability of $C$ required for the Itô integral and left tacit by the source. |
| `h.measurable_G : Measurable G` | standing | Measurability of $G$ required for the Lebesgue integral and left tacit by the source. |
| `h.measurable_D : Measurable D` | standing | Measurability of $D$ required for the Itô integral and left tacit by the source. |
| `h.bounded : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, abs(F t) ≤ M ∧ abs(C t) ≤ M ∧ abs(G t) ≤ M ∧ abs(D t) ≤ M` | source | Boundedness of $F, C, G, D$ on bounded intervals $[0, T]$ (p. 88). |
| `h.bounded_away_D : ∀ T : ℝ≥0, ∃ δ > 0, ∀ t ≤ T, δ ≤ abs(D t)` | source | $\lvert D(t) \rvert$ bounded away from $0$ on bounded intervals $[0, T]$ (p. 88). |
| `(T : NNReal)` | source | Time horizon $T \ge 0$ in Lemma 6.2.4 (`NNReal` encodes $T \ge 0$). |
| `(Y : ↥(MeasureTheory.Lp ℝ 2 P))` | source | Arbitrary element $Y \in L^2(P)$ tested for membership in $L(Z, T)$. |

## Detailed comparison

1. **Left-hand side $L(Z, T)$:**
   - Lean uses `(Submodule.span ℝ {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨ ∃ t ≤ T, (W : Ω → ℝ) =ᵐ[P] Z t}).topologicalClosure`.
   - Since `Submodule.span ℝ` over `1` and `{Z_t : t ≤ T}` consists exactly of all finite linear combinations $c_0 + c_1 Z_{t_1} + \dots + c_k Z_{t_k}$ ($0 \le t_i \le T$, $c_j \in \mathbb{R}$) represented as elements of `Lp ℝ 2 P`, and every $Z_t$ is in $L^2(P)$ in the linear filtering setting (so no genuine combination is dropped), its topological closure in `Lp ℝ 2 P` matches $L(Z, T)$ exactly.
2. **Right-hand side:**
   - Lean states `∃ (c₀ : ℝ) (f : ℝ≥0 → ℝ), MemLp f 2 (timeVolume 0 T) ∧ (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ c₀ + (∫ t, f t * G t * X t ω ∂(timeVolume 0 T) + itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) ω)`.
   - `MemLp f 2 (timeVolume 0 T)` faithfully represents $f \in L^2[0, T]$.
   - Writing $\int_0^T f(t)\,dZ_t$ as $\int_0^T f(t) G(t) X_t\,dt + \int_0^T f(t) D(t)\,dV_t$ matches the source's expansion of the integral against the Itô process $Z$ on p. 93.
3. **Edge cases and junk values:**
   - At `T = 0`: `timeVolume 0 0` is the zero measure, so both the Lebesgue integral and `itoIntegral` are $0$, $Z_0 = 0$, and $L(Z, 0) = \{c_0 : c_0 \in \mathbb{R}\}$. Both sides agree.
   - For $f \in L^2[0, T]$, boundedness and measurability of $G$ and $D$ on $[0, T]$, together with a.e. continuity of $X$, ensure that $t \mapsto f(t) G(t) X_t(\omega)$ is Lebesgue integrable on $[0, T]$ for $P$-a.e. $\omega$ (so the Bochner integral is genuine, not a junk $0$), and $(t, \omega) \mapsto f(t) D(t)$ belongs to $\mathcal{V}(0, T)$ (so `itoIntegral` is genuine).
   - Both integrals are invariant under a.e. changes to $f$ on $[0, T]$.
   - No `Classical.choose` or arbitrary choice enters the statement.
4. **Constants and witnesses:**
   - The statement is an iff with existential witnesses `c₀ : ℝ` and `f : ℝ≥0 → ℝ` depending on `Y` (and the problem data and `T`), matching the source's set equality. No extraneous uniform constants appear.
5. **Coherence / Fidelity:**
   - All differences noted in the vault note's `## Fidelity` section (explicit measurability of $F, C, G, D$, `Lp ℝ 2 P` membership criterion, expanding $\int f\,dZ$ into drift and diffusion integrals, `timeVolume 0 T`) match the Lean statement and are accurate representations of Øksendal Lemma 6.2.4.
   - No `excess` hypotheses, no weakening of conclusions, no vacuity.
