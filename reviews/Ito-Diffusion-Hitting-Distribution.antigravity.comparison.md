Verdict: PASS

# Fidelity audit: `Ito-Diffusion-Hitting-Distribution`

**Note:** `vault/AnalysisBase/Stochastic/Ito-Diffusion-Hitting-Distribution.md`
**Challenge:** `Challenges.AnalysisBase.Stochastic.HittingDistribution`
**Declarations:** `AnalysisBase.Stochastic.isStoppingTime_firstExitTime_of_isOpen`, `AnalysisBase.Stochastic.isStoppingTime_firstExitTime`, `AnalysisBase.Stochastic.indicator_firstExitTime_shift`, `AnalysisBase.Stochastic.firstExitTime_eq_of_closure_subset`, `AnalysisBase.Stochastic.mem_frontier_of_firstExitTime_eq`, `AnalysisBase.Stochastic.aemeasurable_firstExitTime`, `AnalysisBase.Stochastic.aemeasurable_comp_firstExitTime`, `AnalysisBase.Stochastic.ae_firstExitTime_ne_top_of_isItoDiffusion`, `AnalysisBase.Stochastic.integral_comp_firstExitTime_eq_integral_frontier`
**Source:** Øksendal (6th edition, `MR2001996`), Example 7.2.2 (printed p. 119) and Section 7.2 (7.2.6)–(7.2.9) (printed pp. 122–123).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 7.2 (printed pp. 119 and 122–123):

1. **Example 7.2.2:** For an open set `U`, `τ_U = inf {t > 0 ; X_t ∉ U}` is a stopping time (the printed identity using `K_m` has a misprint, row 5 of `paper_registry/misprints/Oksendal2003.md`). Under a right-continuous filtration containing null sets, `τ_H` is a stopping time for every Borel set `H`.
2. **(7.2.6):** For `η(v) = g(v_{τ_H}) 1_{τ_H < ∞}` and the shifted path `r ↦ w(a + r)`, `η(w(a + ·)) = g(w_{τ_H^a}) 1_{τ_H^a < ∞}`.
3. **(7.2.7):** For Borel `G, H` with `G ⊂⊂ H` (here `closure G ⊆ H`), `τ_H^{τ_G} = τ_H` when `τ_G < ∞`.
4. **Exit boundary:** A continuous path started in `G` lies in `∂G` at `τ_G < ∞`.
5. **Measurability:** For a Polish space `E`, Borel `H`, finite measure `P`, and a.s. continuous process `X` with each `X_t` measurable, both `τ_H^a` and `X_{τ_H^a}` are `AEMeasurable`.
6. **Finiteness from `∂G` and mean value property (7.2.8)–(7.2.9):** For an Itô diffusion `X` started at `x`, family `Y^y` started at `y`, Borel `G, H` with `closure G ⊆ H`, and `τ_H < ∞` a.s. under `Q^x`: (i) `τ_H < ∞` a.s. for `Y^y` for `μ_G^x`-a.e. `y`; (ii) for `x ∈ G` and bounded Borel `f`, `E^x[f(X_{τ_H})] = ∫_{∂G} E^y[f(X_{τ_H})] dμ_G^x(y)`, where `μ_G^x = P.map (X_{τ_G})`.

## Lean signatures reviewed

All 9 declarations in `Challenges/AnalysisBase/Stochastic/HittingDistribution.lean`:

- `isStoppingTime_firstExitTime_of_isOpen` (`hX : Adapted ℱ X`, `hXc : ∀ ω, Continuous (X · ω)`, `hU : IsOpen U`, `hX0 : ∀ ω, X 0 ω ∈ U`)
- `isStoppingTime_firstExitTime` (`[ℱ.IsRightContinuous]`, `[IsFiniteMeasure P]`, `hℱ : ∀ N, P N = 0 → MeasurableSet[ℱ 0] N`, `hX : Adapted ℱ X`, `hXc : ∀ᵐ ω ∂P, Continuous (X · ω)`, `hH : MeasurableSet H`)
- `indicator_firstExitTime_shift` (`H : Set E`, `g : E → ℝ`, `w : ℝ≥0 → E`, `a : ℝ≥0`)
- `firstExitTime_eq_of_closure_subset` (`hGH : closure G ⊆ H`, `hw : Continuous w`, `ha : firstExitTime G 0 w = a`)
- `mem_frontier_of_firstExitTime_eq` (`hw : Continuous w`, `h0 : w 0 ∈ G`, `ha : firstExitTime G 0 w = a`)
- `aemeasurable_firstExitTime` (`[IsFiniteMeasure P]`, `hX : ∀ t, Measurable (X t)`, `hXc : ∀ᵐ ω ∂P, Continuous (X · ω)`, `hH : MeasurableSet H`, `a : ℝ≥0`)
- `aemeasurable_comp_firstExitTime` (same hypotheses, conclusion `AEMeasurable (fun ω ↦ X (firstExitTime H a fun t ↦ X t ω).untopA ω) P`)
- `ae_firstExitTime_ne_top_of_isItoDiffusion` (`hX`, `hY`, `hG`, `hH`, `hGH`, `hτ`)
- `integral_comp_firstExitTime_eq_integral_frontier` (`hX`, `hY`, `hG`, `hH`, `hGH`, `hx : x ∈ G`, `hτ`, `hf`, `hfb`)

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω Ω' : Type*} {mΩ mΩ' : MeasurableSpace Ω}` | typing | Ambient sample spaces and σ-algebras. |
| `{E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]` (thms 1–7) | ruled (plan.md section 14) | Generalizes `ℝ^n` to any Polish space (thms 1, 2, 6, 7), topological space (thms 4, 5), or type (thm 3). Proof sketch: dyadic coding and analytic-set projection hold on any Polish space; pathwise identities use only continuity/topology/sets. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | ruled (docs/SPEC_CHANGES.md) | Arbitrary filtration (with right-continuity and completeness added explicitly in thm 2 where the Debut theorem needs them). |
| `[ℱ.IsRightContinuous]` `(hℱ : ∀ N, P N = 0 → MeasurableSet[ℱ 0] N)` (thm 2) | source | Example 7.2.2 explicitly states the null-set inclusion and right-continuity of the filtration. |
| `[IsFiniteMeasure P]` (thms 2, 6, 7) | ruled (plan.md section 14) | Generalizes probability measure to any finite measure (null-set completion and Lusin's theorem for analytic sets hold for finite measures). |
| `hX : Adapted ℱ X` (thms 1, 2), `hX : ∀ t, Measurable (X t)` (thms 6, 7) | standing | Adaptedness / measurability of the process. |
| `hXc : ∀ ω, Continuous ...` (thm 1), `∀ᵐ ω ∂P, Continuous ...` (thms 2, 6, 7) | standing | Path continuity (everywhere in thm 1 avoids null-set requirements; a.s. in thms 2, 6, 7 where null sets are allowed). |
| `hX0 : ∀ ω, X 0 ω ∈ U` (thm 1) | source | Needed to fix the printed misprint in Example 7.2.2 (row 5 of `paper_registry/misprints/Oksendal2003.md`). |
| `hU : IsOpen U`, `hG : MeasurableSet G`, `hH : MeasurableSet H` | source | Open / Borel sets in Example 7.2.2 and Section 7.2. |
| `hGH : closure G ⊆ H` (thms 4, 8, 9) | source | Reading of `G ⊂⊂ H` without unnecessary compactness of `closure G`. |
| `h0 : w 0 ∈ G` (thm 5), `hx : x ∈ G` (thm 9) | source | Path / diffusion started in `G`. |
| `ha : firstExitTime G 0 w = a` (thms 4, 5) | source | Finite exit time `τ_G(w) = a < ∞`. |
| `hX : IsItoDiffusion X b σ 0 x B ℱ P`, `hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P'` (`exists_lipschitz`, `brownian`, `measurable_brownian`, `ae_continuous_brownian`, `measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top`, `ae_eq`) (thms 8, 9) | ruled (docs/SPEC_CHANGES.md) | Standard specification in `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`. |
| `hτ : ∀ᵐ ω ∂P, firstExitTime H 0 ... ≠ ⊤` (thms 8, 9) | source | `τ_H < ∞` a.s. under `Q^x`. |
| `hf : Measurable f`, `hfb : ∃ M, ∀ y, abs (f y) ≤ M` (thm 9) | source | Bounded Borel function `f` in (7.2.8)–(7.2.9). |

## Conclusion, edge cases, and junk values

- **Misprint fix (thm 1):** Requiring everywhere-continuous paths starting in open `U` gives `IsStoppingTime ℱ τ_U` with no null sets needed and avoids the false printed `K_m` identity (row 5 of `paper_registry/misprints/Oksendal2003.md`).
- **Pathwise identities (thms 3–5):**
  - Thm 3 holds for any `E, H, g, w, a` (no continuity or measurability needed).
  - Thm 4 holds even without `w 0 ∈ G`: if `a = 0`, `firstExitTime H 0 w = firstExitTime H 0 w` is trivial; if `a > 0`, then `w t ∈ G` for all `0 < t < a`, so by continuity `w a ∈ closure G ⊆ H`, and hence `w` does not exit `H` in `(0, a]`, so `τ_H^a = τ_H`.
  - Thm 5 holds for any continuous `w` with `w 0 ∈ G` and `τ_G = a < ∞`: `w a ∈ closure G` (if `a = 0`, `w 0 ∈ G ⊆ closure G`; if `a > 0`, limit from `(0, a)`), and `w a ∉ interior G` (else `w` stays in `G` past `a`), so `w a ∈ frontier G`.
- **Measurability and `untopA` (thms 6–7):** On `{τ_H^a = ⊤}`, `untopA` picks a constant time `c : ℝ≥0`, and `ω ↦ X c ω` is measurable, so `aemeasurable_comp_firstExitTime` holds cleanly even without `τ_H^a < ∞`.
- **Mean value property (thms 8–9):** Thm 8 holds without `x ∈ G` because `τ_G ≤ τ_H < ∞` a.s. (since `G ⊆ closure G ⊆ H`). In thm 9, `hx : x ∈ G` guarantees the harmonic measure `μ_G^x = P.map (X_{τ_G})` is supported on `frontier G` (`∂G`), matching the integral domain `∫ y in frontier G`.
- **Witness dependence:** No existential witnesses in any conclusion.

## Fidelity section check

The note's Fidelity section accurately documents the pathwise reading of (7.2.6)–(7.2.7), `closure G ⊆ H`, `Y^y` on one space, finiteness `μ_G^x`-a.e., the harmonic measure as `P.map`, the unaugmented filtration in thms 8–9, the misprint fix for open sets (row 5), the explicit right-continuity assumption in thm 2, and the generalization to Polish spaces.

## Verdict

PASS. All nine theorems faithfully formalize Øksendal's Example 7.2.2 and (7.2.6)–(7.2.9).
