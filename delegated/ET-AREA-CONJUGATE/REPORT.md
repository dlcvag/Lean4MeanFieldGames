# Report: ET-AREA-CONJUGATE

## Summary

Formalized all four requested results from Chapter V, Section 1 of I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999, pp. 118–121) in two modules:

### `lean/AnalysisBase/Convex/AreaConjugate.lean`
- **`AnalysisBase.Convex.conjugate_area_pointwise`** (`(1.6)`–`(1.8)`, p. 118): in a real inner product space `E`, computes `conjugate (fun ξ => √(1 + ‖ξ‖²)) (innerSL ℝ a) = if ‖a‖ ≤ 1 then -√(1 - ‖a‖²) else ⊤`.
- **`AnalysisBase.Convex.conjugate_area_integral`** (Lemma V.1.1, p. 118): on a finite measure space `(X, μ)` and a separable real inner product space `E`, for `G(u) = ∫ √(1 + ‖u x‖²) dμ` on `L¹(μ; E)` and `v ∈ L^∞(μ; E)`, computes `G*(v) = if ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 then -∫ √(1 - ‖v x‖²) dμ else ⊤` via `AnalysisBase.Convex.conjugate_integral`.
- **`AnalysisBase.Convex.area_pointwise_fenchel_eq_iff`** (Remark V.1.1, pointwise, `(1.9)`–`(1.12)`, p. 119): proves `√(1 + ‖ξ‖²) + g*(a) = ⟪a, ξ⟫ ↔ (‖a‖ < 1 ∧ ξ = (√(1 - ‖a‖²))⁻¹ • a) ↔ a = (√(1 + ‖ξ‖²))⁻¹ • ξ`.
- **`AnalysisBase.Convex.area_integral_fenchel_eq_iff`** (Remark V.1.1, integral, `(1.9)`–`(1.12)`, p. 119): proves the corresponding almost-everywhere characterization of `G(u) + G*(v) = ⟨v, u⟩` for `u ∈ L¹(μ; E)` and `v ∈ L^∞(μ; E)`.

### `lean/AnalysisBase/Convex/ApproximateExtremality.lean`
- **`AnalysisBase.Convex.approximate_extremality_of_minimizing_sequence`** (Proposition V.1.2, `(1.22)`–`(1.28)`, p. 121): for proper `F : V → EReal`, `G : Y → EReal` and `Λ : V →L[ℝ] Y` with finite primal infimum `inf 𝒫 = sup_{q ∈ Y*} (-F*(Λ* q) - G*(-q))` attained at `pstar_bar`, any minimizing sequence `v_m` with `F(v_m) + G(Λ v_m) = inf 𝒫 + ρ_m` (`0 ≤ ρ_m`) satisfies `Λ* pstar_bar ∈ ∂_{ρ_m} F(v_m)` and `-pstar_bar ∈ ∂_{ρ_m} G(Λ v_m)` (stated inline without introducing a new `ε`-subdifferential definition).

## Book Corrections & Notes

- **Printed `(1.8)` on p. 118:** prints `ρ = -p*(x) / [1 - |p*(x)|²]^{1/2}`, which has a spurious minus sign and writes `ρ` (the norm) for the vector maximizer `ξ`. The true maximizer for `‖a‖ < 1` is `ξ = (√(1 - ‖a‖²))⁻¹ • a`, matching `(1.11)` on p. 119.
- **Proposition V.1.2 on p. 121:** added explicit finiteness hypotheses `infP ≠ ⊥` and `infP ≠ ⊤` that the book uses silently.
- Reused `AnalysisBase.Convex.conjugate_integral` (`lean/AnalysisBase/Convex/IntegralConjugate.lean`) and `AnalysisBase.Convex.conjugate` / `IsProper` (`lean/AnalysisBase/Spec/Convex/Basic.lean`).
- Statement proposals and design notes are recorded in `docs/proposals/ET-AREA-CONJUGATE.md`.
- **New definitions:** none.
- **Unfinished items:** none.

## Verification

- `lake build AnalysisBase.Convex.AreaConjugate AnalysisBase.Convex.ApproximateExtremality check_axioms`: succeeded (0 errors).
- `lake exe check_axioms AnalysisBase.Convex.AreaConjugate AnalysisBase.Convex.ApproximateExtremality`: `check_axioms: OK (44 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11358 declarations in 473 modules)`, `check_axioms: OK (10519 declarations)`, both book PDFs built, `coherence: 549 notes, 0 problems`).
