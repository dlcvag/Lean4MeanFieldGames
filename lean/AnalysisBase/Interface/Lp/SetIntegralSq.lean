/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Interface to TauCeti's Cauchy–Schwarz inequality for a set integral

Thin interface layer restating
`TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq`, from
`TauCeti/MeasureTheory/Integral/Bochner/Basic.lean`, in `AnalysisBase.Lp.Upstream`. Nothing is
proved here: library modules use it, through
`AnalysisBase.Lp.sq_integral_le_measureReal_univ_mul`, for the drift term of Øksendal's
Theorem 5.2.1, without importing TauCeti directly.
-/

open MeasureTheory

namespace AnalysisBase.Lp.Upstream

/-- **The Cauchy–Schwarz inequality for a set integral** (TauCeti): over a set `S` of finite
measure, `(∫_S f dμ)² ≤ μ(S) ∫_S f² dμ` for a real function `f` with `f` and `f²` integrable on
`S`. -/
theorem sq_setIntegral_le_measureReal_mul_setIntegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (S : Set Ω) (hS_top : μ S ≠ ⊤)
    (hf : IntegrableOn f S μ) (hf_sq : IntegrableOn (fun x ↦ f x ^ 2) S μ) :
    (∫ x in S, f x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, f x ^ 2 ∂μ :=
  TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq f S hS_top hf hf_sq

end AnalysisBase.Lp.Upstream
