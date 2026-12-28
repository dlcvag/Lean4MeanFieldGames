/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Local and Endpoint Corollaries of the Kolmogorov–Riesz Compactness Theorem

Independent challenge statements for `AnalysisBase.Lp.KolmogorovRieszCorollaries`.
The tightness criterion covers `1 ≤ p ≤ ∞`. Local compactness and convolution
compactness here cover `1 ≤ p < ∞`.
-/

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace AnalysisBase.Lp

/-- **Local Kolmogorov–Riesz compactness theorem** (Brezis, Theorem 4.26, printed p. 111). -/
theorem kolmogorov_riesz_local {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)))
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤) :
    IsCompact (closure (Set.range fun i => ((hf i).restrict Ω).toLp (f i))) := by
  sorry

/-- **Kolmogorov–Riesz compactness theorem under tightness**
for `1 ≤ p ≤ ∞`. Brezis, Corollary 4.27, covers the finite exponents (printed pp. 113–114).
The project extends the criterion to `p = ∞`. -/
theorem kolmogorov_riesz_tight {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i, MemLp (f i) p volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hf i).toLp (f i)))
    (h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ → ∀ i,
      eLpNorm (fun x => f i (x + h) - f i x) p volume < ENNReal.ofReal ε)
    (h_tight : ∀ ε : ℝ, 0 < ε → ∃ Ω : Set (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ ∀ i,
        eLpNorm (f i) p (volume.restrict Ωᶜ) < ENNReal.ofReal ε) :
    IsCompact (closure (Set.range fun i => (hf i).toLp (f i))) := by
  sorry

/-- **Compactness of convolution with an `L¹` kernel**
(Brezis, Corollary 4.28, printed p. 114). -/
theorem convolution_compactness {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {ι : Type*} {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ∀ i, MemLp (u i) p volume)
    (h_bdd : Bornology.IsBounded (Set.range fun i => (hu i).toLp (u i)))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤) :
    ∃ hconv : ∀ i, MemLp (G ⋆[lsmul ℝ ℝ, volume] u i) p volume,
      IsCompact (closure (Set.range fun i =>
        ((hconv i).restrict Ω).toLp (G ⋆[lsmul ℝ ℝ, volume] u i))) := by
  sorry

end AnalysisBase.Lp
