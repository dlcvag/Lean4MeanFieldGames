/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxCompactness
import AnalysisBase.BoundedVariation.RectangleDerivative
import AnalysisBase.Sobolev.RectangleZeroSlices
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Monotone
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Estimates

/-!
# Compactness of the regularized solutions

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Corollary 3.20
(`cor:compactness`, lines 1305-1314): for `ε_k → 0` and solutions `ψ^{ε_k}` of the regularized
variational inequality, a subsequence converges in `L¹(Ω)` and almost everywhere to a function
`ψ` of bounded variation, the derivative measures converge weakly, and `D_x ψ + φ⁰_x ≥ 0`.

The proof follows the paper: the estimates (`exists_uniform_estimates`) bound `ψ^ε_t`, `ψ^ε_x` in
`L¹`; the Poincaré inequality of the library (the paper uses it silently) bounds `ψ^ε` itself;
`RectW1p0.memBV_and_variation_le` puts `ψ^ε` in the library's `BV` with bounded variation;
`bv_box_compactness` gives the subsequence and the limit; the derivative measures and their weak
convergence and the sign come from `RectangleDerivative`.

The conclusion is bundled in `CompactnessLimit`, to be taken as one hypothesis by the next steps.
The bridge between the boxes of `E 2` and the rectangle of `ℝ × ℝ` is a few lines
(`compact_box_eq`, `compact_eLpNorm_plane`, `compact_integrable_plane`), since the library's
bridge is private.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.BoundedVariation
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section Compactness

/-! ## 1. The plane bridge -/

theorem compact_measurePreserving :
    MeasurePreserving (fun x : E 2 => (x 0, x 1)) volume volume := by
  change MeasurePreserving (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) volume volume
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem compact_measurableEmbedding : MeasurableEmbedding (fun x : E 2 => (x 0, x 1)) :=
  ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).measurableEmbedding

/-- The point `(s, t)` as an element of `E 2`. -/
def compact_pt (s t : ℝ) : E 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t]

theorem compact_pt_eq (x : E 2) : compact_pt (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> first | rfl | simp [compact_pt]

/-- The box of `E 2` with corners `(0,0)` and `(T,1)` is the preimage of the rectangle. -/
theorem compact_box_eq (T : ℝ) :
    {x : E 2 | ∀ i, x i ∈ Ioo (compact_pt 0 0 i) (compact_pt T 1 i)} =
      (fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) := by
  ext x
  simp only [mem_setOf_eq, mem_preimage, mem_prod, Fin.forall_fin_two]
  first | exact Iff.rfl | simp [compact_pt]

theorem compact_eLpNorm_plane {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (g : ℝ × ℝ → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    eLpNorm (fun x : E 2 => g (x 0, x 1)) 1
      (volume.restrict ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω)) = eLpNorm g 1 (volume.restrict Ω) := by
  have hmp := compact_measurePreserving.restrict_preimage hΩ
  have hg' : AEStronglyMeasurable (fun x : E 2 => g (x 0, x 1))
      (volume.restrict ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω)) :=
    hg.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  rw [eLpNorm_one_eq_lintegral_enorm hg', eLpNorm_one_eq_lintegral_enorm hg]
  exact (compact_measurePreserving.restrict_preimage hΩ).lintegral_comp_emb
    compact_measurableEmbedding (fun z => ‖g z‖ₑ)

theorem compact_integrable_plane {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) {g : ℝ × ℝ → ℝ} :
    Integrable (fun x : E 2 => g (x 0, x 1))
      (volume.restrict ((fun x : E 2 => (x 0, x 1)) ⁻¹' Ω)) ↔ IntegrableOn g Ω volume :=
  (compact_measurePreserving.restrict_preimage hΩ).integrable_comp_emb
    compact_measurableEmbedding

theorem compact_eLpNorm_le {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : IntegrableOn f Ω volume) (h : ∫ z in Ω, |f z| ≤ C) :
    eLpNorm f 1 (volume.restrict Ω) ≤ ENNReal.ofReal C := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hf]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using h)

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-! ## 2. One function of `W`: integrability, integration by parts, derivative measures -/

theorem compact_integrableOn (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) :
    IntegrableOn (Wv hT q w) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume ∧
      IntegrableOn (Wt hT q w) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume ∧
      IntegrableOn (Wx hT q w) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
  ⟨(Lp.memLp (RectW1p0.valueMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).integrable
      (Fact.out : 1 ≤ ENNReal.ofReal q),
    (Lp.memLp (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).integrable
      (Fact.out : 1 ≤ ENNReal.ofReal q),
    (Lp.memLp (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).integrable
      (Fact.out : 1 ≤ ENNReal.ofReal q)⟩

theorem compact_fderivWithin_congr {T : ℝ} (f : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, f z * fderiv ℝ ζ z v) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        f z * fderivWithin ℝ ζ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) z v := by
  refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z hz => ?_
  have hnhds : Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change f z * fderiv ℝ ζ z v = f z * fderivWithin ℝ ζ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) z v
  rw [fderivWithin_of_mem_nhds hnhds]

/-- Weak `t`-derivative of `w ∈ W` against every `C¹` test function. -/
theorem compact_ibp_t (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) {ζ : ℝ × ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) :
    (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wt hT q w z) =
      -∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q w z * fderiv ℝ ζ z (1, 0) := by
  obtain ⟨-, -, h⟩ := RectW1p0.ibp_fst w hζ.contDiffOn
  rw [compact_fderivWithin_congr, ← h]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

/-- Weak `x`-derivative of `w ∈ W` against every `C¹` test function. -/
theorem compact_ibp_x (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) {ζ : ℝ × ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) :
    (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wx hT q w z) =
      -∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q w z * fderiv ℝ ζ z (0, 1) := by
  obtain ⟨-, -, h⟩ := RectW1p0.ibp_snd w hζ.contDiffOn
  rw [compact_fderivWithin_congr, ← h]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

/-- The signed measure `f dz` on the open rectangle. -/
def compact_mu (T : ℝ) (f : ℝ × ℝ → ℝ) : SignedMeasure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)).withDensityᵥ f

/-- The derivative measures of `w ∈ W` are `w_t dz` and `w_x dz`. -/
theorem compact_deriv_measures (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) :
    (∀ A, MeasurableSet A → compact_mu T (Wt hT q w) A =
      ∫ z in A ∩ (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1), Wt hT q w z) ∧
    (∀ A, MeasurableSet A → compact_mu T (Wx hT q w) A =
      ∫ z in A ∩ (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1), Wx hT q w z) ∧
    (∀ A, MeasurableSet A → Disjoint A (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) →
      compact_mu T (Wt hT q w) A = 0 ∧ compact_mu T (Wx hT q w) A = 0) ∧
    (∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q w z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂(compact_mu T (Wt hT q w)).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(compact_mu T (Wt hT q w)).toJordanDecomposition.negPart) ∧
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q w z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂(compact_mu T (Wx hT q w)).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(compact_mu T (Wx hT q w)).toJordanDecomposition.negPart)) := by
  obtain ⟨hI, hIt, hIx⟩ := compact_integrableOn hT w
  have hibpT : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q w z * fderiv ℝ ζ z (1, 0)) =
        -(∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wt hT q w z * ζ z) := by
    intro ζ h1 _ _
    have e : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wt hT q w z * ζ z) =
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wt hT q w z :=
      integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    rw [e, compact_ibp_t hT w h1, neg_neg]
  have hibpX : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q w z * fderiv ℝ ζ z (0, 1)) =
        -(∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wx hT q w z * ζ z) := by
    intro ζ h1 _ _
    have e : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wx hT q w z * ζ z) =
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wx hT q w z :=
      integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    rw [e, compact_ibp_x hT w h1, neg_neg]
  obtain ⟨-, -, hAt, hAx, hdis, hcont, -⟩ :=
    rectangle_bv_derivatives_of_weakDeriv hI hIt hIx (fun ζ h1 h2 h3 => hibpT ζ h1 h2 h3)
      (fun ζ h1 h2 h3 => hibpX ζ h1 h2 h3)
  unfold compact_mu
  refine ⟨hAt, hAx, hdis, fun ζ h1 h2 h3 => ?_⟩
  obtain ⟨-, -, -, -, -, -, et, ex⟩ := hcont ζ h1.continuous h2
  have e1 : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wt hT q w z * ζ z) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wt hT q w z :=
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have e2 : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wx hT q w z * ζ z) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wx hT q w z :=
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  exact ⟨by rw [hibpT ζ h1 h2 h3, et, e1], by rw [hibpX ζ h1 h2 h3, ex, e2]⟩

/-- Weak-derivative form of the test-function identity with continuous test functions. -/
theorem compact_jordan_eq (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) {ζ : ℝ × ℝ → ℝ}
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) :
    ((∫ z, ζ z ∂(compact_mu T (Wt hT q w)).toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂(compact_mu T (Wt hT q w)).toJordanDecomposition.negPart) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wt hT q w z ∧
    ((∫ z, ζ z ∂(compact_mu T (Wx hT q w)).toJordanDecomposition.posPart) -
        ∫ z, ζ z ∂(compact_mu T (Wx hT q w)).toJordanDecomposition.negPart) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wx hT q w z := by
  obtain ⟨hI, hIt, hIx⟩ := compact_integrableOn hT w
  obtain ⟨-, -, -, -, -, hcont, -⟩ :=
    rectangle_bv_derivatives_of_weakDeriv hI hIt hIx
      (fun ζ h1 _ _ => by
        have e : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wt hT q w z * ζ z) =
            ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wt hT q w z :=
          integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
        rw [e, compact_ibp_t hT w h1, neg_neg])
      (fun ζ h1 _ _ => by
        have e : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wx hT q w z * ζ z) =
            ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wx hT q w z :=
          integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
        rw [e, compact_ibp_x hT w h1, neg_neg])
  obtain ⟨-, -, -, -, -, -, et, ex⟩ := hcont ζ hζ hc
  exact ⟨et, ex⟩

/-- `w ∈ W` is in `BV` with variation at most `C + C` when `‖w_t‖₁, ‖w_x‖₁ ≤ C`. -/
theorem compact_bv (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) {C : ℝ}
    (h1 : ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wt hT q w z| ≤ C)
    (h2 : ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wx hT q w z| ≤ C) :
    MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))
        (fun x => Wv hT q w (x 0, x 1)) ∧
      variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))
        (fun x => Wv hT q w (x 0, x 1)) ≤ ENNReal.ofReal (C + C) := by
  obtain ⟨hm, hv⟩ := RectW1p0.memBV_and_variation_le w
  exact ⟨hm, hv.trans (ENNReal.ofReal_le_ofReal (add_le_add h1 h2))⟩

/-! ## 3. Compactness in `BV` -/

/-- Steps `bounded in BV ⇒ compactness` of Corollary 3.20: a subsequence converges in `L¹` to
a limit function of bounded variation. -/
theorem compact_core (hT : 0 < T) (ψ : ℕ → W hT (ENNReal.ofReal q)) {C : ℝ}
    (hWt : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wt hT q (ψ k) z| ≤ C)
    (hWx : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wx hT q (ψ k) z| ≤ C)
    (hWv : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wv hT q (ψ k) z| ≤ C) :
    ∃ (φ : ℕ → ℕ) (lim : ℝ × ℝ → ℝ), StrictMono φ ∧
      MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))
        (fun x => lim (x 0, x 1)) ∧
      Tendsto (fun k => eLpNorm (Wv hT q (ψ (φ k)) - lim) 1
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))) atTop (𝓝 0) := by
  have hΩ : MeasurableSet (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hfin : ENNReal.ofReal C + ENNReal.ofReal (C + C) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hbound : (⨆ k, (eLpNorm (fun x : E 2 => Wv hT q (ψ k) (x 0, x 1)) 1
      (volume.restrict ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))) +
      variation ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))
        (fun x : E 2 => Wv hT q (ψ k) (x 0, x 1)))) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun k => ?_) hfin
    refine add_le_add ?_ (compact_bv hT (ψ k) (hWt k) (hWx k)).2
    rw [compact_eLpNorm_plane hΩ _ (compact_integrableOn hT (ψ k)).1.aestronglyMeasurable]
    exact compact_eLpNorm_le (compact_integrableOn hT (ψ k)).1 (hWv k)
  have key := bv_box_compactness (a := compact_pt 0 0) (b := compact_pt T 1)
    (u := fun k x => Wv hT q (ψ k) (x 0, x 1))
    (by rw [compact_box_eq]; exact fun k => (compact_bv hT (ψ k) (hWt k) (hWx k)).1)
    (by rw [compact_box_eq]; exact hbound)
  obtain ⟨v, φ, hφ, hvBV, hL1, -⟩ := key
  rw [compact_box_eq] at hvBV hL1
  obtain ⟨lim, hlim⟩ : ∃ lim : ℝ × ℝ → ℝ, ∀ x : E 2, v x = lim (x 0, x 1) :=
    ⟨fun z => v (compact_pt z.1 z.2), fun x => by
      change v x = v (compact_pt (x 0) (x 1))
      rw [compact_pt_eq]⟩
  have hfun : (fun x : E 2 => lim (x 0, x 1)) = v := funext fun x => (hlim x).symm
  have hBV : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))
      (fun x => lim (x 0, x 1)) := by rw [hfun]; exact hvBV
  have hint : IntegrableOn lim (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    (compact_integrable_plane hΩ).mp hBV.1
  refine ⟨φ, lim, hφ, hBV, ?_⟩
  · refine hL1.congr fun k => ?_
    have := compact_eLpNorm_plane hΩ (Wv hT q (ψ (φ k)) - lim)
      ((compact_integrableOn hT (ψ (φ k))).1.sub hint).aestronglyMeasurable
    rw [← this]
    congr 1
    funext x
    simp [hlim]

/-! ## 4. The bundle -/

/-- The conclusion of Corollary 3.20 (`cor:compactness`, lines 1305-1314), bundled: a subsequence
`ψ (phi k)` of the regularized solutions, its limit `lim ∈ BV(Ω)` with derivative measures `νt`,
`νx`, and all the convergence facts, together with the uniform bounds along the subsequence. -/
structure CompactnessLimit (T : ℝ) (hT : 0 < T) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    (m₀ mT : ℝ → ℝ) (ε : ℕ → ℝ) (ψ : ℕ → W hT (ENNReal.ofReal q)) (κ : ℝ) where
  /-- The subsequence. -/
  phi : ℕ → ℕ
  strictMono : StrictMono phi
  eps_pos : ∀ k, 0 < ε (phi k)
  eps_le_one : ∀ k, ε (phi k) ≤ 1
  eps_tendsto : Tendsto (fun k => ε (phi k)) atTop (𝓝 0)
  mem_admissible : ∀ k, ψ (phi k) ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT
  /-- The constant of the estimates. -/
  C : ℝ
  energy_integrable : ∀ k, Integrable (fun z => |Wt hT q (ψ (phi k)) z +
      partialT T (phi0 T m₀ mT) z| ^ κ /
      |Wx hT q (ψ (phi k)) z + partialX T (phi0 T m₀ mT) z + ε (phi k)| ^ (κ - 1))
    (rectMeasure 0 T 0 1)
  energy_le : ∀ k, ∫ z, |Wt hT q (ψ (phi k)) z + partialT T (phi0 T m₀ mT) z| ^ κ /
      |Wx hT q (ψ (phi k)) z + partialX T (phi0 T m₀ mT) z + ε (phi k)| ^ (κ - 1)
      ∂(rectMeasure 0 T 0 1) ≤ C
  Wt_le : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wt hT q (ψ (phi k)) z| ≤ C
  Wx_le : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wx hT q (ψ (phi k)) z| ≤ C
  Wv_le : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wv hT q (ψ (phi k)) z| ≤ C
  /-- Weak derivatives of the sequence, against every `C¹` test function. -/
  ibp_t : ∀ k (ζ : ℝ × ℝ → ℝ), ContDiff ℝ 1 ζ →
    (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wt hT q (ψ (phi k)) z) =
      -∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q (ψ (phi k)) z * fderiv ℝ ζ z (1, 0)
  ibp_x : ∀ k (ζ : ℝ × ℝ → ℝ), ContDiff ℝ 1 ζ →
    (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wx hT q (ψ (phi k)) z) =
      -∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, Wv hT q (ψ (phi k)) z * fderiv ℝ ζ z (0, 1)
  /-- The limit `ψ ∈ BV(Ω)` and its derivative measures `D_t ψ`, `D_x ψ`. -/
  lim : ℝ × ℝ → ℝ
  νt : SignedMeasure (ℝ × ℝ)
  νx : SignedMeasure (ℝ × ℝ)
  memBV : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))
    (fun x => lim (x 0, x 1))
  integrableOn_lim : IntegrableOn lim (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume
  carried_t : ∀ A, MeasurableSet A → Disjoint A (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) → νt A = 0
  carried_x : ∀ A, MeasurableSet A → Disjoint A (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) → νx A = 0
  lim_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
    tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
    (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z (1, 0)) =
      -integralSigned νt ζ ∧
    (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z (0, 1)) =
      -integralSigned νx ζ
  /-- Convergence in `L¹(Ω)` and almost everywhere. -/
  tendsto_L1 : Tendsto (fun k => ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
    |Wv hT q (ψ (phi k)) z - lim z|) atTop (𝓝 0)
  tendsto_eLpNorm : Tendsto (fun k => eLpNorm (Wv hT q (ψ (phi k)) - lim) 1
    (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))) atTop (𝓝 0)
  tendsto_ae : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)),
    Tendsto (fun k => Wv hT q (ψ (phi k)) z) atTop (𝓝 (lim z))
  /-- Weak convergence of the derivative measures `ψ_t dz ⇀ D_t ψ`, `ψ_x dz ⇀ D_x ψ`
  against continuous test functions with compact support in `Ω`. -/
  tendsto_t : ∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
    tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
    Tendsto (fun k => ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wt hT q (ψ (phi k)) z)
      atTop (𝓝 (integralSigned νt ζ))
  tendsto_x : ∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
    tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
    Tendsto (fun k => ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, ζ z * Wx hT q (ψ (phi k)) z)
      atTop (𝓝 (integralSigned νx ζ))
  /-- `D_x ψ + φ⁰_x ≥ 0` as measures. -/
  nonneg : ∀ A, MeasurableSet A →
    0 ≤ νx A + ∫ z in A ∩ (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1), partialX T (phi0 T m₀ mT) z

/-- **Corollary 3.20** (`cor:compactness`, lines 1305-1314). -/
theorem exists_compactness_limit (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) (ε : ℕ → ℝ) (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1)
    (hεlim : Tendsto ε atTop (𝓝 0)) (ψ : ℕ → W hT (ENNReal.ofReal q))
    (hψ : ∀ k, ψ k ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (hvi : ∀ k, ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) (ε k) (ψ k) (w - ψ k)) :
    Nonempty (CompactnessLimit T hT q m₀ mT ε ψ hlower.κ) := by
  have hΩ : MeasurableSet (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨C, hC⟩ := exists_uniform_estimates hH hdata hg hlower hT hq
  have hest := fun k => hC (ε k) (hε0 k) (hε1 k) (ψ k) (hψ k) (hvi k)
  have hWt : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wt hT q (ψ k) z| ≤ C :=
    fun k => (hest k).2.2.1
  have hWx : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wx hT q (ψ k) z| ≤ C :=
    fun k => (hest k).2.2.2
  have hWv : ∀ k, ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wv hT q (ψ k) z| ≤ C := fun k =>
    (RectW1p0.integral_abs_valueMap_le_mul_derivSndMap (ψ k)).trans
      (by rw [sub_zero, one_mul]; exact hWx k)
  obtain ⟨φ₀, lim, hφ₀, hlimBV, hL1₀⟩ := compact_core hT ψ hWt hWx hWv
  have hint_lim : IntegrableOn lim (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
    (compact_integrable_plane hΩ).mp hlimBV.1
  obtain ⟨ns, hns, hnsae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hL1₀ :
    TendstoInMeasure (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))
      (fun k => Wv hT q (ψ (φ₀ k))) atTop lim).exists_seq_tendsto_ae
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℕ, φ = φ₀ ∘ ns := ⟨_, rfl⟩
  have hφ : StrictMono φ := by rw [hφdef]; exact hφ₀.comp hns
  have hL1 : Tendsto (fun k => eLpNorm (Wv hT q (ψ (φ k)) - lim) 1
      (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1))) atTop (𝓝 0) := by
    rw [hφdef]; exact hL1₀.comp hns.tendsto_atTop
  have hae : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)),
      Tendsto (fun k => Wv hT q (ψ (φ k)) z) atTop (𝓝 (lim z)) := by
    rw [hφdef]; exact hnsae
  have hL1real : Tendsto (fun k => ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
      |Wv hT q (ψ (φ k)) z - lim z|) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    simp only [ENNReal.toReal_zero] at h
    refine h.congr fun k => ?_
    have hmeas : AEStronglyMeasurable (Wv hT q (ψ (φ k)) - lim)
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)) :=
      ((compact_integrableOn hT (ψ (φ k))).1.sub hint_lim).aestronglyMeasurable
    change (eLpNorm (Wv hT q (ψ (φ k)) - lim) 1 _).toReal = _
    rw [eLpNorm_one_eq_lintegral_enorm hmeas, ← integral_norm_eq_lintegral_enorm hmeas]
    simp [Real.norm_eq_abs]
  have hvarW := fun k => compact_bv hT (ψ (φ k)) (hWt (φ k)) (hWx (φ k))
  have hvar : (⨆ k, variation ((fun x : E 2 => (x 0, x 1)) ⁻¹'
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)) (fun x => Wv hT q (ψ (φ k)) (x 0, x 1))) < ⊤ :=
    lt_of_le_of_lt (iSup_le fun k => (hvarW k).2) ENNReal.ofReal_lt_top
  obtain ⟨νt, νx, hνt, hνx, -, -, hνibp⟩ := exists_rectangle_bv_derivatives (f := lim) hlimBV
  have hνibp' : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂νt.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂νt.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂νx.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂νx.toJordanDecomposition.negPart) :=
    fun ζ h1 h2 h3 => ⟨(hνibp ζ h1 h2 h3).2.2.2.2.2.2.1, (hνibp ζ h1 h2 h3).2.2.2.2.2.2.2⟩
  have hdm := fun k => compact_deriv_measures hT (ψ (φ k))
  have hweak : ∀ ζ : ℝ × ℝ → ℝ, Continuous ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1 →
      Tendsto (fun k => (∫ z, ζ z ∂(compact_mu T (Wt hT q (ψ (φ k)))).toJordanDecomposition.posPart)
        - ∫ z, ζ z ∂(compact_mu T (Wt hT q (ψ (φ k)))).toJordanDecomposition.negPart) atTop
        (𝓝 ((∫ z, ζ z ∂νt.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂νt.toJordanDecomposition.negPart)) ∧
      Tendsto (fun k => (∫ z, ζ z ∂(compact_mu T (Wx hT q (ψ (φ k)))).toJordanDecomposition.posPart)
        - ∫ z, ζ z ∂(compact_mu T (Wx hT q (ψ (φ k)))).toJordanDecomposition.negPart) atTop
        (𝓝 ((∫ z, ζ z ∂νx.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂νx.toJordanDecomposition.negPart)) := by
    intro ζ h1 h2 h3
    obtain ⟨-, -, -, -, -, -, a, b⟩ := rectangle_bv_derivatives_tendsto
      (f := fun k => Wv hT q (ψ (φ k))) (f_lim := lim)
      (μ_t := fun k => compact_mu T (Wt hT q (ψ (φ k))))
      (μ_x := fun k => compact_mu T (Wx hT q (ψ (φ k)))) (ν_t := νt) (ν_x := νx)
      (fun k => (hvarW k).1) hvar hL1
      (fun k A hA hd => ((hdm k).2.2.1 A hA hd).1)
      (fun k A hA hd => ((hdm k).2.2.1 A hA hd).2)
      (fun k ζ h1 h2 h3 => ⟨((hdm k).2.2.2 ζ h1 h2 h3).1, ((hdm k).2.2.2 ζ h1 h2 h3).2⟩)
      hνt hνx hνibp' h1 h2 h3
    exact ⟨a, b⟩
  have hgint : IntegrableOn (partialX T (phi0 T m₀ mT)) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)
      volume := by
    have hc : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
    exact ((continuousOn_partialX_phi0 hT hdata).integrableOn_compact hc).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hnonneg : ∀ k A, MeasurableSet A →
      0 ≤ compact_mu T (Wx hT q (ψ (φ k))) A +
        ∫ z in A ∩ (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1), partialX T (phi0 T m₀ mT) z := by
    intro k A hA
    rw [(hdm k).2.1 A hA]
    have h1 : IntegrableOn (Wx hT q (ψ (φ k))) (A ∩ (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)) volume :=
      (compact_integrableOn hT _).2.2.mono_set inter_subset_right
    have h2 : IntegrableOn (partialX T (phi0 T m₀ mT))
        (A ∩ (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)) volume :=
      hgint.mono_set inter_subset_right
    rw [← integral_add h1 h2]
    refine setIntegral_nonneg_of_ae_restrict ?_
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_right (hψ (φ k))
  have hnn := (rectangle_bv_deriv_x_add_density_nonneg_of_tendsto
    (f := fun k => Wv hT q (ψ (φ k))) (f_lim := lim) (g := partialX T (phi0 T m₀ mT))
    (μ_x := fun k => compact_mu T (Wx hT q (ψ (φ k)))) (ν_x := νx)
    (fun k => (hvarW k).1) hvar hL1 hgint
    (fun k A hA hd => ((hdm k).2.2.1 A hA hd).2)
    (fun k ζ h1 h2 h3 => ((hdm k).2.2.2 ζ h1 h2 h3).2) hνx
    (fun ζ h1 h2 h3 => (hνibp' ζ h1 h2 h3).2) hnonneg).1
  exact ⟨{
    phi := φ
    strictMono := hφ
    eps_pos := fun k => hε0 _
    eps_le_one := fun k => hε1 _
    eps_tendsto := hεlim.comp hφ.tendsto_atTop
    mem_admissible := fun k => hψ _
    C := C
    energy_integrable := fun k => (hest (φ k)).1
    energy_le := fun k => (hest (φ k)).2.1
    Wt_le := fun k => hWt _
    Wx_le := fun k => hWx _
    Wv_le := fun k => hWv _
    ibp_t := fun k ζ hζ => compact_ibp_t hT (ψ (φ k)) hζ
    ibp_x := fun k ζ hζ => compact_ibp_x hT (ψ (φ k)) hζ
    lim := lim
    νt := νt
    νx := νx
    memBV := hlimBV
    integrableOn_lim := hint_lim
    carried_t := hνt
    carried_x := hνx
    lim_ibp := hνibp'
    tendsto_L1 := hL1real
    tendsto_eLpNorm := hL1
    tendsto_ae := hae
    tendsto_t := fun ζ h1 h2 h3 =>
      (hweak ζ h1 h2 h3).1.congr fun k => (compact_jordan_eq hT (ψ (φ k)) h1 h2).1
    tendsto_x := fun ζ h1 h2 h3 =>
      (hweak ζ h1 h2 h3).2.congr fun k => (compact_jordan_eq hT (ψ (φ k)) h1 h2).2
    nonneg := fun A hA => (hnn A hA).2 }⟩

end Compactness

end RankingMFPChallenge.Existence
end
