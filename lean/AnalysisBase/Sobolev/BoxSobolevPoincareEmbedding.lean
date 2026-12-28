/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.SimonCompactnessBox
import AnalysisBase.Sobolev.BoxPoincare

/-!
# The Sobolev inequality with the `L¹` norm of the function, for `C¹` functions on a box

For a `C¹` function `φ` on `ℝ^{n+1}` and the box `Ω = ∏ (aᵢ, bᵢ)`,
`‖φ‖_{L^{q₂}(Ω)} ≤ C (‖φ‖_{L¹(Ω)} + ∑ᵢ ‖∂ᵢ φ‖_{L^r(Ω)})`
for an exponent `q₂` above any `p` below the critical exponent (`eLpNorm_le_of_contDiff_L1`). It is
the Sobolev inequality `eLpNorm_le_of_contDiff` (which has `‖φ‖_{L^r}` on the right) combined with
the Poincaré–Wirtinger inequality (`box_c1_poincare_wirtinger`) and the bound of the mean by the
`L¹` norm (`enorm_average_le`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.BoxSobolev
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev

noncomputable section

section L1Form

variable {n : ℕ}

/-- The mean of an integrable function is bounded by its `L¹` norm divided by the volume. -/
theorem enorm_average_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → ℝ}
    (hint : Integrable φ μ) :
    ‖⨍ y, φ y ∂μ‖ₑ ≤ ENNReal.ofReal (μ.real univ)⁻¹ * eLpNorm φ 1 μ := by
  rw [average_eq, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hint,
    ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
  · exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.2 measureReal_nonneg)
  · exact hint.aestronglyMeasurable

/-- **The Sobolev inequality for `C¹` functions with the `L¹` norm of the function.** -/
theorem eLpNorm_le_of_contDiff_L1 {a b : Fin (n + 1) → ℝ} (hlt : ∀ i, a i < b i)
    {r p : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      p < ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r)) :
    ∃ q₂ : ℝ≥0∞, p < q₂ ∧ q₂ ≠ ⊤ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ φ : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ 1 φ →
        eLpNorm φ q₂ (volume.restrict (Icc a b)) ≤ C *
          (eLpNorm φ 1 (volume.restrict (Icc a b)) +
            ∑ i, eLpNorm (fun x => fderiv ℝ φ x (Pi.single i 1)) r
              (volume.restrict (Icc a b))) := by
  obtain ⟨q₂, hq₂, hq₂top, CE, hCE, hE⟩ := AnalysisBase.Sobolev.BoxSobolev.exists_embedding_above
    (a := a) (b := b) hlt hp1 hp_top hcrit
  refine ⟨q₂, hq₂, hq₂top, ?_⟩
  set μ : Measure (Fin (n + 1) → ℝ) := volume.restrict (Icc a b) with hμ
  haveI : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hμ0 : μ ≠ 0 := by
    intro h
    have h2 : μ univ = 0 := by rw [h]; rfl
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Icc_pi] at h2
    exact (Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.ofReal_pos.2
      (sub_pos.2 (hlt i))).ne') h2
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  set CP : ℝ≥0∞ := (2 ^ (n + 1) : ℝ≥0∞) * (∑ j : Fin (n + 1), ENNReal.ofReal (b j - a j)) with hCP
  set K1 : ℝ≥0∞ := ENNReal.ofReal (μ.real univ)⁻¹ * μ univ ^ (1 / r.toReal) with hK1
  have hK1t : K1 ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg ?_
      (measure_ne_top _ _))
    exact div_nonneg zero_le_one ENNReal.toReal_nonneg
  have hCPt : CP ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) ?_
    exact (ENNReal.sum_lt_top.2 fun j _ => ENNReal.ofReal_lt_top).ne
  refine ⟨ENNReal.ofReal CE * (CP + K1 + 1), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hCPt, hK1t⟩, ENNReal.one_ne_top⟩), ?_⟩
  intro φ hφ
  set E1 := eLpNorm φ 1 μ with hE1
  set S := ∑ i, eLpNorm (fun x => fderiv ℝ φ x (Pi.single i 1)) r μ with hS
  have h1 := AnalysisBase.TimeSpaces.eLpNorm_le_of_contDiff hlt (fun u => hE u) hφ
  set c : ℝ := ⨍ y, φ y ∂μ with hc
  have hint : Integrable φ μ := hφ.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hP := box_c1_poincare_wirtinger (fun i => (hlt i).le) (p := r) Fact.out hr_top
    (fun x _ => hφ.contDiffAt)
  have hsplit : eLpNorm φ r μ ≤ eLpNorm (fun x => φ x - c) r μ + eLpNorm (fun _ => c) r μ := by
    have hsub : (fun x => φ x - c) + (fun _ => c) = φ := by funext x; simp
    calc eLpNorm φ r μ = eLpNorm ((fun x => φ x - c) + (fun _ => c)) r μ := by rw [hsub]
      _ ≤ _ := eLpNorm_add_le (Fact.out : 1 ≤ r)
  have hconst : eLpNorm (fun _ => c) r μ ≤ K1 * E1 := by
    rw [eLpNorm_const c hr0 hμ0]
    have := enorm_average_le hint
    calc ‖c‖ₑ * μ univ ^ (1 / r.toReal)
        ≤ (ENNReal.ofReal (μ.real univ)⁻¹ * E1) * μ univ ^ (1 / r.toReal) :=
          mul_le_mul_of_nonneg_right this zero_le'
      _ = K1 * E1 := by rw [hK1]; ring
  have hP' : eLpNorm (fun x => φ x - c) r μ ≤ CP * S := hP
  calc eLpNorm φ q₂ μ ≤ ENNReal.ofReal CE * (eLpNorm φ r μ + S) := h1
    _ ≤ ENNReal.ofReal CE * ((CP * S + K1 * E1) + S) := by
        gcongr
        exact hsplit.trans (add_le_add hP' hconst)
    _ ≤ ENNReal.ofReal CE * ((CP + K1 + 1) * (E1 + S)) := by
        gcongr
        calc CP * S + K1 * E1 + S ≤ CP * (E1 + S) + K1 * (E1 + S) + 1 * (E1 + S) := by
              gcongr <;> simp
          _ = (CP + K1 + 1) * (E1 + S) := by ring
    _ = ENNReal.ofReal CE * (CP + K1 + 1) * (E1 + S) := by ring

/-- **Strong convergence of `C¹` functions in `L^{q₂}(Ω)`** from `L¹` convergence of the functions
and `L^r` convergence of the spatial gradients, to a function `U` (not nec. differentiable) and a
vector field `G`: `‖ζ_k - U‖_{L^{q₂}} ≤ C (‖ζ_k - U‖_{L¹} + ∑ᵢ ‖∂ᵢ ζ_k - Gᵢ‖_{L^r})` (Fatou along an
almost everywhere convergent subsequence). -/
theorem tendsto_eLpNorm_of_c1_seq {a b : Fin (n + 1) → ℝ} (hlt : ∀ i, a i < b i)
    {r p : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      p < ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r))
    {ζ : ℕ → (Fin (n + 1) → ℝ) → ℝ} (hζ : ∀ k, ContDiff ℝ 1 (ζ k))
    {U : (Fin (n + 1) → ℝ) → ℝ} (hU : AEStronglyMeasurable U (volume.restrict (Icc a b)))
    {G : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (h1 : Tendsto (fun k => eLpNorm (fun x => ζ k x - U x) 1 (volume.restrict (Icc a b)))
      atTop (𝓝 0))
    (hr : ∀ i, Tendsto (fun k => eLpNorm (fun x => fderiv ℝ (ζ k) x (Pi.single i 1) - G i x) r
      (volume.restrict (Icc a b))) atTop (𝓝 0)) :
    ∃ q₂ : ℝ≥0∞, p < q₂ ∧ q₂ ≠ ⊤ ∧
      Tendsto (fun k => eLpNorm (fun x => ζ k x - U x) q₂ (volume.restrict (Icc a b)))
        atTop (𝓝 0) := by
  obtain ⟨q₂, hq₂, hq₂t, C, hCt, hC⟩ := eLpNorm_le_of_contDiff_L1 hlt hr_top hp1 hp_top hcrit
  refine ⟨q₂, hq₂, hq₂t, ?_⟩
  set μ : Measure (Fin (n + 1) → ℝ) := volume.restrict (Icc a b) with hμ
  set A : ℕ → ℝ≥0∞ := fun k => eLpNorm (fun x => ζ k x - U x) 1 μ with hA
  set B : ℕ → Fin (n + 1) → ℝ≥0∞ := fun k i =>
    eLpNorm (fun x => fderiv ℝ (ζ k) x (Pi.single i 1) - G i x) r μ with hB
  have hm : TendstoInMeasure μ (fun k x => ζ k x) atTop U :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hbound : ∀ k, eLpNorm (fun x => ζ k x - U x) q₂ μ ≤ C * (A k + ∑ i, B k i) := by
    intro k
    have hf : ∀ j, AEStronglyMeasurable (fun x => ζ k x - ζ (ns j) x) μ := fun j =>
      ((hζ k).continuous.sub (hζ (ns j)).continuous).aestronglyMeasurable
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => ζ k x - ζ (ns j) x) atTop (𝓝 (ζ k x - U x)) :=
      hae.mono fun x hx => tendsto_const_nhds.sub hx
    have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q₂) hf (fun x => ζ k x - U x)
      ((hζ k).continuous.aestronglyMeasurable.sub hU) hlim
    set W : ℕ → ℝ≥0∞ := fun j => C * ((A k + A (ns j)) + ∑ i, (B k i + B (ns j) i)) with hW
    have hY : ∀ j, eLpNorm (fun x => ζ k x - ζ (ns j) x) q₂ μ ≤ W j := by
      intro j
      have hφ : ContDiff ℝ 1 (fun x => ζ k x - ζ (ns j) x) := (hζ k).sub (hζ (ns j))
      refine (hC _ hφ).trans ?_
      refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
      · have e : (fun x => ζ k x - ζ (ns j) x) =
            (fun x => ζ k x - U x) - (fun x => ζ (ns j) x - U x) := by funext x; simp
        rw [e]
        exact eLpNorm_sub_le le_rfl
      · refine Finset.sum_le_sum fun i _ => ?_
        have e : (fun x => fderiv ℝ (fun y => ζ k y - ζ (ns j) y) x (Pi.single i 1)) =
            (fun x => fderiv ℝ (ζ k) x (Pi.single i 1) - G i x) -
              (fun x => fderiv ℝ (ζ (ns j)) x (Pi.single i 1) - G i x) := by
          funext x
          rw [show (fun y => ζ k y - ζ (ns j) y) = ζ k - ζ (ns j) from rfl,
            fderiv_sub ((hζ k).differentiable one_ne_zero x)
              ((hζ (ns j)).differentiable one_ne_zero x)]
          simp
        rw [e]
        exact eLpNorm_sub_le hr1
    have hWt : Tendsto W atTop (𝓝 (C * ((A k + 0) + ∑ i, (B k i + 0)))) := by
      have ha : Tendsto (fun j => A (ns j)) atTop (𝓝 0) := h1.comp hns.tendsto_atTop
      have hb : ∀ i, Tendsto (fun j => B (ns j) i) atTop (𝓝 0) := fun i =>
        (hr i).comp hns.tendsto_atTop
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr hCt)
      exact (tendsto_const_nhds.add ha).add (tendsto_finsetSum _ fun i _ =>
        tendsto_const_nhds.add (hb i))
    calc eLpNorm (fun x => ζ k x - U x) q₂ μ
        ≤ atTop.liminf fun j => eLpNorm (fun x => ζ k x - ζ (ns j) x) q₂ μ := hfat
      _ ≤ atTop.liminf W := Filter.liminf_le_liminf (Eventually.of_forall hY)
      _ = C * ((A k + 0) + ∑ i, (B k i + 0)) := hWt.liminf_eq
      _ = C * (A k + ∑ i, B k i) := by simp
  have hlim : Tendsto (fun k => C * (A k + ∑ i, B k i)) atTop
      (𝓝 (C * (0 + ∑ _i : Fin (n + 1), 0))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hCt)
    exact h1.add (tendsto_finsetSum _ fun i _ => hr i)
  simp only [Finset.sum_const_zero, add_zero, mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => bot_le) hbound

end L1Form

end

end AnalysisBase.Sobolev
