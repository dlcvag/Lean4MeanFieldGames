/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVMemBV
import AnalysisBase.BoundedVariation.SignedMeasureCompactness
import AnalysisBase.BoundedVariation.CylinderCompactness
import AnalysisBase.BoundedVariation.CylinderMeasureLimit
import AnalysisBase.Lp.VectorWeakCompactness
import AnalysisBase.Lp.CoordinateWeightedPairing

/-!
# Compactness for `HasBoxBV`: the time measures

Weak-star compactness of the time measures `τₖ` of a sequence of `HasBoxBV` functions, with the
total variation bounded, on the closed cylinder `[0,T] × Icc a b`. Unlike the periodic cylinder,
the weak-star limit lives on a compact set with a lateral boundary, so the limit measure of the
sequence may *a priori* charge the lateral faces of the closed cylinder; the limit `σ̂` below is a
measure on the closed cylinder, and the next step (`BoxBVCompactness` after this file) shows from
the time identity that it does not charge `(0,T) × ∂Ω`.

* `exists_subseq_boxMeasure_limit`: a subsequence of the time measures converges, against every
  continuous function on the closed cylinder, to a signed measure on the closed cylinder.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The closed box cylinder `[0,T] × ∏ [aᵢ, bᵢ]`, a compact subset of `ℝ × ℝᴺ`. -/
def closedBoxCylinder (a b : Fin N → ℝ) (T : ℝ) : Set (ℝ × (Fin N → ℝ)) :=
  Icc 0 T ×ˢ Icc a b

theorem isCompact_closedBoxCylinder : IsCompact (closedBoxCylinder a b T) :=
  isCompact_Icc.prod isCompact_Icc

theorem boxCylinder_subset_closed : boxCylinder a b T ⊆ closedBoxCylinder a b T :=
  prod_mono Ioo_subset_Icc_self (boxOpen_subset_Icc a b)

/-- **Weak-star limits of time measures on the closed cylinder.** A sequence of finite signed
measures carried by the open cylinder with bounded total variation has a subsequence whose
integrals against every continuous function on the closed cylinder converge to the integral against
a signed measure `σ̂` carried by the closed cylinder. -/
theorem exists_subseq_boxMeasure_limit (hab : a ≤ b) (hT : 0 ≤ T)
    (τ : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))) {C : ℝ}
    (hsupp : ∀ n, (τ n).variation (boxCylinder a b T)ᶜ = 0)
    (hC : ∀ n, ((τ n).variation univ).toReal ≤ C) :
    ∃ (k : ℕ → ℕ) (σ : SignedMeasure (ℝ × (Fin N → ℝ))), StrictMono k ∧
      σ.variation (closedBoxCylinder a b T)ᶜ = 0 ∧
      ∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
        Tendsto (fun n => ∫ᵛ z, f z ∂•(τ (k n))) atTop (𝓝 (∫ᵛ z, f z ∂•σ)) := by
  classical
  set K : Set (ℝ × (Fin N → ℝ)) := closedBoxCylinder a b T with hK
  have hKc : IsCompact K := isCompact_closedBoxCylinder
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  -- clamp a point to the closed cylinder
  let c : ℝ × (Fin N → ℝ) → K := fun w =>
    ⟨(Set.projIcc 0 T hT w.1, fun i => Set.projIcc (a i) (b i) (hab i) (w.2 i)),
      ⟨(Set.projIcc 0 T hT w.1).2, ⟨fun i => (Set.projIcc (a i) (b i) (hab i) (w.2 i)).2.1,
        fun i => (Set.projIcc (a i) (b i) (hab i) (w.2 i)).2.2⟩⟩⟩
  have hc_cont : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    refine ((continuous_projIcc.comp continuous_fst).subtype_val).prodMk ?_
    exact continuous_pi fun i =>
      (continuous_projIcc.comp ((continuous_apply i).comp continuous_snd)).subtype_val
  have hc : Measurable c := hc_cont.measurable
  have hcval : ∀ w ∈ boxCylinder a b T, (c w).1 = w := by
    intro w hw
    have h1 : w.1 ∈ Icc 0 T := Ioo_subset_Icc_self hw.1
    refine Prod.ext (by simp [c, Set.projIcc_of_mem _ h1]) ?_
    funext i
    have h2 : w.2 i ∈ Icc (a i) (b i) := Ioo_subset_Icc_self ((mem_boxOpen a b).1 hw.2 i)
    simp [c, Set.projIcc_of_mem _ h2]
  have hν : ∀ n, ((τ n).map c).variation.real univ ≤ C := fun n => by
    have h1 : ((τ n).map c).variation univ ≤ (τ n).variation univ := by
      refine (Measure.le_iff'.1 (VectorMeasure.variation_map_le (μ := τ n) (φ := c)) univ).trans ?_
      rw [Measure.map_apply hc MeasurableSet.univ, preimage_univ]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (hC n)
  obtain ⟨k, σK, hk, hlim⟩ := exists_subseq_signedMeasure_weakStar (fun n => (τ n).map c) hν
  set σ : SignedMeasure (ℝ × (Fin N → ℝ)) := σK.map (Subtype.val : K → _) with hσ
  refine ⟨k, σ, hk, ?_, fun f hf => ?_⟩
  · have h1 := Measure.le_iff'.1 (VectorMeasure.variation_map_le (μ := σK)
      (φ := (Subtype.val : K → ℝ × (Fin N → ℝ)))) Kᶜ
    rw [Measure.map_apply measurable_subtype_coe hKm.compl] at h1
    have : (Subtype.val : K → ℝ × (Fin N → ℝ)) ⁻¹' Kᶜ = ∅ := by
      ext p; simp
    rw [this] at h1
    simpa using h1
  · let fK : C(K, ℝ) := ⟨fun p => f p.1, hf.comp continuous_subtype_val⟩
    have hae_open : ∀ n, ∀ᵐ w ∂(τ n).variation, w ∈ boxCylinder a b T := fun n => by
      have := measure_eq_zero_iff_ae_notMem.mp (hsupp n)
      filter_upwards [this] with w hw using not_not.mp hw
    have hi : ∀ n, ∫ᵛ p, fK p ∂•((τ n).map c) = ∫ᵛ w, f w ∂•(τ n) := fun n => by
      rw [VectorMeasure.integral_map hc fK.continuous.aestronglyMeasurable
        (integrable_of_bounded_signed _ (fK.continuous.measurable.comp hc).aestronglyMeasurable
          (M := ‖fK‖) (Eventually.of_forall fun w => fK.norm_coe_le_norm (c w)))]
      refine VectorMeasure.integral_congr_ae ?_
      filter_upwards [hae_open n] with w hw
      show f (c w).1 = f w
      rw [hcval w hw]
    have hint : ∫ᵛ w, f w ∂•σ = ∫ᵛ p, fK p ∂•σK := by
      rw [hσ, (MeasurableEmbedding.subtype_coe hKm).integral_map_vectorMeasure]
      rfl
    rw [hint]
    have := hlim fK
    simpa only [hi] using this

section Identification

variable {u : ℕ → ℝ × (Fin N → ℝ) → ℝ} {g : ℕ → ℝ × (Fin N → ℝ) → Fin N → ℝ}
  {τ : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))} {u0 uEnd : ℕ → (Fin N → ℝ) → ℝ}
  {uLat : ℕ → ℝ × (Fin N → ℝ) → ℝ} {v : ℝ × (Fin N → ℝ) → ℝ}

/-- A continuous function is bounded almost everywhere on the open cylinder. -/
theorem boxCylinder_ae_bound {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, ∀ᵐ z ∂boxCylinderMeasure a b T, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBoxCylinder (a := a) (b := b)
    (T := T)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_boxCylinder a b T)] with z hz
  exact hM z (boxCylinder_subset_closed hz)

/-- **The time derivative of an `L¹` limit.** If `uₖ` are `HasBoxBV` with total variation of the
time measures bounded by `C` and `uₖ → v` in `L¹(Q_T)`, a subsequence of the time measures
converges weakly-star on the closed cylinder to a signed measure `σ` with
`∫ φ dσ = -∫∫ v ∂ₜφ` for every `C¹` test `φ` vanishing at both time faces. The limit `σ` lives on
the closed cylinder: the theorem does not say that it does not charge the lateral boundary, and
nothing is claimed at the time faces (the tests vanish there). -/
theorem boxBV_time_limit (hab : a ≤ b) (hT : 0 ≤ T)
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {C : ℝ}
    (hC : ∀ k, ((τ k).variation univ).toReal ≤ C)
    (hv : Integrable v (boxCylinderMeasure a b T))
    (hL1 : Tendsto (fun k => ∫ z, |u k z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (σ : SignedMeasure (ℝ × (Fin N → ℝ))), StrictMono k ∧
      σ.variation (closedBoxCylinder a b T)ᶜ = 0 ∧
      ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) → (∀ x, φ (T, x) = 0) →
        σ.Integrable φ ∧
          ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T := by
  obtain ⟨k, σ, hk, hσ, hlim⟩ := exists_subseq_boxMeasure_limit hab hT τ
    (fun n => (h n).variation_compl_eq_zero) hC
  refine ⟨k, σ, hk, hσ, fun φ hφ h0 hT' => ⟨?_, ?_⟩⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBoxCylinder (a := a) (b := b)
      (T := T)).exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine integrable_of_bounded_signed σ hφ.continuous.aestronglyMeasurable (M := M) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσ] with z hz using hM z (not_not.mp hz)
  · have h1 := hlim φ hφ.continuous
    have hd : Continuous fun z => fderiv ℝ φ z (1, 0) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨M, hM⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) hd
    have h2 := tendsto_integral_mul_of_L1 (fun n => (h (k n)).integrable_u) hv
      hd.aestronglyMeasurable hM (hL1.comp hk.tendsto_atTop)
    have h3 : ∀ n, ∫ᵛ z, φ z ∂•(τ (k n)) =
        -∫ z, u (k n) z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T := fun n => by
      have := (h (k n)).time_weak hφ h0 hT'
      linarith
    simp only [h3] at h1
    exact tendsto_nhds_unique h1 h2.neg

/-- **The spatial gradient of an `L¹` limit.** If `uₖ` are `HasBoxBV`, `uₖ → v` in `L¹(Q_T)` and
the `i`-th gradients converge weakly against continuous weights to `hᵢ`, then `hᵢ` is the weak
`xᵢ`-derivative of `v`, against every `C¹` test vanishing on the lateral boundary. -/
theorem boxBV_space_limit
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k))
    (hv : Integrable v (boxCylinderMeasure a b T))
    (hL1 : Tendsto (fun k => ∫ z, |u k z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0))
    (hfun : ℝ × (Fin N → ℝ) → Fin N → ℝ) (i : Fin N)
    (hweak : ∀ w : ℝ × (Fin N → ℝ) → ℝ, Continuous w →
      Tendsto (fun k => ∫ z, g k z i * w z ∂boxCylinderMeasure a b T) atTop
        (𝓝 (∫ z, hfun z i * w z ∂boxCylinderMeasure a b T)))
    {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hl : ∀ z : ℝ × (Fin N → ℝ), (z.2 i = a i ∨ z.2 i = b i) → ψ z = 0) :
    ∫ z, v z * fderiv ℝ ψ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T =
      -∫ z, hfun z i * ψ z ∂boxCylinderMeasure a b T := by
  have hd : Continuous fun z => fderiv ℝ ψ z (0, Pi.single i 1) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) hd
  have h2 := tendsto_integral_mul_of_L1 (fun n => (h n).integrable_u) hv
    hd.aestronglyMeasurable hM hL1
  have h3 : ∀ n, ∫ z, u n z * fderiv ℝ ψ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T =
      -∫ z, g n z i * ψ z ∂boxCylinderMeasure a b T := fun n => (h n).space_weak hψ i hl
  simp only [h3] at h2
  exact tendsto_nhds_unique h2 (hweak ψ hψ.continuous).neg

end Identification

section Coordinates

/-- **From the cell to the cylinder.** `L¹` convergence on the cell of `E (N + 1)` is `L¹`
convergence on the cylinder of the function `v ∘ boxBVJoin`. -/
theorem l1_limit_box {u : ℕ → ℝ × (Fin N → ℝ) → ℝ} (hu : ∀ k, Integrable (u k)
      (boxCylinderMeasure a b T)) {v : E (N + 1) → ℝ}
    (hv : Integrable v (volume.restrict (boxBVCell a b T))) {φ : ℕ → ℕ}
    (hlim : Tendsto (fun k => eLpNorm (fun x => u (φ k) (boxBVSplit x) - v x) 1
      (volume.restrict (boxBVCell a b T))) atTop (𝓝 0)) :
    Integrable (fun w => v (boxBVJoin N w)) (boxCylinderMeasure a b T) ∧
      Tendsto (fun k => ∫ z, |u (φ k) z - v (boxBVJoin N z)| ∂boxCylinderMeasure a b T)
        atTop (𝓝 0) := by
  set μc : Measure (E (N + 1)) := volume.restrict (boxBVCell a b T) with hμc
  have hm := boxBVCellMeasure_measurePreserving a b T
  have hmap : μc.map boxBVSplit = boxCylinderMeasure a b T := hm.map_eq
  have hjs : (boxBVJoin N) ∘ boxBVSplit = (id : E (N + 1) → E (N + 1)) :=
    funext boxBVJoin_split
  have hmj : (boxCylinderMeasure a b T).map (boxBVJoin N) = μc := by
    rw [← hmap, Measure.map_map (boxBVJoin N).continuous.measurable hm.measurable, hjs,
      Measure.map_id]
  have hv' : AEStronglyMeasurable (fun w => v (boxBVJoin N w)) (boxCylinderMeasure a b T) :=
    AEStronglyMeasurable.comp_aemeasurable (by rw [hmj]; exact hv.aestronglyMeasurable)
      (boxBVJoin N).continuous.measurable.aemeasurable
  have hsv : ∀ x, v (boxBVJoin N (boxBVSplit x)) = v x := fun x => by rw [boxBVJoin_split]
  have hint' : Integrable (fun w => v (boxBVJoin N w)) (boxCylinderMeasure a b T) := by
    have hv'' := hv'
    rw [← hmap] at hv'' ⊢
    exact (integrable_map_measure hv'' hm.measurable.aemeasurable).2
      (by simpa [Function.comp_def, hsv] using hv)
  refine ⟨hint', ?_⟩
  have hu' : ∀ k, Integrable (fun x => u (φ k) (boxBVSplit x)) μc := fun k => by
    have := hu (φ k)
    rw [← hmap] at this
    exact (integrable_map_measure this.aestronglyMeasurable hm.measurable.aemeasurable).1 this
  have heq : ∀ k, ∫ z, ‖u (φ k) z - v (boxBVJoin N z)‖ ∂boxCylinderMeasure a b T =
      ∫ x, ‖u (φ k) (boxBVSplit x) - v x‖ ∂μc := fun k => by
    have hs : AEStronglyMeasurable (fun z => ‖u (φ k) z - v (boxBVJoin N z)‖)
        (μc.map boxBVSplit) := by
      rw [hmap]; exact ((hu (φ k)).aestronglyMeasurable.sub hv').norm
    rw [← hmap, integral_map hm.measurable.aemeasurable hs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hsv]
  have hE : ∀ k, ∫ x, ‖u (φ k) (boxBVSplit x) - v x‖ ∂μc =
      (eLpNorm (fun x => u (φ k) (boxBVSplit x) - v x) 1 μc).toReal := fun k => by
    have hF : Integrable (fun x => u (φ k) (boxBVSplit x) - v x) μc := (hu' k).sub hv
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hF,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    exact hF.aestronglyMeasurable
  have h3 : Tendsto (fun k => (eLpNorm (fun x => u (φ k) (boxBVSplit x) - v x) 1 μc).toReal)
      atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simpa only [Function.comp_def, ENNReal.toReal_zero] using this
  refine h3.congr fun k => ?_
  rw [← hE k, ← heq k]
  simp only [Real.norm_eq_abs]

end Coordinates

section Assembly

open AnalysisBase.Lp

/-- **Compactness for `HasBoxBV`, with identification of the limits** (the paper's lines 1935-1942,
the case of the existence proof). A sequence of `HasBoxBV` functions with bounded `L¹` norm, bounded
total variation of the time measures, bounded `L¹` norm of the gradients and bounded `L^p` norm of
the gradients, `1 < p < ∞`, has a subsequence such that

* `uₖ → v` in `L¹(Q_T)`;
* `∂ᵢuₖ ⇀ hᵢ` weakly in `L^p`, tested against every continuous weight;
* `hᵢ` is the weak `xᵢ`-derivative of `v` against every `C¹` test vanishing on the lateral
  boundary (so `v` has the spatial structure of the class, with gradient `h ∈ L¹`);
* the time measures converge weakly-star on the closed cylinder to a finite signed measure `σ`
  with `∫ φ dσ = -∫∫ v ∂ₜφ` for every `C¹` test vanishing at both time faces.

**What it does not say.** It does not say that `v` is `HasBoxBV`: no traces `u0`, `uEnd`, `uLat`
are produced for the limit. It does not say that `σ` is carried by the open cylinder: the
measure `σ` lives on the closed cylinder and may charge the time faces (this is the endpoint defect
of the paper's `gap:terminal-trace`) and, a priori, the lateral boundary. It does not relate `σ` to
limits of the initial and terminal traces `u0ₖ`, `uEndₖ`. -/
theorem hasBoxBV_compactness_full {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hab : a ≤ b) (hT : 0 ≤ T)
    {u : ℕ → ℝ × (Fin N → ℝ) → ℝ} {g : ℕ → ℝ × (Fin N → ℝ) → Fin N → ℝ}
    {τ : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))} {u0 uEnd : ℕ → (Fin N → ℝ) → ℝ}
    {uLat : ℕ → ℝ × (Fin N → ℝ) → ℝ}
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {M : ℝ}
    (hM : ∀ k, (∫ z, |u k z| ∂boxCylinderMeasure a b T) + ((τ k).variation univ).toReal +
      ∑ i, ∫ z, |g k z i| ∂boxCylinderMeasure a b T ≤ M)
    (hgp : ∀ k, MemLp (fun z => (WithLp.toLp 2 (g k z) : EuclideanSpace ℝ (Fin N))) p
      (boxCylinderMeasure a b T)) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hMg : ∀ k, eLpNorm (fun z => (WithLp.toLp 2 (g k z) : EuclideanSpace ℝ (Fin N))) p
      (boxCylinderMeasure a b T) ≤ ENNReal.ofReal Mg) :
    ∃ (k : ℕ → ℕ) (v : ℝ × (Fin N → ℝ) → ℝ) (hg : ℝ × (Fin N → ℝ) → Fin N → ℝ)
      (σ : SignedMeasure (ℝ × (Fin N → ℝ))), StrictMono k ∧
      Integrable v (boxCylinderMeasure a b T) ∧
      (∀ i, Integrable (fun z => hg z i) (boxCylinderMeasure a b T)) ∧
      Tendsto (fun n => ∫ z, |u (k n) z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0) ∧
      (∀ i (w : ℝ × (Fin N → ℝ) → ℝ), Continuous w →
        Tendsto (fun n => ∫ z, g (k n) z i * w z ∂boxCylinderMeasure a b T) atTop
          (𝓝 (∫ z, hg z i * w z ∂boxCylinderMeasure a b T))) ∧
      (∀ i (ψ : ℝ × (Fin N → ℝ) → ℝ), ContDiff ℝ 1 ψ →
        (∀ z : ℝ × (Fin N → ℝ), (z.2 i = a i ∨ z.2 i = b i) → ψ z = 0) →
        ∫ z, v z * fderiv ℝ ψ z (0, Pi.single i 1) ∂boxCylinderMeasure a b T =
          -∫ z, hg z i * ψ z ∂boxCylinderMeasure a b T) ∧
      σ.variation (closedBoxCylinder a b T)ᶜ = 0 ∧
      ∀ φ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 φ → (∀ x, φ (0, x) = 0) → (∀ x, φ (T, x) = 0) →
        σ.Integrable φ ∧
          ∫ᵛ z, φ z ∂•σ = -∫ z, v z * fderiv ℝ φ z (1, 0) ∂boxCylinderMeasure a b T := by
  -- the L¹ limit
  obtain ⟨v0, φ0, hφ0, hmem, hlim0⟩ := hasBoxBV_compactness h hM
  obtain ⟨hvint, hL1⟩ := l1_limit_box (fun k => (h k).integrable_u) hmem.1 hlim0
  set v : ℝ × (Fin N → ℝ) → ℝ := fun w => v0 (boxBVJoin N w) with hv
  -- the weak limit of the gradients
  have hex : ∃ G : ℕ → Lp (EuclideanSpace ℝ (Fin N)) p (boxCylinderMeasure a b T), ∀ k,
      ⇑(G k) =ᵐ[boxCylinderMeasure a b T]
        (fun z => (WithLp.toLp 2 (g (φ0 k) z) : EuclideanSpace ℝ (Fin N))) ∧ ‖G k‖ ≤ Mg :=
    ⟨fun k => (hgp (φ0 k)).toLp _, fun k => ⟨MemLp.coeFn_toLp _, by
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hgp (φ0 k)))]
      exact ENNReal.toReal_le_of_le_ofReal hMg0 (hMg _)⟩⟩
  obtain ⟨G, hG⟩ := hex
  have hbdd : Bornology.IsBounded (Set.range G) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨Mg, by rintro _ ⟨k, rfl⟩; exact (hG k).2⟩
  obtain ⟨H, k1, hk1, hweak⟩ := exists_subseq_weakly_tendsto_lp_vector hp hp_top hbdd
  have hHint : Integrable (fun z => H z) (boxCylinderMeasure a b T) :=
    (Lp.memLp H).integrable Fact.out
  set hg : ℝ × (Fin N → ℝ) → Fin N → ℝ := fun z i => H z i with hhg
  have hweak' : ∀ i (w : ℝ × (Fin N → ℝ) → ℝ), Continuous w →
      Tendsto (fun n => ∫ z, g (φ0 (k1 n)) z i * w z ∂boxCylinderMeasure a b T) atTop
        (𝓝 (∫ z, hg z i * w z ∂boxCylinderMeasure a b T)) := by
    intro i w hw
    obtain ⟨Mw, hMw⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) hw
    have := hweak (coordWeightCLM (p := p) w hw.aestronglyMeasurable Mw hMw i)
    simp only [coordWeightCLM_apply] at this
    refine this.congr (fun n => ?_)
    refine integral_congr_ae ?_
    filter_upwards [(hG (k1 n)).1] with z hz
    rw [hz]
  have hL1' : Tendsto (fun n => ∫ z, |u (φ0 (k1 n)) z - v z| ∂boxCylinderMeasure a b T)
      atTop (𝓝 0) := hL1.comp hk1.tendsto_atTop
  have hτ : ∀ n, ((τ (φ0 (k1 n))).variation univ).toReal ≤ M := fun n => by
    have := hM (φ0 (k1 n))
    have h1 : 0 ≤ ∫ z, |u (φ0 (k1 n)) z| ∂boxCylinderMeasure a b T :=
      integral_nonneg fun _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i, ∫ z, |g (φ0 (k1 n)) z i| ∂boxCylinderMeasure a b T :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _
    linarith
  obtain ⟨k2, σ, hk2, hσ, hσid⟩ := boxBV_time_limit hab hT
    (fun n => h (φ0 (k1 n))) hτ hvint hL1'
  refine ⟨fun n => φ0 (k1 (k2 n)), v, hg, σ, hφ0.comp (hk1.comp hk2), hvint,
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hHint,
    hL1'.comp hk2.tendsto_atTop,
    fun i w hw => (hweak' i w hw).comp hk2.tendsto_atTop, ?_, hσ, hσid⟩
  intro i ψ hψ hl
  exact boxBV_space_limit (fun n => h (φ0 (k1 (k2 n)))) hvint (hL1'.comp hk2.tendsto_atTop) hg i
    (fun w hw => (hweak' i w hw).comp hk2.tendsto_atTop) hψ hl

end Assembly

end

end AnalysisBase.BoundedVariation
