/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVCompactnessLimitBounds

/-!
# Compactness for `HasBoxBV`: the limit is `HasBoxBV`

A sequence of `HasBoxBV` functions on the box cylinder with bounded `L¹` norms, bounded total
variation of the time measures and gradients bounded in `L^p`, `1 < p < ∞`, has a subsequence
which converges in `L¹` to a function that is itself `HasBoxBV`, with the weak limit of the
gradients as gradient.

The proof is by the even periodic extension:

1. the extensions `boxExt a b (uₖ)`, `boxExtGrad a b (gₖ)`, `boxExtSigned a b (τₖ)` are anisotropic
   BV on the torus cylinder (`hasAnisotropicBV_ext`) and are bounded in the sense of
   `anisotropic_compactness` (`BoxBVCompactnessLimitBounds`);
2. the periodic compactness theorem gives an anisotropic BV limit `V`, with gradient `H`
   and measure `σ`; `bv_time_trace_green` gives time traces;
3. `hasBoxBV_pullBack` gives `HasBoxBV` for the restriction of `V` to the central cell;
4. the `L¹` convergence and the weak convergence of the gradients on the central cell follow from
   those on the torus (`integral_abs_sub_boxPull_le`, `integral_boxPullGrad_weight`).

Nothing is assumed about the limit.

* `hasBoxBV_compactness_limit`: the theorem.
* `boxPullWeight`: the weight on the torus cylinder that carries a weight of the box cylinder;
  `coordWeightLpCLM`: the functional `g ↦ ∫ gᵢ ψ` on `L^p(μ; ℝᵈ)` for a weight `ψ ∈ L^{p'}`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Transfer

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- A weight of the box cylinder, carried to the torus cylinder: it is `w ∘ boxPullMap` on the
central strip and `0` elsewhere. -/
def boxPullWeight (a b : Fin N → ℝ) (w : ℝ × (Fin N → ℝ) → ℝ) : ℝ × UnitAddTorus (Fin N) → ℝ :=
  (centralStrip a b).indicator fun z => w (boxPullMap a b z)

/-- **The weight identity for a gradient.** For `G` integrable on the torus cylinder and `w`
strongly measurable on the box cylinder,
`∫ Gᵢ (boxPullWeight w) = 2 (bᵢ - aᵢ) periodVol⁻¹ ∫ (boxPullGrad G)ᵢ w`. -/
theorem integral_boxPullGrad_weight (hlt : ∀ i, a i < b i)
    {G : ℝ × UnitAddTorus (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG : Integrable G (cylinderMeasure N T)) {w : ℝ × (Fin N → ℝ) → ℝ}
    (hw : AEStronglyMeasurable w (boxCylinderMeasure a b T)) (i : Fin N) :
    ∫ z, G z i * boxPullWeight a b w z ∂cylinderMeasure N T =
      2 * (b i - a i) * ((periodVol a b)⁻¹ *
        ∫ z, boxPullGrad a b G z i * w z ∂boxCylinderMeasure a b T) := by
  have hg0 : Integrable (fun z => boxPullGrad a b G z i) (boxCylinderMeasure a b T) :=
    (integrable_cell_of_integrable hlt (integrable_apply_euclid hG i)
      zero_mem_rightSigns).const_mul _
  have hba : b i - a i ≠ 0 := (sub_pos.2 (hlt i)).ne'
  have : (fun z => G z i * boxPullWeight a b w z) = (centralStrip a b).indicator
      (fun z => G z i * w (boxPullMap a b z)) := by
    funext z
    by_cases hz : z ∈ centralStrip a b
    · rw [boxPullWeight, indicator_of_mem hz, indicator_of_mem hz]
    · rw [boxPullWeight, indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  rw [this, integral_indicator measurableSet_centralStrip,
    setIntegral_congr_fun measurableSet_centralStrip (fun z hz => by
      show G z i * w (boxPullMap a b z) = (fun w' => (2 * (b i - a i)) *
        (boxPullGrad a b G w' i * w w')) (boxPullMap a b z)
      simp only [boxPullGrad, boxCylCellQuot_zero_boxPullMap hlt]
      field_simp), integral_const_mul]
  congr 1
  exact integral_strip_boxPullMap hlt (hg0.aestronglyMeasurable.mul hw)

/-- On the cylinder the restriction of the extended gradient is the gradient. -/
theorem boxPullGrad_boxExtGrad (hlt : ∀ i, a i < b i) (g : ℝ × (Fin N → ℝ) → Fin N → ℝ)
    {z : ℝ × (Fin N → ℝ)} (hz : z ∈ boxCylinder a b T) (i : Fin N) :
    boxPullGrad a b (boxExtGrad a b g) z i = g z i := by
  have hba : b i - a i ≠ 0 := (sub_pos.2 (hlt i)).ne'
  have h1 : boxCellSign (0 : Fin N → SignType) i = 1 := rfl
  simp only [boxPullGrad]
  rw [boxExtGrad_cell hlt g zero_mem_rightSigns hz.2, h1]
  field_simp

/-- **The weight identity for the extension of a gradient.** -/
theorem integral_boxExtGrad_weight (hlt : ∀ i, a i < b i) {g : ℝ × (Fin N → ℝ) → Fin N → ℝ}
    (hg : ∀ i, Integrable (fun z => g z i) (boxCylinderMeasure a b T))
    {w : ℝ × (Fin N → ℝ) → ℝ} (hw : AEStronglyMeasurable w (boxCylinderMeasure a b T))
    (i : Fin N) :
    ∫ z, boxExtGrad a b g z i * boxPullWeight a b w z ∂cylinderMeasure N T =
      2 * (b i - a i) * ((periodVol a b)⁻¹ * ∫ z, g z i * w z ∂boxCylinderMeasure a b T) := by
  rw [integral_boxPullGrad_weight hlt (integrable_boxExtGrad hlt hg) hw i]
  have : ∫ z, boxPullGrad a b (boxExtGrad a b g) z i * w z ∂boxCylinderMeasure a b T =
      ∫ z, g z i * w z ∂boxCylinderMeasure a b T :=
    integral_congr_ae (ae_mem_cell _ fun z hz => by
      beta_reduce
      rw [boxPullGrad_boxExtGrad hlt g hz])
  rw [this]

/-- **`L¹` convergence on the torus cylinder gives `L¹` convergence on the central cell.** -/
theorem integral_abs_sub_boxPull_le (hlt : ∀ i, a i < b i) {u : ℝ × (Fin N → ℝ) → ℝ}
    {V : ℝ × UnitAddTorus (Fin N) → ℝ} (hu : Integrable u (boxCylinderMeasure a b T))
    (hV : Integrable V (cylinderMeasure N T)) :
    ∫ z, |u z - boxPullFun a b V z| ∂boxCylinderMeasure a b T ≤
      periodVol a b * ∫ z, |boxExt a b u z - V z| ∂cylinderMeasure N T := by
  have hF : Integrable (fun z => |boxExt a b u z - V z|) (cylinderMeasure N T) :=
    ((integrable_boxExt hlt hu).sub hV).abs
  rw [integral_cylinder_eq_sum hlt hF]
  have hpv := periodVol_pos (a := a) (b := b) hlt
  have hnn : ∀ s ∈ rightSigns N, 0 ≤ ∫ z, |boxExt a b u (boxCylCellQuot a b s z) -
      V (boxCylCellQuot a b s z)| ∂boxCylinderMeasure a b T :=
    fun s _ => integral_nonneg fun z => abs_nonneg _
  have h0 := Finset.single_le_sum hnn (zero_mem_rightSigns (N := N))
  have e0 : ∫ z, |boxExt a b u (boxCylCellQuot a b 0 z) - V (boxCylCellQuot a b 0 z)|
      ∂boxCylinderMeasure a b T = ∫ z, |u z - boxPullFun a b V z| ∂boxCylinderMeasure a b T := by
    refine integral_congr_ae (ae_mem_cell _ fun z hz => ?_)
    beta_reduce
    rw [boxExt_cell hlt u zero_mem_rightSigns hz.2]
    rfl
  rw [e0] at h0
  have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hpv.le)
  calc ∫ z, |u z - boxPullFun a b V z| ∂boxCylinderMeasure a b T
      = periodVol a b * ((periodVol a b)⁻¹ *
        ∫ z, |u z - boxPullFun a b V z| ∂boxCylinderMeasure a b T) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpv.le

end Transfer

section LpWeights

open AnalysisBase.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {d : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A weight in `Lᵠ` gives a vector weight `ψ eᵢ` in `Lᵠ(μ; ℝᵈ)`. -/
theorem weightMemLp {ψ : α → ℝ} {q : ℝ≥0∞} (hψ : MemLp ψ q μ) (i : Fin d) :
    MemLp (fun z => ψ z • EuclideanSpace.single i (1 : ℝ)) q μ :=
  hψ.of_le (hψ.aestronglyMeasurable.smul_const _) (Eventually.of_forall fun z => by
    simp [norm_smul])

/-- The functional `g ↦ ∫ gᵢ ψ dμ` on `Lᵖ(μ; ℝᵈ)` for a weight `ψ ∈ Lᵠ`, `q` the conjugate
exponent of `p`: the unbounded-weight version of `coordWeightCLM`. -/
def coordWeightLpCLM (ψ : α → ℝ) (hψ : MemLp ψ (ENNReal.conjExponent p) μ) (i : Fin d) :
    StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ) :=
  (innerSL ℝ).lpPairing μ (ENNReal.conjExponent p) p ((weightMemLp hψ i).toLp _)

theorem coordWeightLpCLM_apply (ψ : α → ℝ) (hψ : MemLp ψ (ENNReal.conjExponent p) μ) (i : Fin d)
    (g : Lp (EuclideanSpace ℝ (Fin d)) p μ) :
    coordWeightLpCLM ψ hψ i g = ∫ z, g z i * ψ z ∂μ := by
  unfold coordWeightLpCLM
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (weightMemLp hψ i)] with z hz
  rw [hz]
  have h2 : innerSL ℝ (ψ z • EuclideanSpace.single i (1 : ℝ)) (g z) = g z i * ψ z := by
    rw [innerSL_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  exact h2

end LpWeights

section LpTransfer

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- A weight in `Lᵠ(box cylinder)`, `q < ∞`, is carried to a weight in `Lᵠ(torus cylinder)`. -/
theorem memLp_boxPullWeight (hlt : ∀ i, a i < b i) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    {w : ℝ × (Fin N → ℝ) → ℝ} (hwq : MemLp w q (boxCylinderMeasure a b T)) :
    MemLp (boxPullWeight a b w) q (cylinderMeasure N T) := by
  have hwm := hwq.aestronglyMeasurable
  have hmap := map_restrict_centralStrip hlt T
  have hw' : AEStronglyMeasurable w (((cylinderMeasure N T).restrict (centralStrip a b)).map
      (boxPullMap a b)) := by rw [hmap]; exact hwm.smul_measure _
  have h1 : eLpNorm (boxPullWeight a b w) q (cylinderMeasure N T) =
      eLpNorm (fun z => w (boxPullMap a b z)) q ((cylinderMeasure N T).restrict
        (centralStrip a b)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_centralStrip.nullMeasurableSet
  have h2 := eLpNorm_map_measure (p := q) hw' measurable_boxPullMap.aemeasurable
  rw [hmap, eLpNorm_smul_measure_of_ne_top hq] at h2
  change eLpNorm (boxPullWeight a b w) q (cylinderMeasure N T) < ⊤
  rw [h1]
  change eLpNorm (w ∘ boxPullMap a b) q _ < ⊤
  rw [← h2, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.ofReal_ne_top)) hwq
  exact hwm

end LpTransfer

section Main

open AnalysisBase.Lp

/-- The gradient of `HasAnisotropicBV` depends only on its almost-everywhere class. -/
theorem hasAnisotropicBV_congr_grad {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g g' : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} (h : HasAnisotropicBV T u g τ)
    (he : g =ᵐ[cylinderMeasure d T] g') : HasAnisotropicBV T u g' τ := by
  obtain ⟨hT, hu, hg, hτ, htime, hspace⟩ := h
  refine ⟨hT, hu, hg.congr he, hτ, htime, fun i => ?_⟩
  exact (hasWeakSpaceDeriv_congr (ae_eq_refl u) (he.mono fun z hz => by simp only [hz])).mp
    (hspace i)

variable {n : ℕ} {a b : Fin (n + 1) → ℝ} {T : ℝ}

/-- **Compactness for `HasBoxBV`, with the limit in the class.** Let `uₖ` be `HasBoxBV` on the
box cylinder `(0,T) × ∏ (aᵢ, bᵢ)`, with `∫|uₖ| + |τₖ|(Q) ≤ M` and the gradients bounded in
`L^p`, `1 < p < ∞`. A subsequence satisfies:

* the limit `v`, with gradient `hg`, time measure `τv` and traces `v0`, `vEnd`, `vLat`, is
  `HasBoxBV a b T v hg τv v0 vEnd vLat`;
* `uₖ → v` in `L¹(Q_T)`;
* `∂ᵢuₖ ⇀ hgᵢ` against every weight `w ∈ L^{p'}(Q_T)`, `p'` the conjugate exponent of `p`: this is
  weak convergence in `L^p`.

Nothing is assumed about the limit: the traces and the lateral trace are those produced by the
periodic theory on the extensions and by `hasBoxBV_pullBack`. The time measure `τv` is the pull
back of the weak-star limit of the extended measures; its relation to the weak-star limit of the
time measures `τₖ` on the closed box cylinder, and to the traces of `uₖ`, is in
`BoxBVCompactnessDefect`. -/
theorem hasBoxBV_compactness_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hlt : ∀ i, a i < b i) (hT : 0 < T)
    {u : ℕ → ℝ × (Fin (n + 1) → ℝ) → ℝ} {g : ℕ → ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {τ : ℕ → SignedMeasure (ℝ × (Fin (n + 1) → ℝ))} {u0 uEnd : ℕ → (Fin (n + 1) → ℝ) → ℝ}
    {uLat : ℕ → ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {M : ℝ}
    (hM : ∀ k, (∫ z, |u k z| ∂boxCylinderMeasure a b T) + ((τ k).variation univ).toReal ≤ M)
    (hgp : ∀ k, MemLp (fun z => (WithLp.toLp 2 (g k z) : EuclideanSpace ℝ (Fin (n + 1)))) p
      (boxCylinderMeasure a b T)) {Mg : ℝ}
    (hMg : ∀ k, eLpNorm (fun z => (WithLp.toLp 2 (g k z) : EuclideanSpace ℝ (Fin (n + 1)))) p
      (boxCylinderMeasure a b T) ≤ ENNReal.ofReal Mg) :
    ∃ (k : ℕ → ℕ) (v : ℝ × (Fin (n + 1) → ℝ) → ℝ)
      (hg : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
      (τv : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))) (v0 vEnd : (Fin (n + 1) → ℝ) → ℝ)
      (vLat : ℝ × (Fin (n + 1) → ℝ) → ℝ), StrictMono k ∧
      HasBoxBV a b T v hg τv v0 vEnd vLat ∧
      Tendsto (fun m => ∫ z, |u (k m) z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0) ∧
      ∀ i (w : ℝ × (Fin (n + 1) → ℝ) → ℝ),
        MemLp w (ENNReal.conjExponent p) (boxCylinderMeasure a b T) →
        Tendsto (fun m => ∫ z, g (k m) z i * w z ∂boxCylinderMeasure a b T) atTop
          (𝓝 (∫ z, hg z i * w z ∂boxCylinderMeasure a b T)) := by
  classical
  have hmem : ∀ k, MemLp (boxExtGrad a b (g k)) p (cylinderMeasure (n + 1) T) := fun k =>
    memLp_boxExtGrad hlt hp_top (h k).integrable_g (hgp k)
  let gt : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) p (cylinderMeasure (n + 1) T) :=
    fun k => (hmem k).toLp _
  have hgt : ∀ k, ⇑(gt k) =ᵐ[cylinderMeasure (n + 1) T] boxExtGrad a b (g k) := fun k =>
    MemLp.coeFn_toLp _
  have hBV : ∀ k, HasAnisotropicBV T (boxExt a b (u k)) (gt k) (boxExtSigned a b (τ k)) :=
    fun k => hasAnisotropicBV_congr_grad ((h k).hasAnisotropicBV_ext hlt hT) (hgt k).symm
  have hbound : ∃ C : ℝ, ∀ k, (∫ z, |boxExt a b (u k) z| ∂cylinderMeasure (n + 1) T) + ‖gt k‖ +
      ((boxExtSigned a b (τ k)).variation univ).toReal ≤ C := by
    set K3 : ℝ := (ENNReal.ofReal (∑ i, 2 * (b i - a i)) *
      (cellConst a b ^ (1 / p).toReal * ENNReal.ofReal Mg)).toReal with hK3
    have hK1 : 0 ≤ (cellConst a b).toReal := ENNReal.toReal_nonneg
    refine ⟨(cellConst a b).toReal * M + K3, fun k => ?_⟩
    have h1 := integral_abs_boxExt hlt (h k).integrable_u
    have h2 : ‖gt k‖ ≤ K3 := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hgt k)]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          cellConst_ne_top) ENNReal.ofReal_ne_top)) ?_
      refine (eLpNorm_boxExtGrad_le hlt hp_top (g k)
        (integrable_boxExtGrad hlt (h k).integrable_g).aestronglyMeasurable
        (hgp k).aestronglyMeasurable).trans ?_
      gcongr
      exact hMg k
    have h3 : ((boxExtSigned a b (τ k)).variation univ).toReal ≤
        (cellConst a b).toReal * ((τ k).variation univ).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top cellConst_ne_top (measure_ne_top _ _))
        (variation_boxExtSigned_univ_le (a := a) (b := b) (τ k))
      rwa [ENNReal.toReal_mul] at this
    have h4 := mul_le_mul_of_nonneg_left (hM k) hK1
    rw [h1]
    rw [mul_add] at h4
    linarith
  obtain ⟨k, V, H, σ, hk, hlimBV, hL1, hweak, -⟩ := anisotropic_compactness hp
    (lt_top_iff_ne_top.2 hp_top) (fun m => boxExt a b (u m)) gt
    (fun m => boxExtSigned a b (τ m)) hBV hbound
  obtain ⟨α, β, htr, -, -⟩ := bv_time_trace_green V (⇑H) σ hlimBV
  obtain ⟨uLat', hbox⟩ := hasBoxBV_pullBack hlt hlimBV htr
  refine ⟨k, boxPullFun a b V, boxPullGrad a b ⇑H, boxPullSigned a b σ, boxPullTrace a b α,
    boxPullTrace a b β, uLat', hk, hbox, ?_, ?_⟩
  · refine squeeze_zero (fun m => integral_nonneg fun z => abs_nonneg _)
      (fun m => integral_abs_sub_boxPull_le hlt (h (k m)).integrable_u hlimBV.2.1) ?_
    simpa using hL1.const_mul (periodVol a b)
  · intro i w hwq
    have hwm := hwq.aestronglyMeasurable
    have hq : ENNReal.conjExponent p ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hp).ne'⟩
    have hWq := memLp_boxPullWeight (T := T) hlt hq hwq
    have hℓ := hweak (coordWeightLpCLM (p := p) (boxPullWeight a b w) hWq i)
    simp only [coordWeightLpCLM_apply] at hℓ
    have hc : (2 * (b i - a i))⁻¹ * periodVol a b ≠ 0 := by
      have := periodVol_pos (a := a) (b := b) hlt
      have : 0 < b i - a i := sub_pos.2 (hlt i)
      positivity
    have hcc : (2 * (b i - a i))⁻¹ * periodVol a b *
        (2 * (b i - a i) * (periodVol a b)⁻¹) = 1 := by
      have := (periodVol_pos (a := a) (b := b) hlt).ne'
      have : b i - a i ≠ 0 := (sub_pos.2 (hlt i)).ne'
      field_simp
    have hH := integral_boxPullGrad_weight (T := T) hlt ((Lp.memLp H).integrable Fact.out) hwm i
    have hlim : (2 * (b i - a i))⁻¹ * periodVol a b *
        (∫ z, H z i * boxPullWeight a b w z ∂cylinderMeasure (n + 1) T) =
        ∫ z, boxPullGrad a b ⇑H z i * w z ∂boxCylinderMeasure a b T := by
      rw [hH]
      linear_combination (∫ z, boxPullGrad a b ⇑H z i * w z ∂boxCylinderMeasure a b T) * hcc
    have hseq : ∀ m, (2 * (b i - a i))⁻¹ * periodVol a b *
        (∫ z, (gt (k m)) z i * boxPullWeight a b w z ∂cylinderMeasure (n + 1) T) =
        ∫ z, g (k m) z i * w z ∂boxCylinderMeasure a b T := fun m => by
      have e1 : ∫ z, (gt (k m)) z i * boxPullWeight a b w z ∂cylinderMeasure (n + 1) T =
          ∫ z, boxExtGrad a b (g (k m)) z i * boxPullWeight a b w z
            ∂cylinderMeasure (n + 1) T :=
        integral_congr_ae ((hgt (k m)).mono fun z hz => by simp only [hz])
      rw [e1, integral_boxExtGrad_weight hlt (h (k m)).integrable_g hwm i]
      linear_combination (∫ z, g (k m) z i * w z ∂boxCylinderMeasure a b T) * hcc
    rw [← hlim]
    exact (hℓ.const_mul ((2 * (b i - a i))⁻¹ * periodVol a b)).congr hseq

end Main

end

end AnalysisBase.BoundedVariation
