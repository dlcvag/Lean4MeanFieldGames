/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.AdaptedMaximal

/-!
# Lebesgue points of a composition, and kernels carried by the cylinders

Second half of `lem:mollification-convergence-with-adapted.Lebesgue` (`main.tex` 1312–1335).

* `tendsto_cylAvg_comp` (`lebesgue-point-at-composition`, 1319): if `z` is an `L^σ`-Lebesgue
  point of `θ` along the cylinders `C_{ξₙ,τₙ}(z)` and `G` is continuous with `σ`-growth, then the
  averages of `‖G(θ w) - G(θ z)‖` over the cylinders tend to `0` (the "standard truncation
  argument");
* `tendsto_integral_comp_kernel` (`half-convolution-lebesgue-point-approximation`, 1318, and the
  chain of estimates of 1321–1334): for kernels `kₙ ≥ 0` of integral `1`, supported in
  `C_{ξₙ,τₙ}(z) - z` and bounded by `c / |C_{ξₙ,τₙ}(z)|`, `∫ G(θ(z+v)) kₙ(v) dv → G(θ z)`.

Together with `adaptedMax_lebesgue` this is the paper's lemma; the kernel hypotheses hold for the
half kernel `K_{ξₙ,τₙ}` with `c = ‖ζ̄‖_∞ ‖ζ̂‖_∞ |B₁(0)|`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

namespace AnalysisBase.Lp.AdaptedMaximal

noncomputable section

variable {d : ℕ}

/-- Continuity plus `σ`-growth: `|G s - G s₀| ≤ e + B ‖s - s₀‖^σ`. -/
theorem exists_comp_bound {F : Type*} [NormedAddCommGroup F] {G : F → ℝ} (hG : Continuous G)
    {A σ : ℝ} (hσ : 0 < σ) (hA0 : 0 ≤ A) (hA : ∀ s, |G s| ≤ A * (1 + ‖s‖ ^ σ)) (s₀ : F)
    {e : ℝ} (he : 0 < e) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |G s - G s₀| ≤ e + B * ‖s - s₀‖ ^ σ := by
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuous_iff.1 hG s₀ e he
  set B : ℝ := (A + |G s₀|) * (δ ^ σ)⁻¹ + A * (1 + ‖s₀‖ / δ) ^ σ with hB
  have hδσ : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ σ
  refine ⟨B, by positivity, fun s => ?_⟩
  have hr0 : 0 ≤ ‖s - s₀‖ ^ σ := Real.rpow_nonneg (norm_nonneg _) σ
  have hBr : 0 ≤ B * ‖s - s₀‖ ^ σ := mul_nonneg (by positivity) hr0
  by_cases hs : ‖s - s₀‖ < δ
  · have := hδG s (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at this
    linarith
  · push Not at hs
    have h1 : |G s - G s₀| ≤ |G s| + |G s₀| := abs_sub _ _
    have h2 : 1 ≤ ‖s - s₀‖ ^ σ * (δ ^ σ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hδσ, one_mul]
      exact Real.rpow_le_rpow hδ.le hs hσ.le
    have h3 : ‖s‖ ≤ ‖s - s₀‖ * (1 + ‖s₀‖ / δ) := by
      have h4 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
        calc ‖s‖ = ‖(s - s₀) + s₀‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h5 : ‖s₀‖ ≤ ‖s - s₀‖ * (‖s₀‖ / δ) := by
        rw [mul_div_assoc', le_div_iff₀ hδ]
        have := mul_le_mul_of_nonneg_right hs (norm_nonneg s₀)
        linarith
      calc ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := h4
        _ ≤ ‖s - s₀‖ + ‖s - s₀‖ * (‖s₀‖ / δ) := by linarith
        _ = _ := by ring
    have h6 : ‖s‖ ^ σ ≤ ‖s - s₀‖ ^ σ * (1 + ‖s₀‖ / δ) ^ σ := by
      rw [← Real.mul_rpow (norm_nonneg _) (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) h3 hσ.le
    have h7 := hA s
    have hAn : 0 ≤ A := hA0
    calc |G s - G s₀| ≤ |G s| + |G s₀| := h1
      _ ≤ A * (1 + ‖s‖ ^ σ) + |G s₀| := by linarith
      _ ≤ A + A * (‖s - s₀‖ ^ σ * (1 + ‖s₀‖ / δ) ^ σ) + |G s₀| := by
          nlinarith [mul_le_mul_of_nonneg_left h6 hAn]
      _ ≤ (A + |G s₀|) * (‖s - s₀‖ ^ σ * (δ ^ σ)⁻¹) +
          A * (‖s - s₀‖ ^ σ * (1 + ‖s₀‖ / δ) ^ σ) := by
          have : 0 ≤ A + |G s₀| := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h2 this]
      _ = B * ‖s - s₀‖ ^ σ := by rw [hB]; ring
      _ ≤ e + B * ‖s - s₀‖ ^ σ := by linarith

/-- **The Lebesgue point of a composition** (`lebesgue-point-at-composition`, `main.tex` 1319). -/
theorem tendsto_cylAvg_comp {ξ τ : ℕ → ℝ} (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n) {σ : ℝ}
    (hσ : 0 < σ) {F : Type*} [NormedAddCommGroup F] {θ : ℝ × EuclideanSpace ℝ (Fin d) → F}
    {G : F → ℝ} (hG : Continuous G) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ s, |G s| ≤ A * (1 + ‖s‖ ^ σ))
    (z : ℝ × EuclideanSpace ℝ (Fin d))
    (hz : Tendsto (fun n => cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z) atTop (𝓝 0)) :
    Tendsto (fun n => cylAvg ξ τ (fun w => ‖G (θ w) - G (θ z)‖ₑ) n z) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set e : ℝ := (min ε 1).toReal / 2 with he
  have hmin : min ε 1 ≠ 0 := by simpa using hε.ne'
  have hmint : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have he0 : 0 < e := by
    have := ENNReal.toReal_pos hmin hmint
    rw [he]; positivity
  have hee : ENNReal.ofReal e + ENNReal.ofReal e ≤ ε := by
    rw [← ENNReal.ofReal_add he0.le he0.le, show e + e = (min ε 1).toReal by rw [he]; ring,
      ENNReal.ofReal_toReal hmint]
    exact min_le_left _ _
  obtain ⟨B, hB0, hB⟩ := exists_comp_bound hG hσ hA0 hA (θ z) he0
  have hBt : ENNReal.ofReal B ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : Tendsto (fun n => ENNReal.ofReal B * cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z)
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hz (Or.inr hBt) (a := ENNReal.ofReal B)
    simpa using this
  have h2 := (ENNReal.tendsto_nhds_zero.1 h1) (ENNReal.ofReal e) (by simpa using he0)
  filter_upwards [h2] with n hn
  have hpt : ∀ w, ‖G (θ w) - G (θ z)‖ₑ ≤
      ENNReal.ofReal e + ENNReal.ofReal B * ‖θ w - θ z‖ₑ ^ σ := by
    intro w
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |G (θ w) - G (θ z)| ≤ ENNReal.ofReal (e + B * ‖θ w - θ z‖ ^ σ) :=
          ENNReal.ofReal_le_ofReal (hB _)
      _ = ENNReal.ofReal e + ENNReal.ofReal B * ‖θ w - θ z‖ₑ ^ σ := by
          rw [ENNReal.ofReal_add he0.le (mul_nonneg hB0 (Real.rpow_nonneg (norm_nonneg _) σ)),
            ENNReal.ofReal_mul hB0, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hσ.le]
  calc cylAvg ξ τ (fun w => ‖G (θ w) - G (θ z)‖ₑ) n z
      ≤ cylAvg ξ τ (fun w => ENNReal.ofReal e +
          ENNReal.ofReal B * ‖θ w - θ z‖ₑ ^ σ) n z := cylAvg_mono hpt n z
    _ = ENNReal.ofReal e + ENNReal.ofReal B * cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z := by
        rw [cylAvg_add (φ := fun _ => ENNReal.ofReal e) aemeasurable_const,
          cylAvg_const hξ0 hτ0, cylAvg_const_mul hBt]
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e := by gcongr
    _ ≤ ε := hee

/-- **Kernels carried by the cylinders** (`main.tex` 1318–1335). If `z` is an `L^σ`-Lebesgue point
of `θ` along the cylinders, `G` is continuous with `σ`-growth, and the measurable kernels
`kₙ ≥ 0` of integral `1` are carried by `C_{ξₙ,τₙ}(z) - z` and bounded by
`c / |C_{ξₙ,τₙ}(z)|`, then `∫ G(θ(z + v)) kₙ(v) dv → G(θ z)`. -/
theorem tendsto_integral_comp_kernel {ξ τ : ℕ → ℝ} (hξ0 : ∀ n, 0 < ξ n) (hτ0 : ∀ n, 0 < τ n)
    {σ : ℝ} (hσ : 0 < σ) {F : Type*} [NormedAddCommGroup F]
    {θ : ℝ × EuclideanSpace ℝ (Fin d) → F} (hθm : AEStronglyMeasurable θ volume) {G : F → ℝ}
    (hG : Continuous G) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ s, |G s| ≤ A * (1 + ‖s‖ ^ σ))
    (z : ℝ × EuclideanSpace ℝ (Fin d))
    (hz : Tendsto (fun n => cylAvg ξ τ (fun w => ‖θ w - θ z‖ₑ ^ σ) n z) atTop (𝓝 0))
    {k : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hk0 : ∀ n v, 0 ≤ k n v)
    (hkm : ∀ n, Measurable (k n)) (hk1 : ∀ n, ∫ v, k n v = 1)
    (hsupp : ∀ n v, k n v ≠ 0 → z + v ∈ halfCylinder (τ n) (ξ n) z) {c : ℝ}
    (hkc : ∀ n v, k n v ≤ c / (volume (halfCylinder (τ n) (ξ n) z)).toReal) :
    Tendsto (fun n => ∫ v, G (θ (z + v)) * k n v) atTop (𝓝 (G (θ z))) := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  set g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun w => G (θ w) with hg
  have hgm : AEStronglyMeasurable g volume := hG.comp_aestronglyMeasurable hθm
  have ha := tendsto_cylAvg_comp hξ0 hτ0 hσ hG hA0 hA z hz
  set a : ℕ → ℝ≥0∞ := fun n => cylAvg ξ τ (fun w => ‖g w - g z‖ₑ) n z with ha_def
  have hper : ∀ n, a n < ⊤ → ‖(∫ v, g (z + v) * k n v) - g z‖ₑ ≤ ENNReal.ofReal c * a n := by
    intro n hn
    set C := halfCylinder (τ n) (ξ n) z with hC
    have hVpos : 0 < volume C := volume_halfCylinder_pos (hτ0 n) (hξ0 n) z
    have hVtop : volume C < ⊤ := volume_halfCylinder_lt_top z
    have hVr : 0 < (volume C).toReal := ENNReal.toReal_pos hVpos.ne' hVtop.ne
    set I : ℝ≥0∞ := ∫⁻ w in C, ‖g w - g z‖ₑ with hI
    have haI : a n = I / volume C := rfl
    have hItop : I < ⊤ := by
      have : I = a n * volume C := by
        rw [haI, ENNReal.div_mul_cancel hVpos.ne' hVtop.ne]
      rw [this]; exact ENNReal.mul_lt_top hn hVtop
    set h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun v => (g (z + v) - g z) * k n v with hh
    have hmeas : AEStronglyMeasurable h volume :=
      ((hgm.comp_quasiMeasurePreserving
        (measurePreserving_add_left volume z).quasiMeasurePreserving).sub
          aestronglyMeasurable_const).mul (hkm n).aestronglyMeasurable
    have hbound : ∀ v, ‖h v‖ₑ ≤ ENNReal.ofReal (c / (volume C).toReal) *
        C.indicator (fun w => ‖g w - g z‖ₑ) (z + v) := by
      intro v
      by_cases hk : k n v = 0
      · simp [hh, hk]
      · have hv : z + v ∈ C := hsupp n v hk
        rw [indicator_of_mem hv]
        simp only [hh, enorm_mul]
        rw [Real.enorm_of_nonneg (hk0 n v), mul_comm]
        gcongr
        exact hkc n v
    have hfin : ∫⁻ v, ‖h v‖ₑ ≤ ENNReal.ofReal (c / (volume C).toReal) * I := by
      calc ∫⁻ v, ‖h v‖ₑ ≤ ∫⁻ v, ENNReal.ofReal (c / (volume C).toReal) *
            C.indicator (fun w => ‖g w - g z‖ₑ) (z + v) := lintegral_mono hbound
        _ = ENNReal.ofReal (c / (volume C).toReal) *
            ∫⁻ v, C.indicator (fun w => ‖g w - g z‖ₑ) (z + v) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (c / (volume C).toReal) * I := by
            rw [lintegral_add_left_eq_self (fun w => C.indicator (fun w => ‖g w - g z‖ₑ) w) z,
              lintegral_indicator (measurableSet_halfCylinder _ _ _)]
    have hhint : Integrable h volume :=
      ⟨hmeas, hasFiniteIntegral_iff_enorm.2
        (lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hItop))⟩
    have hkint : Integrable (k n) volume := integrable_of_integral_eq_one (hk1 n)
    have hsplit : ∫ v, g (z + v) * k n v = (∫ v, h v) + g z := by
      have : ∀ v, g (z + v) * k n v = h v + g z * k n v := fun v => by simp only [hh]; ring
      simp_rw [this]
      rw [integral_add hhint (hkint.const_mul _), integral_const_mul, hk1 n, mul_one]
    rw [hsplit, add_sub_cancel_right]
    refine (enorm_integral_le_lintegral_enorm h).trans (hfin.trans ?_)
    rw [haI, ENNReal.ofReal_div_of_pos hVr, ENNReal.ofReal_toReal hVtop.ne, div_eq_mul_inv,
      div_eq_mul_inv]
    ring_nf
    exact le_rfl
  have hlim : Tendsto (fun n => ‖(∫ v, g (z + v) * k n v) - g z‖ₑ) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, a n < ⊤ := by
      have := (ENNReal.tendsto_nhds_zero.1 ha) 1 one_pos
      filter_upwards [this] with n hn using lt_of_le_of_lt hn ENNReal.one_lt_top
    have hup : Tendsto (fun n => ENNReal.ofReal c * a n) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => zero_le) ?_
    filter_upwards [hev] with n hn using hper n hn
  exact tendsto_iff_edist_tendsto_0.2 (by simpa [edist_eq_enorm_sub] using hlim)

end

end AnalysisBase.Lp.AdaptedMaximal
