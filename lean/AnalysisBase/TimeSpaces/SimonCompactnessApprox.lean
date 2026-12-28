/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.SimonCompactnessBox

/-!
# Compactness in `L¹(0,T; L^p(Ω))` for functions that are `C¹` only on the closed box

`simon_Lp_compact_c1` (`SimonCompactnessBox`) is stated for functions that are `C¹` on all of
`ℝ^{N+1}`. The functions of `u:localized-compactness` (lines 2246-2251 of `GomesRicciardi2026`) are
`C¹` on the closed space-time box `[0,T] × Ω̄` only. This file gives the form of Simon's theorem
for such functions: if each `w k` is uniformly within `ε k → 0`, on the closed box, of a globally
`C¹` function `ζ k` which satisfies the hypotheses of `simon_Lp_compact_c1`, then the conclusion of
`simon_Lp_compact_c1` holds for the sequence `w k` (and with the same limit `F`).

* `simon_Lp_compact_approx`: the statement. The proof is `simon_Lp_compact_c1` for `ζ k`, and
  `‖w k(t) - ζ k(t)‖_{L^p(Ω)} ≤ |Ω|^{1/p} ε k` for every `t ∈ [0,T]`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.TimeSpaces

noncomputable section

section Approx

/-- **Simon's compactness for functions `C¹` on the closed box** (see the file header). The
hypotheses on `ζ` are those of `simon_Lp_compact_c1`; `w k` is any measurable function with
`|w k - ζ k| ≤ ε k` on the closed space-time box, `ε k → 0`. -/
theorem simon_Lp_compact_approx {n : ℕ} (a b : Fin (n + 1) → ℝ) (hlt : ∀ i, a i < b i) (T : ℝ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      p < ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r))
    {ζ : ℕ → (Fin (n + 1 + 1) → ℝ) → ℝ} (hζ : ∀ k, ContDiff ℝ 1 (ζ k)) {C : ℝ}
    (hx0 : ∀ k, ∫⁻ t in Icc 0 T, eLpNorm (fun x => ζ k (Fin.cons t x)) r
      (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C)
    (hxi : ∀ k (i : Fin (n + 1)), ∫⁻ t in Icc 0 T,
      eLpNorm (fun x => fderiv ℝ (ζ k) (Fin.cons t x) (Pi.single i.succ 1)) r
        (volume.restrict (Icc a b)) ≤ ENNReal.ofReal C)
    (ht : ∀ k, eLpNorm (fun z => fderiv ℝ (ζ k) z (Pi.single 0 1)) 1
      (volume.restrict (Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b))) ≤
        ENNReal.ofReal C)
    {w : ℕ → (Fin (n + 1 + 1) → ℝ) → ℝ} (hw : ∀ k, Measurable (w k))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ k, ∀ z ∈ Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b),
      |w k z - ζ k z| ≤ ε k) :
    ∃ (F : (Fin (n + 1 + 1) → ℝ) → ℝ) (φ : ℕ → ℕ), Measurable F ∧ StrictMono φ ∧
      MemLp F 1 (volume.restrict (Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b))) ∧
      Tendsto (fun k => ∫⁻ t in Icc 0 T, eLpNorm (fun x => w (φ k) (Fin.cons t x) -
        F (Fin.cons t x)) p (volume.restrict (Icc a b))) atTop (𝓝 0) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        Tendsto (fun j => eLpNorm (fun x => w (φ (ψ j)) (Fin.cons t x) - F (Fin.cons t x)) p
          (volume.restrict (Icc a b))) atTop (𝓝 0) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨F, φ, hFm, hφ, hFmem, hconv, -⟩ :=
    simon_Lp_compact_c1 a b hlt T hr_top hp1 hp_top hcrit hζ hx0 hxi ht
  set ν : Measure (Fin (n + 1) → ℝ) := volume.restrict (Icc a b) with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hcont : ∀ k, Continuous (ζ k) := fun k => (hζ k).continuous
  have hmeasd : ∀ k, Measurable (fun z => w (φ k) z - F z) := fun k => (hw _).sub hFm
  -- the uniform closeness, at every time of `[0,T]`
  set c : ℕ → ℝ≥0∞ := fun k => ν Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal (ε (φ k)) with hc
  have hslice : ∀ k, ∀ t ∈ Icc (0 : ℝ) T,
      eLpNorm (fun x => w (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν ≤
        eLpNorm (fun x => ζ (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν + c k := by
    intro k t ht
    have hw1 : AEStronglyMeasurable (fun x => w (φ k) (Fin.cons t x)) ν :=
      ((hw _).comp (continuous_cons t).measurable).aestronglyMeasurable
    have hz1 : AEStronglyMeasurable (fun x => ζ (φ k) (Fin.cons t x)) ν :=
      ((hcont _).comp (continuous_cons t)).aestronglyMeasurable
    have e : (fun x => w (φ k) (Fin.cons t x) - F (Fin.cons t x)) =
        (fun x => w (φ k) (Fin.cons t x) - ζ (φ k) (Fin.cons t x)) +
          (fun x => ζ (φ k) (Fin.cons t x) - F (Fin.cons t x)) := by
      funext x; simp
    rw [e, add_comm (eLpNorm (fun x => ζ (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν)]
    refine (eLpNorm_add_le hp1).trans (add_le_add_left ?_ _)
    refine eLpNorm_le_of_ae_bound (hw1.sub hz1) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := a) (b := b))] with x hx
    have hmem : (Fin.cons t x : Fin (n + 1 + 1) → ℝ) ∈
        Icc (Fin.cons 0 a : Fin (n + 1 + 1) → ℝ) (Fin.cons T b) := by
      rw [mem_Icc]
      constructor <;> intro j <;> refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ht.1
      · simpa using hx.1 i
      · simpa using ht.2
      · simpa using hx.2 i
    have := hclose (φ k) _ hmem
    simpa [Real.norm_eq_abs] using this
  have hmain : Tendsto (fun k => ∫⁻ t in Icc 0 T,
      eLpNorm (fun x => w (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν) atTop (𝓝 0) := by
    have hbound : ∀ k, ∫⁻ t in Icc 0 T,
        eLpNorm (fun x => w (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν ≤
        (∫⁻ t in Icc 0 T, eLpNorm (fun x => ζ (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν) +
          c k * ENNReal.ofReal T := by
      intro k
      calc ∫⁻ t in Icc 0 T, eLpNorm (fun x => w (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν
          ≤ ∫⁻ t in Icc 0 T, (eLpNorm (fun x => ζ (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν +
              c k) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact hslice k t ht
        _ = _ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const,
              Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    have hc0 : Tendsto (fun k => c k * ENNReal.ofReal T) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ENNReal.ofReal (ε (φ k))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (hε.comp hφ.tendsto_atTop)
        simpa using this
      have h2 := ENNReal.Tendsto.const_mul (a := ν Set.univ ^ p.toReal⁻¹) h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          (measure_ne_top _ _)))
      have h3 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal T) h2
        (Or.inr ENNReal.ofReal_ne_top)
      simpa [hc] using h3
    have := hconv.add hc0
    rw [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
      hbound
  refine ⟨F, φ, hFm, hφ, hFmem, hmain, ?_⟩
  exact exists_subseq_ae_tendsto_zero (μ := volume.restrict (Icc (0 : ℝ) T))
    (g := fun k t => eLpNorm (fun x => w (φ k) (Fin.cons t x) - F (Fin.cons t x)) p ν)
    (fun k => measurable_sliceNorm ν (hmeasd k) hp0 hp_top) hmain

end Approx

end

end AnalysisBase.TimeSpaces
