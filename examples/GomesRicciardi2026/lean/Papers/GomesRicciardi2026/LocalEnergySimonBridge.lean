/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergySlicePair
import Papers.GomesRicciardi2026.LocalEnergySlice
import Papers.GomesRicciardi2026.MassSlicesSlices
import AnalysisBase.TimeSpaces.SimonCompactnessApprox

/-!
# Bridge between the paper's space-time `ℝ × ℝᴺ` and the library's `Fin (N+1) → ℝ` (packet P15)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`.

The library's Simon theorem (`simon_Lp_compact_approx`) is stated on `Fin (N+1) → ℝ` with the time
coordinate first, slices `fun x => u (Fin.cons t x)`. The paper's functions live on
`SpaceTime N = ℝ × Point N`.

* `toCons ζ`: the function `z ↦ ζ (z 0, fun i => z i.succ)`; `toCons ζ (Fin.cons t x) = ζ (t, x)`
  (`toCons_cons`). **The only new definition of this file.**
* `contDiff_toCons`, `fderiv_toCons_single_succ`, `fderiv_toCons_zero`: derivatives.
* `lintegral_cyl_eq_slices`: Fubini for `cylMeasure`, over `Icc 0 T`.
* `lintegral_slice_eLpNorm_one`, `lintegral_slice_eLpNorm_le`: `∫₀ᵀ ‖F(t,·)‖_{L^s(Ω)}` against the
  integral over the cylinder.
* `hcrit_self`: the critical-exponent condition for `p = r` (a Poincaré-Sobolev inequality with the
  `L^r` norm of the function).
* `pairing_tendsto_of_Lp`: the pairing at one time converges when `V_j → U` in `L^{q'}(Ω)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section Bridge

/-- A function of `(t,x)` as a function of `Fin.cons t x`. -/
def toCons {N : ℕ} (ζ : SpaceTime N → ℝ) : (Fin (N + 1) → ℝ) → ℝ :=
  fun z => ζ (z 0, fun i => z i.succ)

variable {N : ℕ}

theorem toCons_cons (ζ : SpaceTime N → ℝ) (t : ℝ) (x : Point N) :
    toCons ζ (Fin.cons t x : Fin (N + 1) → ℝ) = ζ (t, x) := by
  simp [toCons]

/-- The linear map `z ↦ (z 0, tail z)`. -/
def consCLM (N : ℕ) : (Fin (N + 1) → ℝ) →L[ℝ] ℝ × (Fin N → ℝ) :=
  (ContinuousLinearMap.proj 0).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ)

theorem consCLM_apply (z : Fin (N + 1) → ℝ) : consCLM N z = (z 0, fun i => z i.succ) := rfl

theorem toCons_eq_comp (ζ : SpaceTime N → ℝ) : toCons ζ = ζ ∘ consCLM N := rfl

theorem contDiff_toCons {ζ : SpaceTime N → ℝ} (hζ : ContDiff ℝ 1 ζ) : ContDiff ℝ 1 (toCons ζ) :=
  hζ.comp (consCLM N).contDiff

theorem fderiv_toCons {ζ : SpaceTime N → ℝ} (hζ : ContDiff ℝ 1 ζ) (z w : Fin (N + 1) → ℝ) :
    fderiv ℝ (toCons ζ) z w = fderiv ℝ ζ (z 0, fun i => z i.succ) (w 0, fun i => w i.succ) := by
  have h := ((hζ.differentiable one_ne_zero (consCLM N z)).hasFDerivAt).comp z
    (consCLM N).hasFDerivAt
  rw [toCons_eq_comp, h.fderiv]
  rfl

theorem fderiv_toCons_single_succ {ζ : SpaceTime N → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (z : Fin (N + 1) → ℝ) (i : Fin N) :
    fderiv ℝ (toCons ζ) z (Pi.single i.succ 1) =
      fderiv ℝ ζ (z 0, fun i => z i.succ) (0, Pi.single i 1) := by
  have e : ((Pi.single i.succ (1 : ℝ) : Fin (N + 1) → ℝ) 0,
      fun k => (Pi.single i.succ (1 : ℝ) : Fin (N + 1) → ℝ) k.succ) =
      ((0 : ℝ), (Pi.single i 1 : Point N)) := by
    refine Prod.ext (Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm 1) (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk; simp
    · have : k.succ ≠ i.succ := fun h => hk (Fin.succ_injective _ h)
      simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hk]
  rw [fderiv_toCons hζ, e]

theorem fderiv_toCons_zero {ζ : SpaceTime N → ℝ} (hζ : ContDiff ℝ 1 ζ) (z : Fin (N + 1) → ℝ) :
    fderiv ℝ (toCons ζ) z (Pi.single 0 1) =
      fderiv ℝ ζ (z 0, fun i => z i.succ) (1, 0) := by
  have e : ((Pi.single (0 : Fin (N + 1)) (1 : ℝ) : Fin (N + 1) → ℝ) 0,
      fun k => (Pi.single (0 : Fin (N + 1)) (1 : ℝ) : Fin (N + 1) → ℝ) k.succ) =
      ((1 : ℝ), (0 : Point N)) := by
    refine Prod.ext (by simp) (funext fun k => ?_)
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero k) 1
  rw [fderiv_toCons hζ, e]

theorem measurable_toCons {ζ : SpaceTime N → ℝ} (hζ : Measurable ζ) : Measurable (toCons ζ) :=
  hζ.comp (consCLM N).continuous.measurable

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ}

/-- **Fubini for the cylinder measure**, over `Icc 0 T`. -/
theorem lintegral_cyl_eq_slices {G : SpaceTime (n + 1) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z ∂(cylMeasure a b T) = ∫⁻ t in Icc 0 T, ∫⁻ x, G (t, x) ∂(boxMeasure a b) := by
  rw [cylMeasure_eq_volume_prod, lintegral_prod _ hG.aemeasurable]
  exact setLIntegral_congr Ioo_ae_eq_Icc

/-- `∫₀ᵀ ‖F(t,·)‖_{L¹(Ω)} dt = ∫∫ ‖F‖`. -/
theorem lintegral_slice_eLpNorm_one {F : SpaceTime (n + 1) → ℝ} (hF : Measurable F) :
    ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (t, x)) 1 (boxMeasure a b) =
      ∫⁻ z, ‖F z‖ₑ ∂(cylMeasure a b T) := by
  rw [lintegral_cyl_eq_slices hF.enorm]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  exact eLpNorm_one_eq_lintegral_enorm
    (hF.comp measurable_prodMk_left).aestronglyMeasurable

/-- `∫₀ᵀ ‖F(t,·)‖_{L^s(Ω)} dt ≤ T + ∫∫ ‖F‖^s` for `s ≥ 1` (since `y^{1/s} ≤ 1 + y`). -/
theorem lintegral_slice_eLpNorm_le {F : SpaceTime (n + 1) → ℝ} (hF : Measurable F) {s : ℝ}
    (hs : 1 ≤ s) :
    ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (t, x)) (ENNReal.ofReal s) (boxMeasure a b) ≤
      ENNReal.ofReal T + ∫⁻ z, ‖F z‖ₑ ^ s ∂(cylMeasure a b T) := by
  have hs0 : 0 < s := by linarith
  have hpt : ∀ y : ℝ≥0∞, y ^ (1 / s) ≤ 1 + y := by
    intro y
    by_cases hy : y ≤ 1
    · exact (ENNReal.rpow_le_one hy (by positivity)).trans le_self_add
    · have hy := not_le.1 hy
      calc y ^ (1 / s) ≤ y ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le hy.le (by rw [div_le_one hs0]; exact hs)
        _ = y := ENNReal.rpow_one y
        _ ≤ 1 + y := le_add_self
  calc ∫⁻ t in Icc 0 T, eLpNorm (fun x => F (t, x)) (ENNReal.ofReal s) (boxMeasure a b)
      ≤ ∫⁻ t in Icc 0 T, (1 + ∫⁻ x, ‖F (t, x)‖ₑ ^ s ∂(boxMeasure a b)) := by
        refine lintegral_mono fun t => ?_
        have hm : AEStronglyMeasurable (fun x => F (t, x)) (boxMeasure a b) :=
          (hF.comp measurable_prodMk_left).aestronglyMeasurable
        rw [eLpNorm_ofReal_eq hs0 hm]
        exact hpt _
    _ = ENNReal.ofReal T + ∫⁻ z, ‖F z‖ₑ ^ s ∂(cylMeasure a b T) := by
        rw [lintegral_cyl_eq_slices (hF.enorm.pow_const s), lintegral_add_left measurable_const,
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, one_mul]

/-- **The critical-exponent condition for `p = r`**: if `r < N` then `r < N r/(N - r)`. -/
theorem hcrit_self {r : ℝ} (hr : 1 ≤ r) :
    ENNReal.ofReal r < ((n + 1 : ℕ) : ℝ≥0∞) →
      ENNReal.ofReal r <
        ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal r / (((n + 1 : ℕ) : ℝ≥0∞) - ENNReal.ofReal r) := by
  intro h
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by simp only [hN]; positivity
  have hNe : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_natCast _).symm
  rw [hNe] at h ⊢
  have hr0 : 0 < r := by linarith
  have hrN : r < N := (ENNReal.ofReal_lt_ofReal_iff hNpos).1 h
  rw [← ENNReal.ofReal_sub _ hr0.le, ← ENNReal.ofReal_mul hNpos.le,
    ← ENNReal.ofReal_div_of_pos (sub_pos.2 hrN)]
  rw [ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos hNpos hr0) (sub_pos.2 hrN))]
  rw [lt_div_iff₀ (sub_pos.2 hrN)]
  nlinarith

/-- **The pairing at one time converges when the slices converge in `L^{q'}`** (2216-2222): if
`m(t) ∈ L^q`, `V_j ∈ L^{q'}` and `V_j → U` in `L^{q'}`, then `m U` is integrable and
`∫ m V_j → ∫ m U`. -/
theorem pairing_tendsto_of_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    (hq : 1 < q) {mt : α → ℝ} (hm : MemLp mt (ENNReal.ofReal q) μ) {V : ℕ → α → ℝ}
    {U : α → ℝ} (hVb : ∀ k, MemLp (V k) (ENNReal.ofReal (conjExp q)) μ)
    (hUm : AEStronglyMeasurable U μ)
    (h : Tendsto (fun k => eLpNorm (fun x => V k x - U x) (ENNReal.ofReal (conjExp q)) μ) atTop
      (𝓝 0)) :
    Integrable (fun x => mt x * U x) μ ∧
      Tendsto (fun k => ∫ x, mt x * V k x ∂μ) atTop (𝓝 (∫ x, mt x * U x ∂μ)) := by
  set p : ℝ≥0∞ := ENNReal.ofReal (conjExp q) with hp
  have hUp : MemLp U p μ := by
    have hev : ∀ᶠ k in atTop, eLpNorm (fun x => V k x - U x) p μ < ⊤ :=
      h.eventually (gt_mem_nhds ENNReal.zero_lt_top)
    obtain ⟨k, hk⟩ := hev.exists
    have h2 : MemLp (fun x => V k x - U x) p μ := hk
    have := (hVb k).sub h2
    refine this.ae_eq (Eventually.of_forall fun x => ?_)
    simp
  refine ⟨integrable_mul_of_Lq' hq hm hUp, ?_⟩
  have hgm : ∀ k, AEStronglyMeasurable (fun x => V k x - U x) μ := fun k =>
    (hVb k).aestronglyMeasurable.sub hUm
  have hg0 : Tendsto (fun k => ∫ x, mt x * (V k x - U x) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_mul_of_eLpNorm hq hm hgm
      (Eventually.of_forall fun k => (hVb k).sub hUp) h
  have hsum : ∀ k, ∫ x, mt x * V k x ∂μ =
      (∫ x, mt x * U x ∂μ) + ∫ x, mt x * (V k x - U x) ∂μ := by
    intro k
    have h2 : Integrable (fun x => mt x * (V k x - U x)) μ :=
      integrable_mul_of_Lq' hq hm ((hVb k).sub hUp)
    rw [← integral_add (integrable_mul_of_Lq' hq hm hUp) h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mul_sub]; ring
  have := (tendsto_const_nhds (x := ∫ x, mt x * U x ∂μ)).add hg0
  rw [add_zero] at this
  exact this.congr fun k => (hsum k).symm

end Bridge

end GomesRicciardiChallenge
end
