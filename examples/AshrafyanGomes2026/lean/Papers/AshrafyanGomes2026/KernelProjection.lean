/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Coercivity
import Papers.AshrafyanGomes2026.RecoveryAux
import Papers.AshrafyanGomes2026.RecoveryW11

/-!
# The projection `P₀` is a continuous linear projection, and the normalization on any domain

Two claims of Section 4.3 of `main_lipschitz_final.tex` that concern the projection `P₀` of
equation `eq:dense_kernel_projection` (line 948) on a general domain, not only on a disk.

* `kernelProj_isProjection`: the first assertion of Proposition 4.4 (line 961), "`P₀ : W^{1,1}(Ω) →
  𝒦₀` is a continuous linear projection". `P₀` is linear, takes its values in `𝒦₀`, is the
  identity on `𝒦₀` up to equality a.e., and `‖P₀u‖_{W^{1,1}} ≤ C ‖u‖_{L¹}`.
* `normalization_invariance` and `normalization_energy`: equation (4.16) (line 1045) and its
  consequence for the classes `𝒜` and `ℬ`, with `ψ̂ = ψ - P₀ψ` on any `Ω`, and "when `Ω` is not a
  disk, the normalization is the identity" (line 1051).

The proofs split into the two cases of the definition of `P₀`. Off disks `P₀ = 0`, and
`𝒦₀ = {0}` by Proposition 4.2. On a disk `P₀u` is a multiple of the generator `q₀`, and the
statements follow from those of `Normalization.lean`.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

namespace Coerc

/-- `P₀u ∈ 𝒦₀` for every `u`. -/
theorem kernelProj_mem_zeroTraceKernel (u : ℝ × ℝ → ℝ) : kernelProj Ω u ∈ zeroTraceKernel Ω := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · rw [hP]
    exact zero_mem_zeroTraceKernel
  · rw [hP]
    exact ⟨(memW110_diskGenerator hR).const_mul (diskCoef c R u),
      TD2VanishesOn_smul_diskGenerator c R (diskCoef c R u) _⟩

/-- `P₀` is the identity on `𝒦₀`, up to equality a.e. -/
theorem kernelProj_ae_eq_of_mem (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) {q : ℝ × ℝ → ℝ}
    (hq : q ∈ zeroTraceKernel Ω) : kernelProj Ω q =ᵐ[volume.restrict Ω] q := by
  rcases kernelProj_cases Ω with ⟨hnd, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · have h0 := zeroTraceKernel_ae_eq_zero hΩ hb hc
      (frontier_subset_closure_interior_compl hΩ hL) (fun c R hR h => hnd ⟨c, R, hR, h⟩) hq
    filter_upwards [h0] with p hp
    rw [hP, hp]
    rfl
  · obtain ⟨t, ht⟩ := (mem_zeroTraceKernel_euclDisk_iff c hR q).1 hq
    have hN := integral_diskGenerator_sq_pos (c := c) hR
    have hint : ∫ x in euclDisk c R, q x * diskGenerator c R x =
        t * ∫ x in euclDisk c R, diskGenerator c R x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ht] with p hp
      rw [hp]
      ring
    have hcoef : diskCoef c R q = t := by
      unfold diskCoef
      rw [hint, mul_div_assoc, div_self hN.ne', mul_one]
    filter_upwards [ht] with p hp
    rw [hP, diskProj_eq, hcoef, hp]

/-- The length of the gradient of `q₀` is at most `R` on the disk. -/
theorem sqrt_grad_diskGenerator_le {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) {p : ℝ × ℝ}
    (hp : p ∈ euclDisk c R) :
    √(dx (diskGenerator c R) p ^ 2 + dy (diskGenerator c R) p ^ 2) ≤ R := by
  obtain ⟨h2, h1⟩ := perpGrad_diskGenerator c R p
  have h1' : dx (diskGenerator c R) p = p.1 - c.1 := by linarith
  rw [h1', h2]
  simp only [euclDisk, mem_ofPred_eq] at hp
  calc √((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) ≤ √(R ^ 2) := Real.sqrt_le_sqrt hp.le
    _ = R := Real.sqrt_sq hR.le

/-- The bound `|∫ u q₀ / ∫ q₀²| ≤ (R²/2) ‖u‖_{L¹} / ∫ q₀²` for the coefficient of `P₀u`. -/
theorem abs_diskCoef_le {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) {u : ℝ × ℝ → ℝ}
    (hu : IntegrableOn u (euclDisk c R)) :
    |diskCoef c R u| ≤
      R ^ 2 / 2 / (∫ x in euclDisk c R, diskGenerator c R x ^ 2) *
        ∫ x in euclDisk c R, |u x| := by
  have hN := integral_diskGenerator_sq_pos (c := c) hR
  have hm : MeasurableSet (euclDisk c R) := (isOpen_euclDisk c R).measurableSet
  have h1 : |∫ x in euclDisk c R, u x * diskGenerator c R x| ≤
      R ^ 2 / 2 * ∫ x in euclDisk c R, |u x| := by
    calc |∫ x in euclDisk c R, u x * diskGenerator c R x|
        ≤ ∫ x in euclDisk c R, |u x * diskGenerator c R x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in euclDisk c R, R ^ 2 / 2 * |u x| := by
          refine setIntegral_mono_on (integrableOn_mul_diskGenerator hR hu).abs
            (hu.abs.const_mul _) hm fun x hx => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_diskGenerator_le hx) (abs_nonneg _)
      _ = R ^ 2 / 2 * ∫ x in euclDisk c R, |u x| := integral_const_mul _ _
  unfold diskCoef
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∫ x in euclDisk c R, u x * diskGenerator c R x|
      ≤ R ^ 2 / 2 * ∫ x in euclDisk c R, |u x| := h1
    _ = _ := by field_simp

/-- Continuity of `P₀`: `‖P₀u‖_{W^{1,1}} ≤ C ‖u‖_{L¹}`, with any integrable weak gradient of
`P₀u`. -/
theorem kernelProj_bound (hΩ : IsOpen Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, IntegrableOn u Ω → ∀ g₁ g₂, IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (kernelProj Ω u) g₁ g₂ →
        ∫ p in Ω, (|kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤ C * ∫ p in Ω, |u p| := by
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, rfl, hP⟩
  · refine ⟨1, one_pos, fun u _ g₁ g₂ hg₁ hg₂ hg => ?_⟩
    rw [hP] at hg
    obtain ⟨e1, e2⟩ := Relaxed.weakGrad_unique hΩ hg₁ hg₂ integrableOn_zero integrableOn_zero hg
      Relaxed.hasWeakGrad_zero
    have h0 : ∫ p in Ω, (|kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) = 0 := by
      rw [← integral_zero (ℝ × ℝ) ℝ (μ := volume.restrict Ω)]
      refine integral_congr_ae ?_
      filter_upwards [e1, e2] with p h1 h2
      rw [hP, h1, h2]
      simp
    rw [h0, one_mul]
    exact integral_nonneg fun _ => abs_nonneg _
  · set D := euclDisk c R with hD
    have hDo : IsOpen D := isOpen_euclDisk c R
    have hm : MeasurableSet D := hDo.measurableSet
    have hN := integral_diskGenerator_sq_pos (c := c) hR
    set K : ℝ := R ^ 2 / 2 / (∫ x in D, diskGenerator c R x ^ 2) with hK
    have hKpos : 0 < K := div_pos (by positivity) hN
    set V : ℝ := ∫ _ in D, (R ^ 2 / 2 + R) with hV
    have hfin : volume D < ⊤ := (isBounded_euclDisk hR).measure_lt_top
    have hVnn : 0 ≤ V := integral_nonneg fun _ => by positivity
    have hci : IntegrableOn (fun _ : ℝ × ℝ => (R ^ 2 / 2 + R)) D :=
      integrableOn_const hfin.ne
    refine ⟨K * V + 1, by positivity, fun u hu g₁ g₂ hg₁ hg₂ hg => ?_⟩
    set a := diskCoef c R u with ha
    have ha_le : |a| ≤ K * ∫ x in D, |u x| := abs_diskCoef_le hR hu
    have hun : 0 ≤ ∫ x in D, |u x| := integral_nonneg fun _ => abs_nonneg _
    -- the weak gradient of `P₀u = a q₀` is `a ∇q₀`
    have hsm : ContDiff ℝ ∞ (diskGenerator c R) := contDiff_diskGenerator c R
    have hgq : HasWeakGrad D (fun p => a * diskGenerator c R p)
        (fun p => a * dx (diskGenerator c R) p) (fun p => a * dy (diskGenerator c R) p) :=
      hasWeakGrad_smul a (Relaxed.hasWeakGrad_smooth hsm)
    have hPe : kernelProj D u = fun p => a * diskGenerator c R p := by
      rw [hP]
      rfl
    rw [hPe] at hg
    have hdxc : Continuous (dx (diskGenerator c R)) := by
      have : dx (diskGenerator c R) = fun p => p.1 - c.1 := by
        funext p
        linarith [(perpGrad_diskGenerator c R p).2]
      rw [this]
      fun_prop
    have hdyc : Continuous (dy (diskGenerator c R)) := by
      have : dy (diskGenerator c R) = fun p => p.2 - c.2 := by
        funext p
        exact (perpGrad_diskGenerator c R p).1
      rw [this]
      fun_prop
    have hi1 : IntegrableOn (fun p => a * dx (diskGenerator c R) p) D :=
      (integrableOn_of_continuous (isBounded_euclDisk hR) hdxc).const_mul a
    have hi2 : IntegrableOn (fun p => a * dy (diskGenerator c R) p) D :=
      (integrableOn_of_continuous (isBounded_euclDisk hR) hdyc).const_mul a
    obtain ⟨e1, e2⟩ := Relaxed.weakGrad_unique hDo hg₁ hg₂ hi1 hi2 hg hgq
    have hae : ∀ᵐ p ∂volume.restrict D,
        |kernelProj D u p| + √(g₁ p ^ 2 + g₂ p ^ 2) ≤ |a| * (R ^ 2 / 2 + R) := by
      filter_upwards [e1, e2, ae_restrict_mem hm] with p h1 h2 hp
      rw [hPe, h1, h2]
      have hs : √((a * dx (diskGenerator c R) p) ^ 2 + (a * dy (diskGenerator c R) p) ^ 2) =
          |a| * √(dx (diskGenerator c R) p ^ 2 + dy (diskGenerator c R) p ^ 2) := by
        rw [← Real.sqrt_sq (abs_nonneg a), ← Real.sqrt_mul (sq_nonneg _), sq_abs]
        congr 1
        ring
      rw [hs, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_diskGenerator_le hp) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (sqrt_grad_diskGenerator_le hR hp) (abs_nonneg _))
    have hint : IntegrableOn (fun p => |kernelProj D u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) D := by
      refine Integrable.mono' (hci.const_mul |a|) ?_ ?_
      · rw [hPe]
        refine ((hsm.continuous.aestronglyMeasurable.const_mul a).norm).add ?_
        exact Real.continuous_sqrt.comp_aestronglyMeasurable
          ((hg₁.aestronglyMeasurable.pow 2).add (hg₂.aestronglyMeasurable.pow 2))
      · filter_upwards [hae] with p hp
        rw [Real.norm_of_nonneg (by positivity)]
        exact hp
    calc ∫ p in D, (|kernelProj D u p| + √(g₁ p ^ 2 + g₂ p ^ 2))
        ≤ ∫ _ in D, |a| * (R ^ 2 / 2 + R) := integral_mono_ae hint (hci.const_mul |a|) hae
      _ = |a| * V := integral_const_mul _ _
      _ ≤ (K * ∫ x in D, |u x|) * V := mul_le_mul_of_nonneg_right ha_le hVnn
      _ ≤ (K * V + 1) * ∫ x in D, |u x| := by nlinarith

end Coerc

open Coerc

/-- **Proposition 4.4**, the first assertion (`prop:dense_coercivity`, line 961): on a bounded
connected Lipschitz domain, `P₀ : W^{1,1}(Ω) → 𝒦₀` is a continuous linear projection. `P₀` is
linear on `L¹(Ω)`, takes its values in `𝒦₀`, is the identity on `𝒦₀` up to equality a.e., and
`‖P₀u‖_{W^{1,1}} ≤ C ‖u‖_{L¹}`, where the norm is `‖v‖_{L¹} + ‖Dv‖_{L¹}` with `Dv` any integrable
weak gradient. -/
theorem kernelProj_isProjection {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    (∀ u v, IntegrableOn u Ω → IntegrableOn v Ω → ∀ a b : ℝ,
      kernelProj Ω (fun p => a * u p + b * v p) =
        fun p => a * kernelProj Ω u p + b * kernelProj Ω v p) ∧
    (∀ u, kernelProj Ω u ∈ zeroTraceKernel Ω) ∧
    (∀ q ∈ zeroTraceKernel Ω, kernelProj Ω q =ᵐ[volume.restrict Ω] q) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ u, IntegrableOn u Ω → ∀ g₁ g₂, IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (kernelProj Ω u) g₁ g₂ →
        ∫ p in Ω, (|kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤ C * ∫ p in Ω, |u p| := by
  refine ⟨fun u v hu hv a b => ?_, kernelProj_mem_zeroTraceKernel,
    fun q hq => kernelProj_ae_eq_of_mem hΩ hb hc hL hq, kernelProj_bound hΩ⟩
  rw [kernelProj_add (hu.const_mul a) (hv.const_mul b), kernelProj_mul, kernelProj_mul]

/-- **Equation (4.16)** (`eq:dense_normalization_invariance`, line 1045) on any `Ω`: if
`ψ ∈ W^{1,1}` and `ψ - ψ_b ∈ W^{1,1}_0`, then `ψ̂ = ψ - P₀ψ` has `ψ̂ - ψ_b ∈ W^{1,1}_0`,
`TD²ψ̂ = TD²ψ` and `P₀ψ̂ = 0`; and when `Ω` is not a disk the normalization is the identity
(line 1051). -/
theorem normalization_invariance {Ω : Set (ℝ × ℝ)} {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 Ω ψ) (htr : MemW110 Ω (fun p => ψ p - ψb p)) :
    MemW110 Ω (fun p => (ψ p - kernelProj Ω ψ p) - ψb p) ∧
    (∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω (fun p => ψ p - kernelProj Ω ψ p) Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂) ∧
    kernelProj Ω (fun p => ψ p - kernelProj Ω ψ p) = 0 ∧
    ((∀ c R, 0 < R → Ω ≠ euclDisk c R) → (fun p => ψ p - kernelProj Ω ψ p) = ψ) := by
  refine ⟨memW110_sub_kernelProj_lift htr, pairing_sub_kernelProj hψ.1,
    kernelProj_sub_idem hψ.1, fun hnd => ?_⟩
  rcases kernelProj_cases Ω with ⟨_, hP⟩ | ⟨c, R, hR, h, _⟩
  · funext p
    rw [hP]
    simp
  · exact absurd h (hnd c R hR)

/-- **Equation (4.16)**, the consequence (line 1049), on any open `Ω`: `ψ ∈ 𝒜` gives `ψ̂ ∈ 𝒜` and
`J[ψ̂] = J[ψ]`; likewise `ψ ∈ ℬ` gives `ψ̂ ∈ ℬ` and `𝒥[ψ̂] = 𝒥[ψ]`. -/
theorem normalization_energy {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ} :
    (ψ ∈ classA Ω ψb →
      (fun p => ψ p - kernelProj Ω ψ p) ∈ classA Ω ψb ∧
      energyA Ω (fun p => ψ p - kernelProj Ω ψ p) = energyA Ω ψ) ∧
    (ψ ∈ classB Ω ψb →
      (fun p => ψ p - kernelProj Ω ψ p) ∈ classB Ω ψb ∧
      energyB Ω (fun p => ψ p - kernelProj Ω ψ p) = energyB Ω ψ) := by
  constructor
  · rintro ⟨hW, hd, htr⟩
    refine ⟨⟨memW11_sub_kernelProj hW, ?_, memW110_sub_kernelProj_lift htr⟩,
      energyA_congr_pairing hΩ (pairing_sub_kernelProj hW.1) hd⟩
    obtain ⟨g₁, g₂, hg⟩ := hd
    exact ⟨g₁, g₂, hasTD2Density_congr_pairing (pairing_sub_kernelProj hW.1) hg⟩
  · rintro ⟨hW, hv, htr⟩
    have hv' : TD2Variation Ω (fun p => ψ p - kernelProj Ω ψ p) = TD2Variation Ω ψ :=
      TD2Variation_congr_pairing (pairing_sub_kernelProj hW.1)
    refine ⟨⟨memW11_sub_kernelProj hW, by rw [hv']; exact hv, memW110_sub_kernelProj_lift htr⟩, ?_⟩
    simp only [energyB, hv']

end CrowdCollision
