/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Compactness
import Papers.AshrafyanGomes2026.KernelProj
import Papers.AshrafyanGomes2026.NormLemmas
import Papers.AshrafyanGomes2026.RelaxedIdentity

/-!
# Proposition 4.4: coercivity

Lines 944–1033 of `main_lipschitz_final.tex`. The proof follows the paper. If the estimate
`‖u - P₀u‖_{W^{1,1}} ≤ C₀ |TD²u|(Ω)` fails for every `C₀`, normalizing gives `zₙ ∈ W^{1,1}_0(Ω)`
with `‖zₙ‖_{W^{1,1}} = 1`, `P₀zₙ = 0` and `|TD²zₙ|(Ω) → 0`. By equation (4.12) the fields `D^⊥zₙ`
are bounded in `BD(Ω)`, the compact embedding makes `Dzₙ` converge in `L¹`, and Poincaré's
inequality gives convergence in `W^{1,1}` to some `z ∈ W^{1,1}_0` with `TD²z = 0`, `P₀z = 0` and
`‖z‖_{W^{1,1}} = 1`. By Proposition 4.2, `z = 0`, a contradiction. The prescribed-trace estimate
follows by the triangle inequality applied to `u = ψ - ψ_b`.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem hasWeakGrad_smul {u g₁ g₂ : ℝ × ℝ → ℝ} (c : ℝ) (h : HasWeakGrad Ω u g₁ g₂) :
    HasWeakGrad Ω (fun p => c * u p) (fun p => c * g₁ p) (fun p => c * g₂ p) := by
  intro χ hχ
  obtain ⟨a1, a2⟩ := h χ hχ
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, a1, a2]
  constructor <;> ring

/-- `u - P₀u` has an integrable weak gradient when `u ∈ W^{1,1}_0`. -/
theorem exists_weakGrad_sub_kernelProj {u : ℝ × ℝ → ℝ} (hu : MemW110 Ω u) :
    ∃ k₁ k₂, IntegrableOn k₁ Ω ∧ IntegrableOn k₂ Ω ∧
      HasWeakGrad Ω (fun p => u p - kernelProj Ω u p) k₁ k₂ := by
  obtain ⟨hi, k₁, k₂, ik₁, ik₂, φ, hφ, hl⟩ := memW110_sub_kernelProj hu
  exact ⟨k₁, k₂, ik₁, ik₂, Relaxed.MemW110_weakGrad hi ik₁ ik₂ hφ hl⟩

/-- The zero-trace estimate of Proposition 4.4, equation `eq:dense_zero_trace_coercivity`. -/
theorem coercivity_zero_trace (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u, MemW110 Ω u → TD2Variation Ω u < ⊤ → ∀ g₁ g₂,
      IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (fun p => u p - kernelProj Ω u p) g₁ g₂ →
        ∫ p in Ω, (|u p - kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤
          C₀ * (TD2Variation Ω u).toReal := by
  by_contra hcon
  have hviol : ∀ n : ℕ, ∃ u, MemW110 Ω u ∧ TD2Variation Ω u < ⊤ ∧ ∃ g₁ g₂, IntegrableOn g₁ Ω ∧
      IntegrableOn g₂ Ω ∧ HasWeakGrad Ω (fun p => u p - kernelProj Ω u p) g₁ g₂ ∧
      ((n : ℝ) + 1) * (TD2Variation Ω u).toReal <
        w11 Ω (fun p => u p - kernelProj Ω u p) g₁ g₂ := by
    intro n
    by_contra h
    apply hcon
    refine ⟨n + 1, by positivity, fun u hu hT g₁ g₂ i₁ i₂ hg => ?_⟩
    by_contra hlt
    exact h ⟨u, hu, hT, g₁, g₂, i₁, i₂, hg, not_le.1 hlt⟩
  choose u hu hT g₁ g₂ i₁ i₂ hg hv using hviol
  -- the normalized sequence
  set v : ℕ → ℝ × ℝ → ℝ := fun n p => u n p - kernelProj Ω (u n) p with hvdef
  set N : ℕ → ℝ := fun n => w11 Ω (v n) (g₁ n) (g₂ n) with hNdef
  set T : ℕ → ℝ := fun n => (TD2Variation Ω (u n)).toReal with hTdef
  have hT0 : ∀ n, 0 ≤ T n := fun n => ENNReal.toReal_nonneg
  have hNpos : ∀ n, 0 < N n := fun n => by
    have := hv n
    have h1 : 0 ≤ ((n : ℝ) + 1) * T n := by have := hT0 n; positivity
    exact h1.trans_lt this
  have hvi : ∀ n, IntegrableOn (v n) Ω := fun n => (memW110_sub_kernelProj (hu n)).1
  let z : ℕ → ℝ × ℝ → ℝ := fun n p => (N n)⁻¹ * v n p
  have hzW : ∀ n, MemW110 Ω (z n) := fun n => (memW110_sub_kernelProj (hu n)).const_mul _
  have hzi : ∀ n, IntegrableOn (z n) Ω := fun n => (hzW n).1
  have hzw : ∀ n, HasWeakGrad Ω (z n) (fun p => (N n)⁻¹ * g₁ n p) (fun p => (N n)⁻¹ * g₂ n p) :=
    fun n => hasWeakGrad_smul _ (hg n)
  have hzgi₁ : ∀ n, IntegrableOn (fun p => (N n)⁻¹ * g₁ n p) Ω := fun n => (i₁ n).const_mul _
  have hzgi₂ : ∀ n, IntegrableOn (fun p => (N n)⁻¹ * g₂ n p) Ω := fun n => (i₂ n).const_mul _
  have hzn : ∀ n, w11 Ω (z n) (fun p => (N n)⁻¹ * g₁ n p) (fun p => (N n)⁻¹ * g₂ n p) = 1 :=
    fun n => by
      rw [w11_smul (inv_nonneg.2 (hNpos n).le)]
      exact inv_mul_cancel₀ (hNpos n).ne'
  have hzT : ∀ n, TD2Variation Ω (z n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    have e1 : TD2Variation Ω (v n) = TD2Variation Ω (u n) :=
      TD2Variation_congr_pairing (pairing_sub_kernelProj (hu n).1)
    change TD2Variation Ω (fun p => (N n)⁻¹ * v n p) ≤ _
    rw [TD2Variation_mul (inv_pos.2 (hNpos n)), e1,
      ← ENNReal.ofReal_toReal (hT n).ne, ← ENNReal.ofReal_mul (inv_pos.2 (hNpos n)).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hv n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_mul_inv, one_mul, ← div_eq_inv_mul, div_le_iff₀ (hNpos n), ← div_eq_inv_mul,
      le_div_iff₀ hn1]
    nlinarith
  have hz1 : ∀ n, TD2Variation Ω (z n) ≤ 1 := fun n => (hzT n).trans (by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  -- compactness
  obtain ⟨φ, hφ, ψ₀, hconv⟩ := compactness_W11 hΩ hb hL (ψs := z)
    (fun n m => (hzW n).sub (hzW m)) hzi (M := 1) ENNReal.one_lt_top hz1 (C := 1)
    (fun n => ⟨_, _, hzgi₁ n, hzgi₂ n, hzw n, by
      have := integral_sqrt_le_w11 (hzi n) (hzgi₁ n) (hzgi₂ n)
      rwa [hzn n] at this⟩)
  obtain ⟨hψ₀i, hzli, hl1⟩ := Relaxed.tendstoW11_l1 hconv
  -- the limit lies in `W^{1,1}_0`, with `TD²ψ₀ = 0`
  have hzB : ∀ k, z (φ k) ∈ classB Ω (fun _ => 0) := fun k =>
    ⟨(hzW (φ k)).memW11 hΩ, (hzT (φ k)).trans_lt ENNReal.ofReal_lt_top,
      by simpa using hzW (φ k)⟩
  have hE : ∀ k, energyB Ω (z (φ k)) ≤ ENNReal.ofReal (π⁻¹ * (1 / ((φ k : ℝ) + 1))) := fun k => by
    unfold energyB
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (hzT (φ k))
  have hEt : Tendsto (fun k => ENNReal.ofReal (π⁻¹ * (1 / ((φ k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => π⁻¹ * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 (π⁻¹ * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul _
    rw [mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hEz : Tendsto (fun k => energyB Ω (z (φ k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEt (fun _ => zero_le) hE
  obtain ⟨hψ₀B, -, hle⟩ := relaxed_closedness hΩ (ψb := fun _ => 0) (ψs := fun k => z (φ k)) hzB
    hconv ⟨ENNReal.ofReal π⁻¹ * 1, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top,
      fun k => mul_le_mul' le_rfl (hz1 (φ k))⟩
  have hE0 : energyB Ω ψ₀ = 0 := by
    have hlim0 : liminf (fun k => energyB Ω (z (φ k))) atTop = 0 := hEz.liminf_eq
    exact le_antisymm (by simpa [hlim0] using hle) zero_le
  have hvan : TD2VanishesOn Ω ψ₀ := (energyB_eq_zero_iff hψ₀i).1 hE0
  have hψ₀W : MemW110 Ω ψ₀ := by
    have := Relaxed.memW110_of_tendstoW11 hΩ (ψb := fun _ => 0) hconv
      (fun n => by simpa using hzW (φ n))
    simpa using this
  -- `P₀ψ₀ = 0`
  have hP : ∀ n, kernelProj Ω (z n) = fun _ => 0 := fun n => by
    have hidem : kernelProj Ω (v n) = fun _ => 0 := kernelProj_sub_idem (hu n).1
    funext p
    change kernelProj Ω (fun p => (N n)⁻¹ * v n p) p = 0
    rw [kernelProj_mul, hidem]
    simp
  have hP₀ : kernelProj Ω ψ₀ = fun _ => 0 :=
    kernelProj_eq_zero_of_tendsto (z := fun k => z (φ k)) hzli hψ₀i hl1 (fun k => hP (φ k))
  -- Proposition 4.2: `ψ₀ = 0`
  have hz0 : ψ₀ =ᵐ[volume.restrict Ω] 0 :=
    zeroTraceKernel_proj_ae_eq_zero hΩ hb hc hL ⟨hψ₀W, hvan⟩ hP₀
  -- the norms
  obtain ⟨g₁', g₂', h₁, h₂, ⟨-, hh₁, hh₂, hψ₀w⟩, hn, hlim⟩ := hconv
  have hw : Tendsto (fun k => w11 Ω (z (φ k)) (g₁' k) (g₂' k)) atTop (𝓝 (w11 Ω ψ₀ h₁ h₂)) := by
    refine (tendsto_iff_norm_sub_tendsto_zero).2 (squeeze_zero (fun k => norm_nonneg _)
      (fun k => ?_) hlim)
    rw [Real.norm_eq_abs]
    exact abs_w11_sub_le (hn k).1 hψ₀i (hn k).2.1 (hn k).2.2.1 hh₁ hh₂
  have hw1 : ∀ k, w11 Ω (z (φ k)) (g₁' k) (g₂' k) = 1 := fun k => by
    rw [w11_congr hΩ (hn k).2.1 (hn k).2.2.1 (hzgi₁ (φ k)) (hzgi₂ (φ k)) (hn k).2.2.2
      (hzw (φ k)), hzn]
  have hlimit : w11 Ω ψ₀ h₁ h₂ = 1 :=
    tendsto_nhds_unique hw (by simpa only [hw1] using tendsto_const_nhds)
  have hw0 : HasWeakGrad Ω (fun _ => 0) h₁ h₂ := fun χ hχ => by
    obtain ⟨a1, a2⟩ := hψ₀w χ hχ
    have c1 : ∫ p in Ω, ψ₀ p * dx χ p = ∫ p in Ω, (0 : ℝ) * dx χ p :=
      integral_congr_ae (hz0.mono fun p hp => by simp [hp])
    have c2 : ∫ p in Ω, ψ₀ p * dy χ p = ∫ p in Ω, (0 : ℝ) * dy χ p :=
      integral_congr_ae (hz0.mono fun p hp => by simp [hp])
    exact ⟨c1 ▸ a1, c2 ▸ a2⟩
  obtain ⟨e1, e2⟩ := Relaxed.weakGrad_unique hΩ hh₁ hh₂ integrableOn_zero integrableOn_zero hw0
    Relaxed.hasWeakGrad_zero
  have : w11 Ω ψ₀ h₁ h₂ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz0, e1, e2] with p hp h1 h2
    simp [hp, h1, h2]
  rw [this] at hlimit
  exact zero_ne_one hlimit

/-- The prescribed-trace estimate of Proposition 4.4, equation `eq:dense_coercivity`, from the
zero-trace estimate with constant `C₀`. -/
theorem coercivity_lifting (hΩ : IsOpen Ω) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hcoer : ∀ u, MemW110 Ω u → TD2Variation Ω u < ⊤ → ∀ g₁ g₂,
      IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (fun p => u p - kernelProj Ω u p) g₁ g₂ →
        ∫ p in Ω, (|u p - kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤
          C₀ * (TD2Variation Ω u).toReal)
    {ψb : ℝ × ℝ → ℝ} (hψb : MemW11 Ω ψb) (hTD : ∃ g₁ g₂, HasTD2Density Ω ψb g₁ g₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ, MemW11 Ω ψ → TD2Variation Ω ψ < ⊤ →
      MemW110 Ω (fun p => ψ p - ψb p) → ∀ g₁ g₂,
      IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (fun p => ψ p - kernelProj Ω ψ p) g₁ g₂ →
        ∫ p in Ω, (|ψ p - kernelProj Ω ψ p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤
          C * (1 + (TD2Variation Ω ψ).toReal) := by
  have hψbA : ψb ∈ classA Ω ψb := ⟨hψb, hTD, by simpa using memW110_zero (Ω := Ω)⟩
  have hψbT : TD2Variation Ω ψb < ⊤ := (Relaxed.classA_subset_classB hΩ hψbA).2.1
  obtain ⟨m₁, m₂, im₁, im₂, hm⟩ := hψb.2
  have hbW : MemW11 Ω (fun p => ψb p - kernelProj Ω ψb p) := memW11_sub_kernelProj hψb
  obtain ⟨b₁, b₂, ib₁, ib₂, hb⟩ : ∃ b₁ b₂, IntegrableOn b₁ Ω ∧ IntegrableOn b₂ Ω ∧
      HasWeakGrad Ω (fun p => ψb p - kernelProj Ω ψb p) b₁ b₂ := by
    obtain ⟨hi, b₁, b₂, i₁, i₂, h⟩ := hbW
    exact ⟨b₁, b₂, i₁, i₂, h⟩
  set K := w11 Ω (fun p => ψb p - kernelProj Ω ψb p) b₁ b₂ with hK
  set Tb := (TD2Variation Ω ψb).toReal with hTb
  have hTb0 : 0 ≤ Tb := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ K := w11_nonneg _ _ _
  refine ⟨max (K + C₀ * Tb) C₀ + 1, by positivity, fun ψ hψ hψT htr g₁ g₂ i₁ i₂ hg => ?_⟩
  set u : ℝ × ℝ → ℝ := fun p => ψ p - ψb p with hu
  have hui : IntegrableOn u Ω := htr.1
  have hψi : IntegrableOn ψ Ω := hψ.1
  have hψbi : IntegrableOn ψb Ω := hψb.1
  have hTu : TD2Variation Ω u ≤ TD2Variation Ω ψ + TD2Variation Ω ψb :=
    TD2Variation_sub_le hψi hψbi
  have hTu' : TD2Variation Ω u < ⊤ := hTu.trans_lt (ENNReal.add_lt_top.2 ⟨hψT, hψbT⟩)
  obtain ⟨k₁, k₂, ik₁, ik₂, hk⟩ := exists_weakGrad_sub_kernelProj htr
  have h1 := hcoer u htr hTu' k₁ k₂ ik₁ ik₂ hk
  have hTle : (TD2Variation Ω u).toReal ≤ (TD2Variation Ω ψ).toReal + Tb := by
    rw [← ENNReal.toReal_add hψT.ne hψbT.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hψT.ne, hψbT.ne⟩) hTu
  -- the decomposition `ψ - P₀ψ = (u - P₀u) + (ψb - P₀ψb)`
  have hψeq : ψ = fun p => u p + ψb p := by funext p; simp [hu]
  have hP : kernelProj Ω ψ = fun p => kernelProj Ω u p + kernelProj Ω ψb p := by
    have := kernelProj_add hui hψbi
    rwa [← hψeq] at this
  have hfun : (fun p => ψ p - kernelProj Ω ψ p) =
      fun p => (u p - kernelProj Ω u p) + (ψb p - kernelProj Ω ψb p) := by
    funext p
    rw [hP]
    simp only [hu]
    ring
  have hsubi : IntegrableOn (fun p => u p - kernelProj Ω u p) Ω :=
    (memW110_sub_kernelProj htr).1
  have hgw : HasWeakGrad Ω (fun p => ψ p - kernelProj Ω ψ p) (fun p => k₁ p + b₁ p)
      (fun p => k₂ p + b₂ p) := by
    rw [hfun]
    exact Relaxed.hasWeakGrad_add hsubi hbW.1 ik₁ ik₂ ib₁ ib₂ hk hb
  have hnorm := w11_congr hΩ i₁ i₂ (ik₁.add ib₁) (ik₂.add ib₂) hg hgw
  have htri := w11_add_le hsubi hbW.1 ik₁ ik₂ ib₁ ib₂
  have hTψ0 : 0 ≤ (TD2Variation Ω ψ).toReal := ENNReal.toReal_nonneg
  have ha : K + C₀ * Tb ≤ max (K + C₀ * Tb) C₀ := le_max_left _ _
  have hb' : C₀ ≤ max (K + C₀ * Tb) C₀ := le_max_right _ _
  change w11 Ω (fun p => ψ p - kernelProj Ω ψ p) g₁ g₂ ≤ _
  rw [hnorm, hfun]
  have h1' : w11 Ω (fun p => u p - kernelProj Ω u p) k₁ k₂ ≤ C₀ * (TD2Variation Ω u).toReal := h1
  have h2 : C₀ * (TD2Variation Ω u).toReal ≤ C₀ * ((TD2Variation Ω ψ).toReal + Tb) :=
    mul_le_mul_of_nonneg_left hTle hC₀.le
  have h3 := mul_le_mul_of_nonneg_right hb' hTψ0
  calc _ ≤ w11 Ω (fun p => u p - kernelProj Ω u p) k₁ k₂ +
        w11 Ω (fun p => ψb p - kernelProj Ω ψb p) b₁ b₂ := htri
    _ ≤ _ := by nlinarith

end Coerc

open Real MeasureTheory in
/-- **Proposition 4.4** (`prop:dense_coercivity`, line 944). On a bounded connected Lipschitz
domain there is `C₀ > 0` with `‖u - P₀u‖_{W^{1,1}} ≤ C₀ |TD²u|(Ω)` for every `u ∈ W^{1,1}_0(Ω)`
with `TD²u ∈ 𝓜(Ω; ℝ²)`, equation `eq:dense_zero_trace_coercivity`; and, for a fixed `ψ_b` with
`TD²ψ_b ∈ L¹`, there is `C > 0` with `‖ψ - P₀ψ‖_{W^{1,1}} ≤ C (1 + |TD²ψ|(Ω))` whenever
`ψ ∈ W^{1,1}(Ω)`, `TD²ψ ∈ 𝓜(Ω; ℝ²)` and `ψ - ψ_b ∈ W^{1,1}_0(Ω)`, equation
`eq:dense_coercivity`. The norm is `‖u‖_{L¹} + ‖Du‖_{L¹}` with `Du` any weak gradient. -/
theorem coercivity {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u, MemW110 Ω u → TD2Variation Ω u < ⊤ → ∀ g₁ g₂,
      IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
      HasWeakGrad Ω (fun p => u p - kernelProj Ω u p) g₁ g₂ →
        ∫ p in Ω, (|u p - kernelProj Ω u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤
          C₀ * (TD2Variation Ω u).toReal) ∧
    ∀ ψb, MemW11 Ω ψb → (∃ g₁ g₂, HasTD2Density Ω ψb g₁ g₂) →
      ∃ C : ℝ, 0 < C ∧ ∀ ψ, MemW11 Ω ψ → TD2Variation Ω ψ < ⊤ →
        MemW110 Ω (fun p => ψ p - ψb p) → ∀ g₁ g₂,
        IntegrableOn g₁ Ω → IntegrableOn g₂ Ω →
        HasWeakGrad Ω (fun p => ψ p - kernelProj Ω ψ p) g₁ g₂ →
          ∫ p in Ω, (|ψ p - kernelProj Ω ψ p| + √(g₁ p ^ 2 + g₂ p ^ 2)) ≤
            C * (1 + (TD2Variation Ω ψ).toReal) := by
  obtain ⟨C₀, hC₀, h⟩ := Coerc.coercivity_zero_trace hΩ hb hc hL
  exact ⟨⟨C₀, hC₀, h⟩, fun ψb hψb hTD => Coerc.coercivity_lifting hΩ hC₀ h hψb hTD⟩

end CrowdCollision
