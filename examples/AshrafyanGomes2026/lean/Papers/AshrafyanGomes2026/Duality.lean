/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Lp.NormingField
import Papers.AshrafyanGomes2026.DualityDensity
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Proposition 5.7: the dual problem

`main_lipschitz_final.tex`, lines 1786–1941. With `𝒜 = ψ_b + 𝒱₀`, `π inf_𝒜 J` is the distance in
`L¹(Ω; ℝ²)` from a density `g` of `TD²ψ_b` to the subspace of densities `TD²h`, `h ∈ 𝒱₀`
(`exists_dual_field`). The Hahn–Banach theorem and the duality of `L¹` and `L^∞`
(`AnalysisBase.Lp.exists_norming_field`) give a norming field `Z` with `|Z| ≤ 1`, annihilating the
densities of `𝒱₀`, i.e. `Z ∈ 𝒵`. Weak duality (`IsDualField.le_energyA`) bounds `∫ Z · g` by
`π J[ψ]`, and the certificate is the equality case of the pointwise bound `Z · g ≤ |g|`.

The three targets are `dense_duality`, `isMinOn_energyA_iff` and `dualMaximizer_certificate`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter

variable {Ω : Set (ℝ × ℝ)}

/-! ### Dual fields and weak duality -/

theorem dot_le_sqrt {Z₁ Z₂ a b : ℝ} (h : Z₁ ^ 2 + Z₂ ^ 2 ≤ 1) :
    Z₁ * a + Z₂ * b ≤ √(a ^ 2 + b ^ 2) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have h1 : (Z₁ * a + Z₂ * b) ^ 2 ≤ (Z₁ ^ 2 + Z₂ ^ 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (Z₁ * b - Z₂ * a)]
  calc (Z₁ * a + Z₂ * b) ^ 2 ≤ (Z₁ ^ 2 + Z₂ ^ 2) * (a ^ 2 + b ^ 2) := h1
    _ ≤ 1 * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = a ^ 2 + b ^ 2 := one_mul _

variable {Z₁ Z₂ : ℝ × ℝ → ℝ}

theorem IsDualField.integrableOn_mul₁ (hZ : IsDualField Ω Z₁ Z₂) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g Ω) : IntegrableOn (fun p => Z₁ p * g p) Ω :=
  Integrable.bdd_mul hg hZ.1 (c := 1) (by
    filter_upwards [hZ.2.2.1] with p hp
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (Z₂ p)])

theorem IsDualField.integrableOn_mul₂ (hZ : IsDualField Ω Z₁ Z₂) {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g Ω) : IntegrableOn (fun p => Z₂ p * g p) Ω :=
  Integrable.bdd_mul hg hZ.2.1 (c := 1) (by
    filter_upwards [hZ.2.2.1] with p hp
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (Z₁ p)])

theorem IsDualField.integrableOn_dot (hZ : IsDualField Ω Z₁ Z₂) {a b : ℝ × ℝ → ℝ}
    (ha : IntegrableOn a Ω) (hb : IntegrableOn b Ω) :
    IntegrableOn (fun p => Z₁ p * a p + Z₂ p * b p) Ω :=
  (hZ.integrableOn_mul₁ ha).add (hZ.integrableOn_mul₂ hb)

theorem IsDualField.integral_dot_le (hZ : IsDualField Ω Z₁ Z₂) {a b : ℝ × ℝ → ℝ}
    (ha : IntegrableOn a Ω) (hb : IntegrableOn b Ω) :
    ∫ p in Ω, (Z₁ p * a p + Z₂ p * b p) ≤ ∫ p in Ω, √(a p ^ 2 + b p ^ 2) :=
  integral_mono_ae (hZ.integrableOn_dot ha hb)
    (AnalysisBase.Lp.euclL1_integrand_integrable ha hb) (by
    filter_upwards [hZ.2.2.1] with p hp using dot_le_sqrt hp)

/-- The pairing `∫_Ω Z · TD²ψ` of a dual field does not depend on `ψ ∈ 𝒜`, since the difference of
two elements of `𝒜` lies in `𝒱₀`. -/
theorem IsDualField.integral_eq (hZ : IsDualField Ω Z₁ Z₂) {ψb ψ a b a' b' : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) (hψ : ψ ∈ classA Ω ψb) (hg : HasTD2Density Ω ψb a b)
    (hg' : HasTD2Density Ω ψ a' b') :
    ∫ p in Ω, (Z₁ p * a' p + Z₂ p * b' p) = ∫ p in Ω, (Z₁ p * a p + Z₂ p * b p) := by
  have hd := HasTD2Density.sub hψ.1.1 hψb.1.1 hg' hg
  have hmem : (fun p => ψ p - ψb p) ∈ admissibleVariations Ω := ⟨hψ.2.2, _, _, hd⟩
  have h0 : ∫ p in Ω, (Z₁ p * (a' p - a p) + Z₂ p * (b' p - b p)) = 0 :=
    hZ.2.2.2 _ hmem _ _ hd
  have i1 := hZ.integrableOn_dot hg'.1 hg'.2.1
  have i2 := hZ.integrableOn_dot hg.1 hg.2.1
  have e : (fun p => Z₁ p * (a' p - a p) + Z₂ p * (b' p - b p)) =
      fun p => (Z₁ p * a' p + Z₂ p * b' p) - (Z₁ p * a p + Z₂ p * b p) := by
    funext p; ring
  rw [e, integral_sub i1 i2] at h0
  linarith

/-- Weak duality: `∫_Ω Z · TD²ψ_b ≤ π J[ψ]` for every `ψ ∈ 𝒜` and every `Z ∈ 𝒵`. -/
theorem IsDualField.le_energyA (hΩ : IsOpen Ω) (hZ : IsDualField Ω Z₁ Z₂)
    {ψb ψ a b : ℝ × ℝ → ℝ} (hψb : ψb ∈ classA Ω ψb) (hg : HasTD2Density Ω ψb a b)
    (hψ : ψ ∈ classA Ω ψb) :
    ∫ p in Ω, (Z₁ p * a p + Z₂ p * b p) ≤ π * energyA Ω ψ := by
  obtain ⟨a', b', hg'⟩ := hψ.2.1
  rw [← hZ.integral_eq hψb hψ hg hg', energyA_eq hΩ hg', mul_inv_cancel_left₀ pi_ne_zero]
  exact hZ.integral_dot_le hg'.1 hg'.2.1

/-- The equality case of weak duality: if `∫ |g| ≤ ∫ Z · g` then `Z · g = |g|` a.e. -/
theorem IsDualField.ae_dot_eq (hZ : IsDualField Ω Z₁ Z₂) {a b : ℝ × ℝ → ℝ}
    (ha : IntegrableOn a Ω) (hb : IntegrableOn b Ω)
    (h : ∫ p in Ω, √(a p ^ 2 + b p ^ 2) ≤ ∫ p in Ω, (Z₁ p * a p + Z₂ p * b p)) :
    ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * a p + Z₂ p * b p = √(a p ^ 2 + b p ^ 2) := by
  have i1 := hZ.integrableOn_dot ha hb
  have i2 := AnalysisBase.Lp.euclL1_integrand_integrable ha hb
  have hnn : 0 ≤ᵐ[volume.restrict Ω]
      fun p => √(a p ^ 2 + b p ^ 2) - (Z₁ p * a p + Z₂ p * b p) := by
    filter_upwards [hZ.2.2.1] with p hp
    exact sub_nonneg.2 (dot_le_sqrt hp)
  have h0 : ∫ p in Ω, (√(a p ^ 2 + b p ^ 2) - (Z₁ p * a p + Z₂ p * b p)) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_sub i2 i1]
    linarith
  have := (integral_eq_zero_iff_of_nonneg_ae hnn (i2.sub i1)).1 h0
  filter_upwards [this] with p hp
  have : √(a p ^ 2 + b p ^ 2) - (Z₁ p * a p + Z₂ p * b p) = 0 := hp
  linarith

/-! ### The subspace `TD²𝒱₀` of `L¹(Ω; ℝ²)` -/

/-- The linear subspace of `L¹(Ω) × L¹(Ω)` of the densities `TD²h`, `h ∈ 𝒱₀`. -/
def varSubmodule (Ω : Set (ℝ × ℝ)) :
    Submodule ℝ (Lp ℝ 1 (volume.restrict Ω) × Lp ℝ 1 (volume.restrict Ω)) where
  carrier := {s | ∃ h ∈ admissibleVariations Ω, ∃ a b : ℝ × ℝ → ℝ, HasTD2Density Ω h a b ∧
    ((s.1 : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω] a) ∧ ((s.2 : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω] b)}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨memW110_zero, _, _, hasTD2Density_zero⟩, fun _ => 0, fun _ => 0,
      hasTD2Density_zero, ?_, ?_⟩
    · exact Lp.coeFn_zero ℝ 1 _
    · exact Lp.coeFn_zero ℝ 1 _
  add_mem' := by
    rintro s s' ⟨h, hh, a, b, hd, h1, h2⟩ ⟨h', hh', a', b', hd', h1', h2'⟩
    have hdd := HasTD2Density.add hh.1.1 hh'.1.1 hd hd'
    refine ⟨fun p => h p + h' p, ⟨hh.1.add hh'.1, _, _, hdd⟩, fun p => a p + a' p,
      fun p => b p + b' p, hdd, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add s.1 s'.1, h1, h1'] with p e e1 e2
      simp only [Prod.fst_add]
      rw [e, Pi.add_apply, e1, e2]
    · filter_upwards [Lp.coeFn_add s.2 s'.2, h2, h2'] with p e e1 e2
      simp only [Prod.snd_add]
      rw [e, Pi.add_apply, e1, e2]
  smul_mem' := by
    rintro c s ⟨h, hh, a, b, hd, h1, h2⟩
    have hdd := hd.smul c
    refine ⟨fun p => c * h p, ⟨hh.1.const_mul c, _, _, hdd⟩, fun p => c * a p,
      fun p => c * b p, hdd, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c s.1, h1] with p e e1
      simp only [Prod.smul_fst]
      rw [e, Pi.smul_apply, e1, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c s.2, h2] with p e e1
      simp only [Prod.smul_snd]
      rw [e, Pi.smul_apply, e1, smul_eq_mul]

/-! ### The dual field and the approximate minimizers -/

/-- **The norming field** (lines 1786–1941): for `ψ_b ∈ 𝒜` with density `g` there is `Z ∈ 𝒵`
such that `∫_Ω Z · g` is approximated, from above, by `π J[ψ]` for some `ψ ∈ 𝒜`. Together with
weak duality this says `inf_𝒜 π J = ∫_Ω Z · g = max_𝒵 ∫_Ω Z · g`. -/
theorem exists_dual_field (hΩ : IsOpen Ω) {ψb a b : ℝ × ℝ → ℝ} (hψb : ψb ∈ classA Ω ψb)
    (hg : HasTD2Density Ω ψb a b) :
    ∃ Z₁ Z₂, IsDualField Ω Z₁ Z₂ ∧ ∀ ε > 0, ∃ ψ ∈ classA Ω ψb,
      π * energyA Ω ψ ≤ (∫ p in Ω, (Z₁ p * a p + Z₂ p * b p)) + ε := by
  let G : Lp ℝ 1 (volume.restrict Ω) × Lp ℝ 1 (volume.restrict Ω) :=
    (hg.1.toL1 a, hg.2.1.toL1 b)
  obtain ⟨Z₁, Z₂, m1, m2, hbd, hann, happ⟩ :=
    AnalysisBase.Lp.exists_norming_field (varSubmodule Ω) G
  have hG1 : (G.1 : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω] a := hg.1.coeFn_toL1
  have hG2 : (G.2 : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω] b := hg.2.1.coeFn_toL1
  refine ⟨Z₁, Z₂, ⟨m1, m2, hbd, ?_⟩, ?_⟩
  · intro h hh a' b' hd'
    have hs : ((hd'.1.toL1 a', hd'.2.1.toL1 b') :
        Lp ℝ 1 (volume.restrict Ω) × Lp ℝ 1 (volume.restrict Ω)) ∈ varSubmodule Ω :=
      ⟨h, hh, a', b', hd', hd'.1.coeFn_toL1, hd'.2.1.coeFn_toL1⟩
    rw [← hann _ hs]
    refine integral_congr_ae ?_
    filter_upwards [hd'.1.coeFn_toL1, hd'.2.1.coeFn_toL1] with p e1 e2
    simp only [e1, e2]
  · intro ε hε
    obtain ⟨s, hs, hle⟩ := happ ε hε
    obtain ⟨h, hh, a', b', hd', e1, e2⟩ := hs
    have hdd := HasTD2Density.add hψb.1.1 hh.1.1 hg hd'
    have hψ : (fun p => ψb p + h p) ∈ classA Ω ψb :=
      ⟨MemW11.add hψb.1 (hh.1.memW11 hΩ), ⟨_, _, hdd⟩,
        hh.1.congr_ae (Eventually.of_forall fun p => by simp)⟩
    refine ⟨_, hψ, ?_⟩
    have hE : π * energyA Ω (fun p => ψb p + h p) = AnalysisBase.Lp.euclL1 (G + s) := by
      rw [energyA_eq hΩ hdd, mul_inv_cancel_left₀ pi_ne_zero]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add G.1 s.1, Lp.coeFn_add G.2 s.2, hG1, hG2, e1, e2]
        with p c1 c2 g1 g2 f1 f2
      simp only [Prod.fst_add, Prod.snd_add]
      rw [c1, c2, Pi.add_apply, Pi.add_apply, g1, g2, f1, f2]
    have hI : ∫ p in Ω, (Z₁ p * G.1 p + Z₂ p * G.2 p) = ∫ p in Ω, (Z₁ p * a p + Z₂ p * b p) := by
      refine integral_congr_ae ?_
      filter_upwards [hG1, hG2] with p g1 g2
      rw [g1, g2]
    rw [hE, ← hI]
    exact hle

/-! ### Proposition 5.7 -/

/-- **Proposition 5.7** (`prop:dense_duality`, line 1821), the dual problem: for a density
`(g₁, g₂)` of `TD²ψ_b`, the maximum of `∫_Ω Z · TD²ψ_b` over `Z ∈ 𝒵` is attained, and
`inf_𝒜 J = π⁻¹ max_{Z ∈ 𝒵} ∫_Ω Z · TD²ψ_b`. With Theorems 5.4 and 5.6 this is also `min_ℬ 𝒥`. -/
theorem dense_duality {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) {g₁ g₂ : ℝ × ℝ → ℝ} (hg : HasTD2Density Ω ψb g₁ g₂) :
    ∃ Z₁ Z₂, IsDualField Ω Z₁ Z₂ ∧
      (∀ W₁ W₂, IsDualField Ω W₁ W₂ →
        ∫ p in Ω, (W₁ p * g₁ p + W₂ p * g₂ p) ≤ ∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p)) ∧
      ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) =
        ENNReal.ofReal (π⁻¹ * ∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p)) := by
  obtain ⟨Z₁, Z₂, hZ, happ⟩ := exists_dual_field hΩ hψb hg
  refine ⟨Z₁, Z₂, hZ, fun W₁ W₂ hW => ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ψ, hψ, hψle⟩ := happ ε hε
    exact (hW.le_energyA hΩ hψb hg hψ).trans hψle
  · refine le_antisymm ?_ (le_iInf₂ fun ψ hψ => ENNReal.ofReal_le_ofReal ?_)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨ψ, hψ, hψle⟩ := happ (π * ε) (mul_pos pi_pos (NNReal.coe_pos.2 hε))
      refine (iInf₂_le ψ hψ).trans ?_
      calc ENNReal.ofReal (energyA Ω ψ)
          ≤ ENNReal.ofReal (π⁻¹ * (∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p)) + ε) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : energyA Ω ψ ≤ π⁻¹ * ((∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p)) + π * ε) := by
              rw [le_inv_mul_iff₀ pi_pos]
              exact hψle
            refine h1.trans (le_of_eq ?_)
            field_simp
        _ ≤ ENNReal.ofReal (π⁻¹ * ∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p)) +
              ENNReal.ofReal ε := ENNReal.ofReal_add_le
        _ = _ := by rw [ENNReal.ofReal_coe_nnreal]
    · rw [inv_mul_le_iff₀ pi_pos]
      exact hZ.le_energyA hΩ hψb hg hψ

/-- A minimizer's energy is at most the dual value, given approximate minimizers. -/
theorem pi_mul_energyA_le {ψb ψ : ℝ × ℝ → ℝ} {I : ℝ}
    (hmin : ∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ)
    (happ : ∀ ε > 0, ∃ χ ∈ classA Ω ψb, π * energyA Ω χ ≤ I + ε) : π * energyA Ω ψ ≤ I := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨χ, hχ, hχle⟩ := happ ε hε
  exact (mul_le_mul_of_nonneg_left (hmin χ hχ) pi_pos.le).trans hχle

/-- **Proposition 5.7**, the optimality condition `eq:weak_EL_certificate`: `ψ ∈ 𝒜` minimizes `J`
on `𝒜` if and only if some `Z ∈ 𝒵` has `Z · TD²ψ = |TD²ψ|` a.e. in `Ω`, for a density
`(g₁, g₂)` of `TD²ψ`. -/
theorem isMinOn_energyA_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) (hψ : ψ ∈ classA Ω ψb) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg : HasTD2Density Ω ψ g₁ g₂) :
    (∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) ↔
      ∃ Z₁ Z₂, IsDualField Ω Z₁ Z₂ ∧
        ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2) := by
  obtain ⟨gb₁, gb₂, hgb⟩ := hψb.2.1
  constructor
  · intro hmin
    obtain ⟨Z₁, Z₂, hZ, happ⟩ := exists_dual_field hΩ hψb hgb
    have h1 := pi_mul_energyA_le hmin happ
    refine ⟨Z₁, Z₂, hZ, hZ.ae_dot_eq hg.1 hg.2.1 ?_⟩
    rw [hZ.integral_eq hψb hψ hgb hg]
    rw [energyA_eq hΩ hg, mul_inv_cancel_left₀ pi_ne_zero] at h1
    exact h1
  · rintro ⟨Z₁, Z₂, hZ, hae⟩ χ hχ
    have h1 : π * energyA Ω ψ = ∫ p in Ω, (Z₁ p * gb₁ p + Z₂ p * gb₂ p) := by
      rw [energyA_eq hΩ hg, mul_inv_cancel_left₀ pi_ne_zero, ← hZ.integral_eq hψb hψ hgb hg]
      exact (integral_congr_ae hae).symm
    have h2 := hZ.le_energyA hΩ hψb hgb hχ
    rw [← h1] at h2
    exact le_of_mul_le_mul_left h2 pi_pos

/-- **Proposition 5.7**, last sentence: every dual maximizer `Z` satisfies
`Z · TD²ψ = |TD²ψ|` a.e. at every minimizer `ψ` of `J` on `𝒜`. -/
theorem dualMaximizer_certificate {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) {gb₁ gb₂ : ℝ × ℝ → ℝ} (hgb : HasTD2Density Ω ψb gb₁ gb₂)
    {Z₁ Z₂ : ℝ × ℝ → ℝ} (hZ : IsDualField Ω Z₁ Z₂)
    (hmax : ∀ W₁ W₂, IsDualField Ω W₁ W₂ →
      ∫ p in Ω, (W₁ p * gb₁ p + W₂ p * gb₂ p) ≤ ∫ p in Ω, (Z₁ p * gb₁ p + Z₂ p * gb₂ p))
    (hψ : ψ ∈ classA Ω ψb) (hmin : ∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg : HasTD2Density Ω ψ g₁ g₂) :
    ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2) := by
  obtain ⟨W₁, W₂, hW, happ⟩ := exists_dual_field hΩ hψb hgb
  have h1 := pi_mul_energyA_le hmin happ
  refine hZ.ae_dot_eq hg.1 hg.2.1 ?_
  rw [hZ.integral_eq hψb hψ hgb hg]
  rw [energyA_eq hΩ hg, mul_inv_cancel_left₀ pi_ne_zero] at h1
  exact h1.trans (hmax W₁ W₂ hW)

end CrowdCollision
