/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationCompactEmbedding
import AnalysisBase.BoundedVariation.DeformationOpenSubset
import AnalysisBase.BoundedVariation.DeformationTraceStrict
import AnalysisBase.BoundedVariation.DeformationStructure

/-! # The `L¹` Poincaré–Korn inequality for fields of bounded deformation

On a bounded connected Lipschitz domain, a field of bounded deformation is within a constant
times its total deformation of a rigid displacement in `L¹(Ω)`, and so in the BD norm. The proof
is by contradiction: normalizing a failing sequence gives a sequence bounded in BD, a subsequence
converges in `L¹` (`bd_compact_embedding`), the limit has zero deformation by lower
semicontinuity, so it is rigid (`eq_rigid_of_deformationVariation_eq_zero`), which contradicts
the normalization.

* `AnalysisBase.BoundedVariation.bd_poincare_korn_L1`: the `L¹` inequality.
* `AnalysisBase.BoundedVariation.bd_poincare_korn_bdNorm`: the BD-norm form.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The total deformation is positively homogeneous (one inequality is all we need). -/
theorem pkL1_deformationVariation_smul_le {Ω : Set (E d)} {c : ℝ} (hc : 0 ≤ c)
    (u : E d → E d) :
    deformationVariation Ω (fun x => c • u x) ≤
      ENNReal.ofReal c * deformationVariation Ω u := by
  rw [deformationVariation, deformationVariation, ENNReal.mul_iSup]
  refine iSup_le fun Φ => ?_
  refine le_trans ?_ (le_iSup _ Φ)
  have h : ∫ x in Ω, ∑ i, ∑ j, (c • u x) i * coordDeriv (Φ.val i j) j x =
      c * ∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, ENNReal.ofReal_mul hc]

theorem pkL1_rigid_smul {r : E d → E d} (hr : IsRigidMotion r) (c : ℝ) :
    IsRigidMotion (fun x => c • r x) := by
  obtain ⟨a, B, hB, h⟩ := hr
  refine ⟨c • a, c • B, fun x y => ?_, fun x => ?_⟩
  · simp [inner_smul_left, inner_smul_right, hB x y]
  · simp [h]

theorem pkL1_rigid_add {r s : E d → E d} (hr : IsRigidMotion r) (hs : IsRigidMotion s) :
    IsRigidMotion (fun x => r x + s x) := by
  obtain ⟨a, B, hB, h⟩ := hr
  obtain ⟨a', B', hB', h'⟩ := hs
  refine ⟨a + a', B + B', fun x y => ?_, fun x => ?_⟩
  · simp [inner_add_left, inner_add_right, hB x y, hB' x y]
    ring
  · simp [h, h']
    abel

/-- If no rigid displacement is `L¹`-equal to `u`, the `L¹` distance from `u` to the rigid
displacements is positive (the rigid displacements are closed in `L¹(Ω)`). -/
theorem pkL1_dist_pos {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {u : E d → E d} (hu : Integrable u (volume.restrict Ω))
    (h : ∀ r, IsRigidMotion r → 0 < eLpNorm (u - r) 1 (volume.restrict Ω)) :
    0 < ⨅ r : {r : E d → E d // IsRigidMotion r}, eLpNorm (u - r.1) 1 (volume.restrict Ω) := by
  by_contra hcon
  have h0 : (⨅ r : {r : E d → E d // IsRigidMotion r},
      eLpNorm (u - r.1) 1 (volume.restrict Ω)) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hcon)
  have hex : ∀ n : ℕ, ∃ r : {r : E d → E d // IsRigidMotion r},
      eLpNorm (u - r.1) 1 (volume.restrict Ω) < (n : ℝ≥0∞)⁻¹ := fun n => by
    rw [← iInf_lt_iff, h0]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose r hr using hex
  have hlim : Tendsto (fun n => eLpNorm (fun x => (r n).1 x - u x) 1 (volume.restrict Ω))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun n => bot_le) fun n => ?_
    have := (hr n).le
    rwa [← eLpNorm_sub_comm] at this
  obtain ⟨r0, hr0, hae⟩ := bdKer_ae_rigid_of_tendsto hΩ hb (fun n => (r n).2) hu hlim
  have : eLpNorm (u - r0) 1 (volume.restrict Ω) = 0 := by
    rw [eLpNorm_congr_ae (g := 0)]
    · simp
    · filter_upwards [hae] with x hx
      simp [hx]
  exact (h r0 hr0).ne' this

/-- Scaling by `s⁻¹` multiplies the `L¹` norm by `s⁻¹`. -/
theorem pkL1_eLpNorm_scale {μ : Measure (E d)} {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ⊤)
    (f : E d → E d) :
    eLpNorm ((s.toReal⁻¹) • f) 1 μ = s⁻¹ * eLpNorm f 1 μ := by
  rw [eLpNorm_const_smul]
  congr 1
  have hpos : 0 < s.toReal := ENNReal.toReal_pos hs0 hst
  rw [Real.enorm_eq_ofReal (inv_nonneg.2 hpos.le), ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_toReal hst]

/-- **The `L¹` Poincaré–Korn inequality.** On a bounded connected Lipschitz domain there is
`C` such that every field of bounded deformation is within `C |ε(u)|(Ω)` of a rigid displacement
in `L¹(Ω)`. -/
theorem bd_poincare_korn_L1 {n : ℕ} {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      ∃ r : E (n + 1) → E (n + 1), IsRigidMotion r ∧
        eLpNorm (u - r) 1 (volume.restrict Ω) ≤ C * deformationVariation Ω u := by
  by_contra hcon
  push Not at hcon
  choose u hu hlt using fun k : ℕ => hcon ((k + 1 : ℕ) : ℝ≥0)
  set μ : Measure (E (n + 1)) := volume.restrict Ω with hμ
  have hmeas : MeasurableSet Ω := hΩ.measurableSet
  have hrig0 : IsRigidMotion (0 : E (n + 1) → E (n + 1)) := ⟨0, 0, by simp, by simp⟩
  have hDpos : ∀ k, 0 < ⨅ r : {r : E (n + 1) → E (n + 1) // IsRigidMotion r},
      eLpNorm (u k - r.1) 1 μ := fun k =>
    pkL1_dist_pos hmeas hb (hu k).1 fun r hr => (bot_le).trans_lt (hlt k r hr)
  have hDtop : ∀ k, (⨅ r : {r : E (n + 1) → E (n + 1) // IsRigidMotion r},
      eLpNorm (u k - r.1) 1 μ) < ⊤ := fun k => by
    refine lt_of_le_of_lt (iInf_le _ ⟨0, hrig0⟩) ?_
    simpa using ((memLp_one_iff_integrable.2 (hu k).1).eLpNorm_lt_top)
  set D : ℕ → ℝ≥0∞ := fun k => ⨅ r : {r : E (n + 1) → E (n + 1) // IsRigidMotion r},
    eLpNorm (u k - r.1) 1 μ with hD
  have hex : ∀ k, ∃ r : {r : E (n + 1) → E (n + 1) // IsRigidMotion r},
      eLpNorm (u k - r.1) 1 μ < 2 * D k := fun k => by
    rw [two_mul]
    exact iInf_lt_iff.1 (ENNReal.lt_add_right (hDtop k).ne (hDpos k).ne')
  choose r hr using hex
  set s : ℕ → ℝ≥0∞ := fun k => eLpNorm (u k - (r k).1) 1 μ with hs
  have hs0 : ∀ k, s k ≠ 0 := fun k =>
    ((bot_le).trans_lt (hlt k (r k).1 (r k).2)).ne'
  have hst : ∀ k, s k ≠ ⊤ := fun k =>
    ((hr k).trans (ENNReal.mul_lt_top (by simp) (hDtop k))).ne
  -- the normalized sequence
  set w : ℕ → E (n + 1) → E (n + 1) := fun k => (s k).toReal⁻¹ • (u k - (r k).1) with hw
  have hrint : ∀ k, Integrable (r k).1 μ := fun k =>
    memLp_one_iff_integrable.1 (by
      obtain ⟨a, B, -, h⟩ := (r k).2
      have := bdKer_memLp_affine hmeas hb a B
      rwa [show (r k).1 = fun x => a + B x from funext h])
  have hwint : ∀ k, Integrable (w k) μ := fun k => ((hu k).1.sub (hrint k)).smul _
  have hwnorm : ∀ k, eLpNorm (w k) 1 μ = 1 := fun k => by
    rw [hw]
    simp only
    rw [pkL1_eLpNorm_scale (hs0 k) (hst k)]
    exact ENNReal.inv_mul_cancel (hs0 k) (hst k)
  have hwvar : ∀ k, deformationVariation Ω (w k) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k => by
    have h1 : deformationVariation Ω (w k) ≤
        ENNReal.ofReal ((s k).toReal⁻¹) * deformationVariation Ω (u k - (r k).1) :=
      pkL1_deformationVariation_smul_le (inv_nonneg.2 ENNReal.toReal_nonneg) _
    have h2 : deformationVariation Ω (u k - (r k).1) ≤ deformationVariation Ω (u k) := by
      have := deformationVariation_sub_le (Ω := Ω) (hu k).1 (hrint k)
      rwa [deformationVariation_rigid (r k).2, add_zero] at this
    have hpos : 0 < (s k).toReal := ENNReal.toReal_pos (hs0 k) (hst k)
    have h3 : ENNReal.ofReal ((s k).toReal⁻¹) = (s k)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal (hst k)]
    rw [h3] at h1
    refine h1.trans ((mul_le_mul' le_rfl h2).trans ?_)
    have h4 : ((k + 1 : ℕ) : ℝ≥0∞) * deformationVariation Ω (u k) ≤ s k := by
      have := (hlt k (r k).1 (r k).2).le
      simpa [ENNReal.coe_natCast] using this
    have hK : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hKt : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h5 : deformationVariation Ω (u k) ≤ s k / ((k + 1 : ℕ) : ℝ≥0∞) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hK) (Or.inl hKt), mul_comm]
      exact h4
    calc (s k)⁻¹ * deformationVariation Ω (u k)
        ≤ (s k)⁻¹ * (s k / ((k + 1 : ℕ) : ℝ≥0∞)) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel (hs0 k) (hst k), one_mul]
  have hwBD : ∀ k, MemBD Ω (w k) := fun k =>
    ⟨hwint k, (hwvar k).trans_lt (by simp)⟩
  have hbd : ∀ k, bdNorm Ω (w k) ≤ 2 := fun k => by
    unfold bdNorm
    rw [hwnorm k]
    have h1 : deformationVariation Ω (w k) ≤ 1 := (hwvar k).trans (by
      rw [ENNReal.inv_le_one]
      exact_mod_cast Nat.succ_pos k)
    calc (1 : ℝ≥0∞) + deformationVariation Ω (w k) ≤ 1 + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  obtain ⟨φ, hφ, v, hv, hlim⟩ := bd_compact_embedding hΩ hb hL hwBD (C := 2) (by simp) hbd
  -- the limit has zero deformation
  have hvar0 : Tendsto (fun k => deformationVariation Ω (w (φ k))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp
        ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)) (fun k => bot_le) fun k => ?_
    exact hwvar (φ k)
  have hlsc := deformationVariation_lowerSemicontinuous hΩ (u := fun k => w (φ k))
    (fun k => hwint (φ k)) hv.1 (by simpa [hμ] using hlim)
  rw [hvar0.liminf_eq] at hlsc
  have hv0 : deformationVariation Ω v = 0 := nonpos_iff_eq_zero.1 hlsc
  obtain ⟨r0, hr0, hae⟩ := eq_rigid_of_deformationVariation_eq_zero hΩ hc hv.1 hv0
  -- distance of the normalized fields from `r0`
  have hlow : ∀ k, 1 ≤ 2 * eLpNorm (w k - r0) 1 μ := fun k => by
    set c : ℝ := (s k).toReal⁻¹ with hc'
    have hpos : 0 < (s k).toReal := ENNReal.toReal_pos (hs0 k) (hst k)
    have hrr : IsRigidMotion (fun x => (r k).1 x + c⁻¹ • r0 x) :=
      pkL1_rigid_add (r k).2 (pkL1_rigid_smul hr0 _)
    have heq : w k - r0 = c • (u k - fun x => (r k).1 x + c⁻¹ • r0 x) := by
      funext x
      have hc0 : c ≠ 0 := inv_ne_zero hpos.ne'
      simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_add, smul_smul,
        mul_inv_cancel₀ hc0, one_smul]
      abel
    have hDle : D k ≤ eLpNorm (u k - fun x => (r k).1 x + c⁻¹ • r0 x) 1 μ :=
      iInf_le (fun r : {r : E (n + 1) → E (n + 1) // IsRigidMotion r} =>
        eLpNorm (u k - r.1) 1 μ) ⟨_, hrr⟩
    rw [heq, pkL1_eLpNorm_scale (hs0 k) (hst k)]
    calc (1 : ℝ≥0∞) = (s k)⁻¹ * s k := (ENNReal.inv_mul_cancel (hs0 k) (hst k)).symm
      _ ≤ (s k)⁻¹ * (2 * D k) := by gcongr; exact (hr k).le
      _ = 2 * ((s k)⁻¹ * D k) := by ring
      _ ≤ 2 * ((s k)⁻¹ * eLpNorm (u k - fun x => (r k).1 x + c⁻¹ • r0 x) 1 μ) :=
          by gcongr
  have hto : Tendsto (fun k => eLpNorm (w (φ k) - r0) 1 μ) atTop (𝓝 0) := by
    refine hlim.congr fun k => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae] with x hx
    simp [hx]
  have hev : ∀ᶠ k in atTop, eLpNorm (w (φ k) - r0) 1 μ < 2⁻¹ :=
    (tendsto_order.1 hto).2 _ (by simp)
  obtain ⟨k, hk⟩ := hev.exists
  have h2 := hlow (φ k)
  have h3 : 2 * eLpNorm (w (φ k) - r0) 1 μ < 2 * 2⁻¹ :=
    by gcongr; simp
  rw [ENNReal.mul_inv_cancel (by simp) (by simp)] at h3
  exact absurd h2 (not_le.2 h3)

/-- **The Poincaré–Korn inequality in the BD norm.** -/
theorem bd_poincare_korn_bdNorm {n : ℕ} {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      ∃ r : E (n + 1) → E (n + 1), IsRigidMotion r ∧
        bdNorm Ω (u - r) ≤ C * deformationVariation Ω u := by
  obtain ⟨C, hC⟩ := bd_poincare_korn_L1 hΩ hb hc hL
  refine ⟨C + 1, fun u hu => ?_⟩
  obtain ⟨r, hr, h⟩ := hC u hu
  refine ⟨r, hr, ?_⟩
  have hrint : Integrable r (volume.restrict Ω) := by
    obtain ⟨a, B, -, hr'⟩ := hr
    have := bdKer_memLp_affine hΩ.measurableSet hb a B
    rw [show r = fun x => a + B x from funext hr']
    exact memLp_one_iff_integrable.1 this
  have hvar : deformationVariation Ω (u - r) ≤ deformationVariation Ω u := by
    have := deformationVariation_sub_le (Ω := Ω) hu.1 hrint
    rwa [deformationVariation_rigid hr, add_zero] at this
  unfold bdNorm
  calc eLpNorm (u - r) 1 (volume.restrict Ω) + deformationVariation Ω (u - r)
      ≤ C * deformationVariation Ω u + deformationVariation Ω u := add_le_add h hvar
    _ = ((C + 1 : ℝ≥0) : ℝ≥0∞) * deformationVariation Ω u := by
      push_cast
      ring

end AnalysisBase.BoundedVariation
