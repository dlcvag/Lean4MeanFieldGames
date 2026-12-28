/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.KernelGeometry
import Papers.AshrafyanGomes2026.ZeroEnergy
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Section 4.3: the normalization on a disk

Example 4.3, equation (4.16) and Remark 4.5 of `main_lipschitz_final.tex` (lines 900–1076).
On the disk `Ω = B_R(c)` the projection is `P₀ψ = (∫ ψ q₀ / ∫ q₀²) q₀`. Adding a multiple of
`q₀` changes neither the class membership nor `TD²`, since `q₀ ∈ 𝒦₀`; subtracting `P₀ψ` is the
normalization with `∫ ψ̂ q₀ = 0`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

/-! ### Sums of test functions and of `W^{1,1}_0` functions -/

section Sums

variable {Ω : Set (ℝ × ℝ)}

theorem IsTestFn.add {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) :
    IsTestFn Ω (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  refine (closure_minimal (fun x hx => ?_)
    ((isClosed_tsupport f).union (isClosed_tsupport g))).trans (union_subset hf.2.2 hg.2.2)
  by_contra h
  simp only [mem_union, not_or] at h
  apply hx
  simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]

theorem dx_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ × ℝ) : dx (fun q => f q + g q) p = dx f p + dx g p := by
  simp [dx, fderiv_fun_add (hf p) (hg p)]

theorem dy_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ × ℝ) : dy (fun q => f q + g q) p = dy f p + dy g p := by
  simp [dy, fderiv_fun_add (hf p) (hg p)]

theorem IsTestFn.integrableOn {φ : ℝ × ℝ → ℝ} (h : IsTestFn Ω φ) : IntegrableOn φ Ω :=
  (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

theorem integrable_W110_integrand {φ u g₁ g₂ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ)
    (hu : IntegrableOn u Ω) (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω) :
    Integrable (fun p => |φ p - u p| + |dx φ p - g₁ p| + |dy φ p - g₂ p|)
      (volume.restrict Ω) :=
  (((hφ.integrableOn.sub hu).abs).add (((isTestFn_dx hφ).integrableOn.sub h₁).abs)).add
    (((isTestFn_dy hφ).integrableOn.sub h₂).abs)

theorem MemW110.add {u v : ℝ × ℝ → ℝ} (hu : MemW110 Ω u) (hv : MemW110 Ω v) :
    MemW110 Ω (fun p => u p + v p) := by
  obtain ⟨hui, g₁, g₂, h₁, h₂, φ, hφ, hl⟩ := hu
  obtain ⟨hvi, k₁, k₂, k₁i, k₂i, χ, hχ, hl'⟩ := hv
  refine ⟨hui.add hvi, fun p => g₁ p + k₁ p, fun p => g₂ p + k₂ p, h₁.add k₁i,
    h₂.add k₂i, fun n p => φ n p + χ n p, fun n => (hφ n).add (hχ n), ?_⟩
  refine squeeze_zero (g := fun n => (∫ p in Ω, (|φ n p - u p| + |dx (φ n) p - g₁ p| +
      |dy (φ n) p - g₂ p|)) + ∫ p in Ω, (|χ n p - v p| + |dx (χ n) p - k₁ p| +
      |dy (χ n) p - k₂ p|)) (fun n => integral_nonneg fun p => by positivity) (fun n => ?_)
    (by simpa using hl.add hl')
  have i1 := integrable_W110_integrand (hφ n) hui h₁ h₂
  have i2 := integrable_W110_integrand (hχ n) hvi k₁i k₂i
  rw [← integral_add i1 i2]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) (i1.add i2)
    (ae_of_all _ fun p => ?_)
  have d1 : Differentiable ℝ (φ n) := (hφ n).1.differentiable (by simp)
  have d2 : Differentiable ℝ (χ n) := (hχ n).1.differentiable (by simp)
  show |φ n p + χ n p - (u p + v p)| + |dx (fun q => φ n q + χ n q) p - (g₁ p + k₁ p)| +
    |dy (fun q => φ n q + χ n q) p - (g₂ p + k₂ p)| ≤ _
  rw [dx_add d1 d2, dy_add d1 d2]
  have a1 := abs_add_le (φ n p - u p) (χ n p - v p)
  have a2 := abs_add_le (dx (φ n) p - g₁ p) (dx (χ n) p - k₁ p)
  have a3 := abs_add_le (dy (φ n) p - g₂ p) (dy (χ n) p - k₂ p)
  have e1 : φ n p + χ n p - (u p + v p) = (φ n p - u p) + (χ n p - v p) := by ring
  have e2 : dx (φ n) p + dx (χ n) p - (g₁ p + k₁ p) =
      (dx (φ n) p - g₁ p) + (dx (χ n) p - k₁ p) := by ring
  have e3 : dy (φ n) p + dy (χ n) p - (g₂ p + k₂ p) =
      (dy (φ n) p - g₂ p) + (dy (χ n) p - k₂ p) := by ring
  rw [e1, e2, e3]
  simp only [Pi.add_apply]
  linarith

theorem MemW110.sub {u v : ℝ × ℝ → ℝ} (hu : MemW110 Ω u) (hv : MemW110 Ω v) :
    MemW110 Ω (fun p => u p - v p) :=
  (hu.add (hv.const_mul (-1))).congr_ae (Eventually.of_forall fun p => by simp only; ring)

end Sums

/-! ### The pairing, the density and the variation depend only on the pairing -/

section Pairing

variable {Ω : Set (ℝ × ℝ)} {ψ ψ' : ℝ × ℝ → ℝ}

theorem TD2Pairing_add_of_vanishes {k Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (hk : IntegrableOn k Ω) (hT : TD2VanishesOn Ω k) (h1 : IsTestFn Ω Φ₁)
    (h2 : IsTestFn Ω Φ₂) :
    TD2Pairing Ω (fun p => ψ p + k p) Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂ := by
  have hk0 := (TD2VanishesOn_iff hk).mp hT Φ₁ Φ₂ h1 h2
  rw [TD2Pairing_eq hk h1 h2] at hk0
  have t1 := isTestFn_dx (isTestFn_dy h1)
  have t2 := (isTestFn_dx (isTestFn_dx h2)).sub (isTestFn_dy (isTestFn_dy h2))
  rw [TD2Pairing_eq (ψ := fun p => ψ p + k p) (hψ.add hk) h1 h2, TD2Pairing_eq hψ h1 h2]
  simp only [add_mul]
  rw [integral_add (t1.integrableOn_mul hψ) (t1.integrableOn_mul hk),
    integral_add (t2.integrableOn_mul hψ) (t2.integrableOn_mul hk)]
  linarith

theorem hasTD2Density_congr_pairing
    (h : ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω ψ' Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg : HasTD2Density Ω ψ g₁ g₂) : HasTD2Density Ω ψ' g₁ g₂ :=
  ⟨hg.1, hg.2.1, fun Φ₁ Φ₂ h1 h2 =>
    (h Φ₁ Φ₂ h1 h2).trans (hg.2.2 Φ₁ Φ₂ h1 h2)⟩

theorem energyA_congr_pairing (hΩ : IsOpen Ω)
    (h : ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω ψ' Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂)
    (hd : ∃ g₁ g₂, HasTD2Density Ω ψ g₁ g₂) : energyA Ω ψ' = energyA Ω ψ := by
  have hex : ∃ g : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), HasTD2Density Ω ψ g.1 g.2 := by
    obtain ⟨g₁, g₂, hg⟩ := hd
    exact ⟨(g₁, g₂), hg⟩
  have hex' : ∃ g : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), HasTD2Density Ω ψ' g.1 g.2 := by
    obtain ⟨g, hg⟩ := hex
    exact ⟨g, hasTD2Density_congr_pairing h hg⟩
  unfold energyA
  rw [dif_pos hex, dif_pos hex']
  obtain ⟨a1, a2, ha⟩ : HasTD2Density Ω ψ (Classical.choose hex).1 (Classical.choose hex).2 :=
    Classical.choose_spec hex
  obtain ⟨b1, b2, hb⟩ : HasTD2Density Ω ψ' (Classical.choose hex').1
      (Classical.choose hex').2 := Classical.choose_spec hex'
  set g := Classical.choose hex
  set g' := Classical.choose hex'
  have key : ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      ∫ p in Ω, (g'.1 p * Φ₁ p + g'.2 p * Φ₂ p) =
        ∫ p in Ω, (g.1 p * Φ₁ p + g.2 p * Φ₂ p) :=
    fun Φ₁ Φ₂ h1 h2 => by
      rw [← hb Φ₁ Φ₂ h1 h2, ← ha Φ₁ Φ₂ h1 h2]; exact h Φ₁ Φ₂ h1 h2
  have e1 := ae_eq_zero_of_test hΩ (b1.sub a1) fun Φ hΦ => by
    have := key Φ (fun _ => 0) hΦ isTestFn_zero
    simp only [mul_zero, add_zero] at this
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (hΦ.integrableOn_mul b1) (hΦ.integrableOn_mul a1), this, sub_self]
  have e2 := ae_eq_zero_of_test hΩ (b2.sub a2) fun Φ hΦ => by
    have := key (fun _ => 0) Φ isTestFn_zero hΦ
    simp only [mul_zero, zero_add] at this
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (hΦ.integrableOn_mul b2) (hΦ.integrableOn_mul a2), this, sub_self]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [e1, e2] with p h1 h2
  simp only [Pi.sub_apply, sub_eq_zero] at h1 h2
  rw [h1, h2]

theorem TD2Variation_congr_pairing
    (h : ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω ψ' Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂) :
    TD2Variation Ω ψ' = TD2Variation Ω ψ := by
  unfold TD2Variation
  refine iSup_congr fun Φ₁ => iSup_congr fun Φ₂ => iSup_congr fun h1 => iSup_congr fun h2 =>
    iSup_congr fun _ => ?_
  rw [h Φ₁ Φ₂ h1 h2]

end Pairing

/-! ### The disk generator -/

section Disk

variable {c : ℝ × ℝ} {R : ℝ}

theorem diskGenerator_eq_kernelPoly (c : ℝ × ℝ) (R : ℝ) :
    diskGenerator c R = kernelPoly 1 (-c.1) (-c.2) ((c.1 ^ 2 + c.2 ^ 2 - R ^ 2) / 2) := by
  funext p
  simp only [diskGenerator, kernelPoly]
  ring

theorem integrableOn_diskGenerator (hR : 0 < R) :
    IntegrableOn (diskGenerator c R) (euclDisk c R) :=
  integrableOn_of_continuous (isBounded_euclDisk hR) (contDiff_diskGenerator c R).continuous

theorem abs_diskGenerator_le {p : ℝ × ℝ} (hp : p ∈ euclDisk c R) :
    |diskGenerator c R p| ≤ R ^ 2 / 2 := by
  simp only [diskGenerator, euclDisk, mem_setOf_eq] at hp ⊢
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg (p.2 - c.2)]

theorem integrableOn_mul_diskGenerator (hR : 0 < R) {u : ℝ × ℝ → ℝ}
    (hu : IntegrableOn u (euclDisk c R)) :
    IntegrableOn (fun p => u p * diskGenerator c R p) (euclDisk c R) :=
  hu.mul_bdd (contDiff_diskGenerator c R).continuous.aestronglyMeasurable
    (ae_restrict_of_forall_mem (isOpen_euclDisk c R).measurableSet fun p hp => by
      rw [Real.norm_eq_abs]; exact abs_diskGenerator_le hp)

theorem integral_pos_of_pos_on (hR : 0 < R) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (euclDisk c R)) (h0 : ∀ p ∈ euclDisk c R, 0 < f p) :
    0 < ∫ x in euclDisk c R, f x := by
  refine (integral_pos_iff_support_of_nonneg_ae ?_ hf).mpr ?_
  · filter_upwards [ae_restrict_mem (isOpen_euclDisk c R).measurableSet] with p hp using
      (h0 p hp).le
  · calc 0 < volume (euclDisk c R) :=
          (isOpen_euclDisk c R).measure_pos volume ⟨c, center_mem_euclDisk hR⟩
      _ = volume.restrict (euclDisk c R) (euclDisk c R) := (Measure.restrict_apply_self _ _).symm
      _ ≤ _ := measure_mono fun p hp => (h0 p hp).ne'

theorem diskGenerator_sq_pos (hR : 0 < R) {p : ℝ × ℝ} (hp : p ∈ euclDisk c R) :
    0 < diskGenerator c R p ^ 2 := by
  have := diskGenerator_neg_iff.mpr hp
  nlinarith

theorem integral_diskGenerator_sq_pos (hR : 0 < R) :
    0 < ∫ x in euclDisk c R, diskGenerator c R x ^ 2 :=
  integral_pos_of_pos_on hR (integrableOn_of_continuous (isBounded_euclDisk hR)
    ((contDiff_diskGenerator c R).continuous.pow 2)) fun _ hp => diskGenerator_sq_pos hR hp

theorem integral_abs_diskGenerator_pos (hR : 0 < R) :
    0 < ∫ x in euclDisk c R, |diskGenerator c R x| :=
  integral_pos_of_pos_on hR (integrableOn_diskGenerator hR).abs fun _ hp =>
    abs_pos.mpr (diskGenerator_neg_iff.mpr hp).ne

theorem TD2VanishesOn_smul_diskGenerator (c : ℝ × ℝ) (R t : ℝ) (Ω : Set (ℝ × ℝ)) :
    TD2VanishesOn Ω (fun p => t * diskGenerator c R p) := by
  have e : (fun p => t * diskGenerator c R p) =
      kernelPoly t (-t * c.1) (-t * c.2) (t * ((c.1 ^ 2 + c.2 ^ 2 - R ^ 2) / 2)) := by
    funext p
    simp only [diskGenerator, kernelPoly]
    ring
  rw [e]
  exact TD2VanishesOn_kernelPoly _ _ _ _ _

/-- The coefficient `∫_Ω u q₀ / ∫_Ω q₀²` of the projection `P₀u`. -/
def diskCoef (c : ℝ × ℝ) (R : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in euclDisk c R, u x * diskGenerator c R x) /
    (∫ x in euclDisk c R, diskGenerator c R x ^ 2)

theorem diskProj_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    diskProj c R u p = diskCoef c R u * diskGenerator c R p := rfl

theorem sub_diskProj_eq (u : ℝ × ℝ → ℝ) :
    (fun p => u p - diskProj c R u p) =
      fun p => u p + (-diskCoef c R u) * diskGenerator c R p := by
  funext p
  rw [diskProj_eq]
  ring

theorem integral_sub_diskProj_mul (hR : 0 < R) {u : ℝ × ℝ → ℝ}
    (hu : IntegrableOn u (euclDisk c R)) :
    ∫ p in euclDisk c R, (u p - diskProj c R u p) * diskGenerator c R p = 0 := by
  have hN := integral_diskGenerator_sq_pos (c := c) hR
  have h1 := integrableOn_mul_diskGenerator hR hu
  have h2 : IntegrableOn (fun p => diskGenerator c R p ^ 2) (euclDisk c R) :=
    integrableOn_of_continuous (isBounded_euclDisk hR)
      ((contDiff_diskGenerator c R).continuous.pow 2)
  have e : (fun p => (u p - diskProj c R u p) * diskGenerator c R p) =
      fun p => u p * diskGenerator c R p - diskCoef c R u * diskGenerator c R p ^ 2 := by
    funext p
    rw [diskProj_eq]
    ring
  rw [e, integral_sub h1 (h2.const_mul _), integral_const_mul]
  unfold diskCoef
  rw [div_mul_cancel₀ _ hN.ne', sub_self]

theorem memW11_sub_diskProj (hR : 0 < R) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 (euclDisk c R) ψ) :
    MemW11 (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) := by
  rw [sub_diskProj_eq ψ]
  exact hψ.add (((memW110_diskGenerator hR).const_mul _).memW11 (isOpen_euclDisk c R))

theorem memW110_sub_diskProj (hR : 0 < R) {ψ ψb : ℝ × ℝ → ℝ}
    (htr : MemW110 (euclDisk c R) (fun p => ψ p - ψb p)) :
    MemW110 (euclDisk c R) (fun p => (ψ p - diskProj c R ψ p) - ψb p) :=
  (htr.add ((memW110_diskGenerator hR).const_mul (-diskCoef c R ψ))).congr_ae
    (Eventually.of_forall fun p => by simp only [diskProj_eq]; ring)

theorem pairing_sub_diskProj (hR : 0 < R) {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ (euclDisk c R)) :
    ∀ Φ₁ Φ₂, IsTestFn (euclDisk c R) Φ₁ → IsTestFn (euclDisk c R) Φ₂ →
      TD2Pairing (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) Φ₁ Φ₂ =
        TD2Pairing (euclDisk c R) ψ Φ₁ Φ₂ := by
  intro Φ₁ Φ₂ h1 h2
  rw [sub_diskProj_eq ψ]
  exact TD2Pairing_add_of_vanishes hψ ((integrableOn_diskGenerator hR).const_mul _)
    (TD2VanishesOn_smul_diskGenerator c R _ _) h1 h2

end Disk

/-- **Example 4.3** (`ex:dense_disk_kernel`, line 926): on a disk, for a lifting `ψ_b` with
`ψ_b ∈ W^{1,1}` and `TD²ψ_b ∈ L¹`, the functions `ψ_n = ψ_b + n q₀` lie in `𝒜`, have
`J[ψ_n] = J[ψ_b]`, and `‖ψ_n‖_{L¹} → ∞` (hence `‖ψ_n‖_{W^{1,1}} → ∞`). -/
theorem disk_coercivity_failure (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb : ℝ × ℝ → ℝ}
    (hψb : MemW11 (euclDisk c R) ψb) (hTD : ∃ g₁ g₂, HasTD2Density (euclDisk c R) ψb g₁ g₂) :
    (∀ n : ℕ, (fun p => ψb p + n * diskGenerator c R p) ∈ classA (euclDisk c R) ψb ∧
      energyA (euclDisk c R) (fun p => ψb p + n * diskGenerator c R p) =
        energyA (euclDisk c R) ψb) ∧
    Filter.Tendsto (fun n : ℕ => ∫ p in euclDisk c R, |ψb p + n * diskGenerator c R p|)
      Filter.atTop Filter.atTop := by
  have hDo := isOpen_euclDisk c R
  have hq := integrableOn_diskGenerator (c := c) hR
  have hψn : ∀ n : ℕ, MemW11 (euclDisk c R) (fun p => ψb p + n * diskGenerator c R p) :=
    fun n => hψb.add (((memW110_diskGenerator hR).const_mul (n : ℝ)).memW11 hDo)
  have hpair : ∀ n : ℕ, ∀ Φ₁ Φ₂, IsTestFn (euclDisk c R) Φ₁ → IsTestFn (euclDisk c R) Φ₂ →
      TD2Pairing (euclDisk c R) (fun p => ψb p + n * diskGenerator c R p) Φ₁ Φ₂ =
        TD2Pairing (euclDisk c R) ψb Φ₁ Φ₂ := fun n Φ₁ Φ₂ h1 h2 =>
    TD2Pairing_add_of_vanishes hψb.1 (hq.const_mul (n : ℝ))
      (TD2VanishesOn_smul_diskGenerator c R _ _) h1 h2
  refine ⟨fun n => ⟨⟨hψn n, ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨g₁, g₂, hg⟩ := hTD
    exact ⟨g₁, g₂, hasTD2Density_congr_pairing (hpair n) hg⟩
  · exact ((memW110_diskGenerator hR).const_mul (n : ℝ)).congr_ae
      (Eventually.of_forall fun p => by simp)
  · exact energyA_congr_pairing hDo (hpair n) hTD
  · set I := ∫ x in euclDisk c R, |diskGenerator c R x| with hI
    set J := ∫ x in euclDisk c R, |ψb x| with hJ
    have hIpos : 0 < I := integral_abs_diskGenerator_pos hR
    have hlow : ∀ n : ℕ, (n : ℝ) * I - J ≤
        ∫ p in euclDisk c R, |ψb p + n * diskGenerator c R p| := by
      intro n
      have h1 : ∫ p in euclDisk c R, |(n : ℝ) * diskGenerator c R p| ≤
          ∫ p in euclDisk c R, (|ψb p| + |ψb p + n * diskGenerator c R p|) :=
        integral_mono (hq.const_mul (n : ℝ)).abs (hψb.1.abs.add (hψn n).1.abs) fun p => by
          have := abs_add_le (ψb p + n * diskGenerator c R p) (-ψb p)
          rw [abs_neg] at this
          have e : ψb p + n * diskGenerator c R p + -ψb p = n * diskGenerator c R p := by ring
          rw [e] at this
          show |(n : ℝ) * diskGenerator c R p| ≤ _
          linarith
      have e1 : ∫ p in euclDisk c R, |(n : ℝ) * diskGenerator c R p| = n * I := by
        simp_rw [abs_mul, Nat.abs_cast]
        exact integral_const_mul _ _
      rw [e1, integral_add hψb.1.abs (hψn n).1.abs] at h1
      linarith
    refine tendsto_atTop_mono hlow ?_
    have hmul : Filter.Tendsto (fun n : ℕ => (n : ℝ) * I) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hIpos tendsto_natCast_atTop_atTop
    simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right _ (-J) hmul

/-- **Equation (4.16)** (`eq:dense_normalization_invariance`, line 1045), on the disk: if
`ψ ∈ W^{1,1}` and `ψ - ψ_b ∈ W^{1,1}_0`, then `ψ̂ = ψ - P₀ψ` has `ψ̂ - ψ_b ∈ W^{1,1}_0`,
`TD²ψ̂ = TD²ψ` and `P₀ψ̂ = 0`. -/
theorem diskNormalization_invariance (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb ψ : ℝ × ℝ → ℝ}
    (hψ : MemW11 (euclDisk c R) ψ) (htr : MemW110 (euclDisk c R) (fun p => ψ p - ψb p)) :
    MemW110 (euclDisk c R) (fun p => (ψ p - diskProj c R ψ p) - ψb p) ∧
    (∀ Φ₁ Φ₂, IsTestFn (euclDisk c R) Φ₁ → IsTestFn (euclDisk c R) Φ₂ →
      TD2Pairing (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) Φ₁ Φ₂ =
        TD2Pairing (euclDisk c R) ψ Φ₁ Φ₂) ∧
    diskProj c R (fun p => ψ p - diskProj c R ψ p) = 0 := by
  have hDo := isOpen_euclDisk c R
  refine ⟨memW110_sub_diskProj hR htr, pairing_sub_diskProj hR hψ.1, ?_⟩
  have h0 := integral_sub_diskProj_mul hR hψ.1
  have hc : diskCoef c R (fun p => ψ p - diskProj c R ψ p) = 0 := by
    unfold diskCoef
    rw [h0, zero_div]
  funext p
  rw [diskProj_eq, hc, zero_mul]
  rfl

/-- **Equation (4.16)**, the consequence (line 1056): `ψ ∈ 𝒜` gives `ψ̂ ∈ 𝒜` and `J[ψ̂] = J[ψ]`;
likewise `ψ ∈ ℬ` gives `ψ̂ ∈ ℬ` and `𝒥[ψ̂] = 𝒥[ψ]`. -/
theorem diskNormalization_energy (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψb ψ : ℝ × ℝ → ℝ} :
    (ψ ∈ classA (euclDisk c R) ψb →
      (fun p => ψ p - diskProj c R ψ p) ∈ classA (euclDisk c R) ψb ∧
      energyA (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) = energyA (euclDisk c R) ψ) ∧
    (ψ ∈ classB (euclDisk c R) ψb →
      (fun p => ψ p - diskProj c R ψ p) ∈ classB (euclDisk c R) ψb ∧
      energyB (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) = energyB (euclDisk c R) ψ) := by
  have hDo := isOpen_euclDisk c R
  constructor
  · rintro ⟨hW, hd, htr⟩
    refine ⟨⟨memW11_sub_diskProj hR hW, ?_, memW110_sub_diskProj hR htr⟩,
      energyA_congr_pairing hDo (pairing_sub_diskProj hR hW.1) hd⟩
    obtain ⟨g₁, g₂, hg⟩ := hd
    exact ⟨g₁, g₂, hasTD2Density_congr_pairing (pairing_sub_diskProj hR hW.1) hg⟩
  · rintro ⟨hW, hv, htr⟩
    have hp := pairing_sub_diskProj hR hW.1
    have hv' : TD2Variation (euclDisk c R) (fun p => ψ p - diskProj c R ψ p) =
        TD2Variation (euclDisk c R) ψ := TD2Variation_congr_pairing hp
    refine ⟨⟨memW11_sub_diskProj hR hW, by rw [hv']; exact hv, memW110_sub_diskProj hR htr⟩, ?_⟩
    simp only [energyB, hv']

/-- **Remark 4.5** (`rem:dense_normalization_interpretation`, line 1054): on a disk,
`∫_Ω ψ̂ q₀ = 0`, `ψ̂ ∈ ψ + 𝒦₀`, and `ψ̂` is the only element of `ψ + 𝒦₀` with this property, up to
equality a.e. -/
theorem diskNormalization_unique (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ (euclDisk c R)) :
    ∫ p in euclDisk c R, (ψ p - diskProj c R ψ p) * diskGenerator c R p = 0 ∧
    (fun p => (ψ p - diskProj c R ψ p) - ψ p) ∈ zeroTraceKernel (euclDisk c R) ∧
    ∀ k ∈ zeroTraceKernel (euclDisk c R),
      ∫ p in euclDisk c R, (ψ p + k p) * diskGenerator c R p = 0 →
        (fun p => ψ p + k p) =ᵐ[volume.restrict (euclDisk c R)]
          fun p => ψ p - diskProj c R ψ p := by
  have hN := integral_diskGenerator_sq_pos (c := c) hR
  have hDo := isOpen_euclDisk c R
  refine ⟨integral_sub_diskProj_mul hR hψ, ?_, ?_⟩
  · refine (mem_zeroTraceKernel_euclDisk_iff c hR _).mpr ⟨-diskCoef c R ψ,
      Eventually.of_forall fun p => ?_⟩
    simp only [diskProj_eq]
    ring
  · intro k hk hint
    obtain ⟨t, ht⟩ := (mem_zeroTraceKernel_euclDisk_iff c hR k).mp hk
    have h1 := integrableOn_mul_diskGenerator hR hψ
    have h2 : IntegrableOn (fun p => diskGenerator c R p ^ 2) (euclDisk c R) :=
      integrableOn_of_continuous (isBounded_euclDisk hR)
        ((contDiff_diskGenerator c R).continuous.pow 2)
    have e1 : ∫ p in euclDisk c R, (ψ p + k p) * diskGenerator c R p =
        ∫ p in euclDisk c R, (ψ p * diskGenerator c R p + t * diskGenerator c R p ^ 2) :=
      integral_congr_ae (ht.mono fun p hp => by simp only [hp]; ring)
    rw [e1, integral_add h1 (h2.const_mul t), integral_const_mul] at hint
    have ht' : t = -diskCoef c R ψ := by
      unfold diskCoef
      rw [eq_neg_iff_add_eq_zero]
      field_simp
      linarith
    filter_upwards [ht] with p hp
    simp only [hp, ht', diskProj_eq]
    ring

/-- **Remark 4.5**, line 1063: `D^⊥q₀ = (∂_y q₀, -∂_x q₀) = (y - y₀, -(x - x₀))`, a rigid rotation
about the centre. -/
theorem perpGrad_diskGenerator (c : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) :
    dy (diskGenerator c R) p = p.2 - c.2 ∧ -dx (diskGenerator c R) p = -(p.1 - c.1) := by
  have hdx := dx_kernelPoly 1 (-c.1) (-c.2) ((c.1 ^ 2 + c.2 ^ 2 - R ^ 2) / 2) p
  have hdy := dy_kernelPoly 1 (-c.1) (-c.2) ((c.1 ^ 2 + c.2 ^ 2 - R ^ 2) / 2) p
  rw [← diskGenerator_eq_kernelPoly] at hdx hdy
  rw [hdx, hdy]
  constructor <;> ring

end CrowdCollision
