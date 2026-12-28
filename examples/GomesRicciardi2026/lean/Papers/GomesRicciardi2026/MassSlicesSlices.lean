/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.MassSlicesProps

/-!
# Positivity at every time, `L^p` slices, and the product of slices

Record: `docs/proposals/GR-SLICES.md`.

* `slicePairing_nonneg`: for `m ≥ 0` and `ψ ≥ 0` Lipschitz, `⟨m(t), ψ⟩ ≥ 0` at **every**
  `t ∈ [0,T]` (a.e. `t` by `slice_identification`, then continuity in time);
* `ae_slice_mass`: for a.e. `t`, `m(t,·) ∈ L¹(Ω)` with `∫ m(t,x) dx = ∫ m₀ + ∫_{(0,t)×∂Ω} j`;
* `ae_memLp_slice`: `m ∈ L^p(Q_T)` gives `m(t,·) ∈ L^p(Ω)` for a.e. `t` (paper: `m(t) ∈ L^q(Ω)`);
* `slice_identification_countable`: one null set of times for a countable family of tests (the
  approximating sequence `u^n` of `lem81`);
* the product of slices `u(t,·) m(t,·)` (`gap:slice-product`): measurability and integrability
  in `t`, Fubini, independence of the representative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ}
  {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}

theorem lipschitzOnWith_snd {ψ : Point N → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (s : Set (SpaceTime N)) : LipschitzOnWith K (fun z : SpaceTime N => ψ z.2) s := by
  have h1 := hψ.comp (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : ℝ × Point N → Point N))
  have h2 : LipschitzWith K (ψ ∘ (Prod.snd : ℝ × Point N → Point N)) := by simpa using h1
  exact h2.lipschitzOnWith

/-- **Linearity in the test** (for Lipschitz tests). -/
theorem slicePairing_lin (hab : ∀ i, a i < b i) (hm0 : Integrable m0 (boxMeasure a b))
    (hj : Integrable j (lateralMeasure a b T)) (hadm : IsAdmissible a b T m0 j m w)
    {ψ₁ ψ₂ : Point N → ℝ} {K₁ K₂ : ℝ≥0} (h₁ : LipschitzWith K₁ ψ₁) (h₂ : LipschitzWith K₂ ψ₂)
    (c : ℝ) {t : ℝ} (htT : t ≤ T) :
    slicePairing a b m0 j w t (fun x => c * ψ₁ x + ψ₂ x) =
      c * slicePairing a b m0 j w t ψ₁ + slicePairing a b m0 j w t ψ₂ := by
  have hwt : ∀ i, Integrable (fun z => w z i) (cylMeasure a b t) := fun i =>
    (hadm.integrable_w i).mono_measure (cylMeasure_mono a b htT)
  have hjt : Integrable j (lateralMeasure a b t) := hj.mono_measure (lateralMeasure_mono a b htT)
  have hI1 := integrable_dot_gradField hwt h₁
  have hI2 := integrable_dot_gradField hwt h₂
  have c1 : (∫ z, (w z ⬝ gradField (fun x => c * ψ₁ x + ψ₂ x) z.2) ∂(cylMeasure a b t)) =
      c * (∫ z, (w z ⬝ gradField ψ₁ z.2) ∂(cylMeasure a b t))
        + ∫ z, (w z ⬝ gradField ψ₂ z.2) ∂(cylMeasure a b t) := by
    have hae : ∀ᵐ z ∂(cylMeasure a b t), (w z ⬝ gradField (fun x => c * ψ₁ x + ψ₂ x) z.2) =
        c * (w z ⬝ gradField ψ₁ z.2) + w z ⬝ gradField ψ₂ z.2 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_differentiableAt_snd h₁, ae_differentiableAt_snd h₂] with z d1 d2
      have hD := (d1.hasFDerivAt.const_mul c).add d2.hasFDerivAt
      have hD' : HasFDerivAt (fun x => c * ψ₁ x + ψ₂ x) _ z.2 := hD
      have hv : gradField (fun x => c * ψ₁ x + ψ₂ x) z.2 =
          c • gradField ψ₁ z.2 + gradField ψ₂ z.2 := by
        funext i
        simp only [gradField]
        rw [hD'.fderiv]
        simp [gradField]
      rw [hv, dotProduct_add, dotProduct_smul]
      simp
    rw [integral_congr_ae hae, integral_add (hI1.const_mul c) hI2, integral_const_mul]
  have c2 : (∫ x, (c * ψ₁ x + ψ₂ x) * m0 x ∂(boxMeasure a b)) =
      c * (∫ x, ψ₁ x * m0 x ∂(boxMeasure a b)) + ∫ x, ψ₂ x * m0 x ∂(boxMeasure a b) := by
    have e : (fun x => (c * ψ₁ x + ψ₂ x) * m0 x) = fun x => c * (ψ₁ x * m0 x) + ψ₂ x * m0 x := by
      funext x; ring
    rw [e, integral_add ((integrable_mul_cont_box hm0 h₁.continuous).const_mul c)
      (integrable_mul_cont_box hm0 h₂.continuous), integral_const_mul]
  have c3 : (∫ z, j z * (c * ψ₁ z.2 + ψ₂ z.2) ∂(lateralMeasure a b t)) =
      c * (∫ z, j z * ψ₁ z.2 ∂(lateralMeasure a b t))
        + ∫ z, j z * ψ₂ z.2 ∂(lateralMeasure a b t) := by
    have e : (fun z : SpaceTime N => j z * (c * ψ₁ z.2 + ψ₂ z.2)) =
        fun z => c * (j z * ψ₁ z.2) + j z * ψ₂ z.2 := by
      funext z; ring
    have l1 : Integrable (fun z : SpaceTime N => j z * ψ₁ z.2) (lateralMeasure a b t) :=
      integrable_lateral_mul_cont (fun i => (hab i).le) hjt (h₁.continuous.comp continuous_snd)
    have l2 : Integrable (fun z : SpaceTime N => j z * ψ₂ z.2) (lateralMeasure a b t) :=
      integrable_lateral_mul_cont (fun i => (hab i).le) hjt (h₂.continuous.comp continuous_snd)
    rw [e, integral_add (l1.const_mul c) l2, integral_const_mul]
  unfold slicePairing
  rw [c1, c2, c3]
  ring

/-- **Nonnegativity at every time** (used for `δ(t) ≥ 0` in the uniqueness proof, 2300–2310). -/
theorem slicePairing_nonneg (hT : 0 < T) (hab : ∀ i, a i < b i)
    (hm0 : Integrable m0 (boxMeasure a b)) (hj : Integrable j (lateralMeasure a b T))
    (hadm : IsAdmissible a b T m0 j m w) {ψ : Point N → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hψ0 : ∀ x ∈ boxClosed a b, 0 ≤ ψ x) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    0 ≤ slicePairing a b m0 j w t ψ := by
  have hid := slice_identification hT hab hm0 hj hadm ⟨K, lipschitzOnWith_snd hψ _⟩
  have hmnn : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(boxMeasure a b), 0 ≤ m (t, x) := by
    have := hadm.nonneg_m
    rw [cylMeasure_eq_volume_prod] at this
    exact Measure.ae_ae_of_ae_prod this
  have hF : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ slicePairing a b m0 j w t ψ := by
    filter_upwards [hid, hmnn] with t h1 h2
    have h3 : slicePairing a b m0 j w t ψ = ∫ x, m (t, x) * ψ x ∂(boxMeasure a b) := h1.2.symm
    rw [h3]
    refine integral_nonneg_of_ae ?_
    filter_upwards [h2, ae_boxOpen a b] with x hx hxo
    exact mul_nonneg hx (hψ0 x (boxOpen_subset a b hxo))
  exact nonneg_of_ae_continuousOn hT (continuousOn_slicePairing hab hj hadm hψ) hF t ⟨ht0, htT⟩

/-- **Mass of the slices**: for a.e. `t`, `m(t,·) ∈ L¹(Ω)` and its mass is the mass balance
`∫ m₀ + ∫_{(0,t)×∂Ω} j`. -/
theorem ae_slice_mass (hT : 0 < T) (hab : ∀ i, a i < b i)
    (hm0 : Integrable m0 (boxMeasure a b)) (hj : Integrable j (lateralMeasure a b T))
    (hadm : IsAdmissible a b T m0 j m w) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => m (t, x)) (boxMeasure a b) ∧
      (∫ x, m (t, x) ∂(boxMeasure a b)) =
        (∫ x, m0 x ∂(boxMeasure a b)) + ∫ z, j z ∂(lateralMeasure a b t) := by
  have hξ : ∃ K : ℝ≥0, LipschitzOnWith K (fun _ : SpaceTime N => (1 : ℝ)) (closedCylinder a b T) :=
    ⟨0, (LipschitzWith.const (1 : ℝ)).lipschitzOnWith⟩
  filter_upwards [slice_identification hT hab hm0 hj hadm hξ] with t ht
  have h1 : (fun x => m (t, x) * 1) = fun x => m (t, x) := by funext x; simp
  simp only [h1] at ht
  refine ⟨ht.1, ?_⟩
  rw [ht.2]
  exact slicePairing_one t

/-- **One null set for a countable family of tests** (the sequence `u^n` of `lem81`). -/
theorem slice_identification_countable {ι : Type*} [Countable ι] (hT : 0 < T)
    (hab : ∀ i, a i < b i) (hm0 : Integrable m0 (boxMeasure a b))
    (hj : Integrable j (lateralMeasure a b T)) (hadm : IsAdmissible a b T m0 j m w)
    {ξ : ι → SpaceTime N → ℝ}
    (hξ : ∀ n, ∃ K : ℝ≥0, LipschitzOnWith K (ξ n) (closedCylinder a b T)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ n,
      Integrable (fun x => m (t, x) * ξ n (t, x)) (boxMeasure a b) ∧
      (∫ x, m (t, x) * ξ n (t, x) ∂(boxMeasure a b)) =
        slicePairing a b m0 j w t (fun x => ξ n (t, x)) :=
  ae_all_iff.2 fun n => slice_identification hT hab hm0 hj hadm (hξ n)

/-- **`L^p` slices**: `m ∈ L^p(Q_T)` gives `m(t,·) ∈ L^p(Ω)` for a.e. `t`. -/
theorem ae_memLp_slice {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (hm : MemLp m p (cylMeasure a b T)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (fun x => m (t, x)) p (boxMeasure a b) := by
  have hint : Integrable (fun z => ‖m z‖ ^ p.toReal) (cylMeasure a b T) :=
    hm.integrable_norm_rpow hp0 hpt
  have hmeas := hm.aestronglyMeasurable
  rw [cylMeasure_eq_volume_prod] at hint hmeas
  filter_upwards [hint.prod_right_ae, hmeas.prodMk_left] with t ht1 ht2
  exact (integrable_norm_rpow_iff ht2 hp0 hpt).1 ht1

/-! ### The product of slices (`gap:slice-product`) -/

section Product

variable {u : SpaceTime N → ℝ}

/-- For `u m ∈ L¹(Q_T)`, the slices `u(t,·) m(t,·)` are integrable for a.e. `t`. -/
theorem ae_integrable_slice_mul (h : Integrable (fun z => u z * m z) (cylMeasure a b T)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x) * m (t, x)) (boxMeasure a b) := by
  rw [cylMeasure_eq_volume_prod] at h
  exact h.prod_right_ae

/-- `t ↦ ∫_Ω u(t,x) m(t,x) dx` is integrable on `(0,T)`. -/
theorem integrableOn_slice_mul (h : Integrable (fun z => u z * m z) (cylMeasure a b T)) :
    IntegrableOn (fun t => ∫ x, u (t, x) * m (t, x) ∂(boxMeasure a b)) (Ioo 0 T) :=
  integrableOn_slice_cyl h

/-- Fubini: `∬_{Q_T} u m = ∫_0^T ∫_Ω u(t,x) m(t,x) dx dt`. -/
theorem integral_mul_eq_iterated (h : Integrable (fun z => u z * m z) (cylMeasure a b T)) :
    ∫ z, u z * m z ∂(cylMeasure a b T) =
      ∫ t in Ioo 0 T, ∫ x, u (t, x) * m (t, x) ∂(boxMeasure a b) :=
  integral_cyl_eq h

/-- The slices do not depend on the representative: if `m = m'` a.e. in `Q_T`, then
`m(t,·) = m'(t,·)` a.e. in `Ω` for a.e. `t`. Hence every statement "for a.e. `t`" above is
representative-independent. -/
theorem ae_slice_congr {m' : SpaceTime N → ℝ} (h : m =ᵐ[cylMeasure a b T] m') :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (fun x => m (t, x)) =ᵐ[boxMeasure a b] fun x => m' (t, x) := by
  have h' : ∀ᵐ z ∂(cylMeasure a b T), m z = m' z := h
  rw [cylMeasure_eq_volume_prod] at h'
  exact Measure.ae_ae_of_ae_prod h'

end Product

end GomesRicciardiChallenge
end
