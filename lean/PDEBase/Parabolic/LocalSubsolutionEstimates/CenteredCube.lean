/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxIntegrationByParts
import PDEBase.Parabolic.LocalSubsolutionEstimates.Basic

/-!
# Centered cubes in `ℝⁿ` and Green's identity for cutoff functions

The closed axis-aligned cube `centeredCube n x₀ L = [x₀ - L, x₀ + L]ⁿ` in
`EuclideanSpace ℝ (Fin n)`,
its inclusion in a ball, and the identity `∫_Q (ψ Δw - w Δψ) = 0` when `ψ` is `C²` and vanishes
near the boundary of `Q` and `w` is `C²` near `Q`.  The identity is two integrations by parts per
coordinate, from `AnalysisBase.Domains.box_integration_by_parts_zero_boundary`.

## Main declarations

* `PDEBase.Parabolic.LocalSubsolutionEstimates.centeredCube`: the cube.
* `PDEBase.Parabolic.LocalSubsolutionEstimates.integral_green_centeredCube`: the Green identity.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace Gradient Laplacian

noncomputable section

namespace PDEBase.Parabolic.LocalSubsolutionEstimates

/-- Closed axis-aligned cube `[x₀ - L, x₀ + L]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def centeredCube (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, x₀ i - L ≤ y i ∧ y i ≤ x₀ i + L}

lemma mem_centeredCube_iff {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)} {L : ℝ} :
    y ∈ centeredCube n x₀ L ↔ ∀ i : Fin n, x₀ i - L ≤ y i ∧ y i ≤ x₀ i + L := Iff.rfl

/-- The cube is the preimage of a box of `Fin n → ℝ` under the coordinate map. -/
lemma centeredCube_eq_preimage {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    centeredCube n x₀ L =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (WithLp.ofLp y : Fin n → ℝ)) ⁻¹'
        Icc (fun i ↦ x₀ i - L) (fun i ↦ x₀ i + L) := by
  ext y
  simp only [mem_centeredCube_iff, mem_preimage, mem_Icc, Pi.le_def, ← forall_and]

lemma isCompact_centeredCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsCompact (centeredCube n x₀ L) := by
  have h : centeredCube n x₀ L =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' Icc (fun i ↦ x₀ i - L) (fun i ↦ x₀ i + L) := by
    rw [ContinuousLinearEquiv.image_symm_eq_preimage, centeredCube_eq_preimage]
    rfl
  rw [h]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

lemma measurableSet_centeredCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    MeasurableSet (centeredCube n x₀ L) :=
  (isCompact_centeredCube x₀ L).isClosed.measurableSet

lemma centeredCube_subset_ball {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    centeredCube n x₀ (r / (2 * Real.sqrt n)) ⊆ ball x₀ r := by
  intro y hy
  set L : ℝ := r / (2 * Real.sqrt n)
  have hcoord : ∀ i : Fin n, |y i - x₀ i| ≤ L := fun i ↦ by
    have hmem := mem_centeredCube_iff.mp hy i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ‖y - x₀‖ ^ 2 ≤ (n : ℝ) * L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(y - x₀) i‖ ^ 2
        = ∑ i : Fin n, |y i - x₀ i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin n, L ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            sq_le_sq' (by linarith [abs_nonneg (y i - x₀ i), hcoord i]) (hcoord i)
      _ = (n : ℝ) * L ^ 2 := by simp
  have hnL : (n : ℝ) * L ^ 2 = r ^ 2 / 4 := by
    dsimp only [L]
    have hns : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
    rw [hns]; ring
  have hlt : ‖y - x₀‖ ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hr]
  rw [mem_ball, dist_eq_norm]
  nlinarith [norm_nonneg (y - x₀)]

/-- Spatial Laplacian of a `C²` function on an open set `U` is `ContinuousOn U`. -/
lemma continuousOn_laplacian {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (Laplacian.laplacian u) U := by
  intro y hy
  have hev : Laplacian.laplacian u =ᶠ[𝓝 y] fun z ↦
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    have hz_cd : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hz_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [laplacian_eq_sum_fderiv_fderiv hdiff]
  have hy_cd : ContDiffAt ℝ 2 u y := hu.contDiffAt (hU.mem_nhds hy)
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) y :=
    ((hy_cd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  have hsum : ContinuousAt (fun z ↦ ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) y := by
    refine tendsto_finset_sum _ fun i _ ↦ ?_
    exact
        ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt).comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt).comp hcont2)
  exact (hsum.congr hev.symm).continuousWithinAt

/-- Integral over the cube, as an integral over the box of `Fin n → ℝ`. -/
lemma setIntegral_centeredCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in centeredCube n x₀ L, h x =
      ∫ p in Icc (fun i ↦ x₀ i - L) (fun i ↦ x₀ i + L), h (WithLp.toLp 2 p) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hemb := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  have := hmp.setIntegral_preimage_emb hemb (fun p ↦ h (WithLp.toLp 2 p))
    (Icc (fun i ↦ x₀ i - L) (fun i ↦ x₀ i + L))
  rw [centeredCube_eq_preimage]
  exact this

lemma frontier_Icc_subset {n : ℕ} (a b : Fin n → ℝ) {p : Fin n → ℝ}
    (hp : p ∈ frontier (Icc a b)) : ∃ i, p i = a i ∨ p i = b i := by
  by_contra hcon
  push Not at hcon
  have hmem : p ∈ Icc a b := by
    have := frontier_subset_closure hp
    rwa [closure_Icc] at this
  have hint : p ∈ interior (Icc a b) := by
    have hopen : IsOpen (Set.pi univ fun i ↦ Ioo (a i) (b i)) :=
      isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo
    refine interior_maximal ?_ hopen ?_
    · intro q hq
      exact ⟨fun i ↦ (hq i trivial).1.le, fun i ↦ (hq i trivial).2.le⟩
    · intro i _
      exact ⟨lt_of_le_of_ne (hmem.1 i) (hcon i).1.symm, lt_of_le_of_ne (hmem.2 i) (hcon i).2⟩
  exact hp.2 hint

/-- Integration by parts on the cube for `f` vanishing on the boundary. -/
lemma integral_mul_fderiv_centeredCube {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x ∈ centeredCube n x₀ L, ContDiffAt ℝ 1 f x)
    (hg : ∀ x ∈ centeredCube n x₀ L, ContDiffAt ℝ 1 g x)
    (hf_bd : ∀ y ∈ centeredCube n x₀ L, (∃ i : Fin n, |y i - x₀ i| = L) → f y = 0)
    (i : Fin n) :
    (∫ x in centeredCube n x₀ L, f x * fderiv ℝ g x (EuclideanSpace.single i 1)) =
      -(∫ x in centeredCube n x₀ L, g x * fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set T : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm with hT
  set a : Fin (m + 1) → ℝ := fun i ↦ x₀ i - L
  set b : Fin (m + 1) → ℝ := fun i ↦ x₀ i + L
  have hab : a ≤ b := fun i ↦ by simp only [a, b]; linarith
  have hmemT : ∀ p ∈ Icc a b, T p ∈ centeredCube (m + 1) x₀ L := fun p hp ↦ by
    rw [centeredCube_eq_preimage]; exact hp
  have hfT : ∀ p ∈ Icc a b, ContDiffAt ℝ 1 (fun q ↦ f (T q)) p := fun p hp ↦
    (hf _ (hmemT p hp)).comp p T.contDiff.contDiffAt
  have hgT : ∀ p ∈ Icc a b, ContDiffAt ℝ 1 (fun q ↦ g (T q)) p := fun p hp ↦
    (hg _ (hmemT p hp)).comp p T.contDiff.contDiffAt
  have hdT : ∀ (k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (p : Fin (m + 1) → ℝ),
      ContDiffAt ℝ 1 k (T p) →
      fderiv ℝ (fun q ↦ k (T q)) p (Pi.single i 1) =
        fderiv ℝ k (T p) (EuclideanSpace.single i 1) := by
    intro k p hk
    have hc := ((hk.differentiableAt one_ne_zero).hasFDerivAt.comp p T.hasFDerivAt).fderiv
    change fderiv ℝ (k ∘ T) p = _ at hc
    rw [show (fun q ↦ k (T q)) = k ∘ T from rfl, hc]
    rfl
  have hbd : ∀ p ∈ frontier (Icc a b), f (T p) = 0 := by
    intro p hp
    obtain ⟨j, hj⟩ := frontier_Icc_subset a b hp
    have hpm : p ∈ Icc a b := by
      have := frontier_subset_closure hp
      rwa [closure_Icc] at this
    refine hf_bd _ (hmemT p hpm) ⟨j, ?_⟩
    have hTp : T p j = p j := rfl
    rcases hj with hj | hj
    · rw [hTp, hj]
      simp only [a]
      rw [show x₀ j - L - x₀ j = -L by ring, abs_neg, abs_of_pos hL]
    · rw [hTp, hj]
      simp only [b]
      rw [show x₀ j + L - x₀ j = L by ring, abs_of_pos hL]
  have key := AnalysisBase.Domains.box_integration_by_parts_zero_boundary hab hfT hgT hbd i
  have e1 : EqOn (fun p ↦ f (T p) * fderiv ℝ (fun q ↦ g (T q)) p (Pi.single i 1))
      (fun p ↦ f (WithLp.toLp 2 p) * fderiv ℝ g (WithLp.toLp 2 p) (EuclideanSpace.single i 1))
      (Icc a b) := fun p hp ↦ by
    simp only [hdT g p (hg _ (hmemT p hp))]; rfl
  have e2 : EqOn (fun p ↦ g (T p) * fderiv ℝ (fun q ↦ f (T q)) p (Pi.single i 1))
      (fun p ↦ g (WithLp.toLp 2 p) * fderiv ℝ f (WithLp.toLp 2 p) (EuclideanSpace.single i 1))
      (Icc a b) := fun p hp ↦ by
    simp only [hdT f p (hf _ (hmemT p hp))]; rfl
  rw [setIntegral_congr_fun measurableSet_Icc e1, setIntegral_congr_fun measurableSet_Icc e2]
    at key
  rw [setIntegral_centeredCube, setIntegral_centeredCube]
  exact key

lemma continuousAt_secondDeriv {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) x := by
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  exact
      ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt).comp
    (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt).comp hcont2)

lemma fderiv_partial_eq_secondDeriv {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
    hdiff.hasFDerivAt).fderiv
  change fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single i 1)) x = _ at hc
  rw [hc]
  rfl

/-- Integration by parts for `ψ Δ w - w Δ ψ` on `centeredCube n x₀ L` when `ψ` vanishes on
`|y i - x₀ i| ≥ (3 / 4) * L`. -/
lemma integral_green_centeredCube {n : ℕ} (hn : 0 < n) {L r : ℝ} (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hsub : centeredCube n x₀ L ⊆ ball x₀ r)
    {w ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiffOn ℝ 2 w (ball x₀ r))
    (hψ : ContDiff ℝ 2 ψ)
    (hψ_supp : ∀ y, (∃ i : Fin n, (3 / 4 : ℝ) * L ≤ |y i - x₀ i|) → ψ y = 0) :
    ∫ y in centeredCube n x₀ L,
      (ψ y * Laplacian.laplacian w y - w y * Laplacian.laplacian ψ y) = 0 := by
  set Q := centeredCube n x₀ L with hQ
  have hQc : IsCompact Q := isCompact_centeredCube x₀ L
  have hQm : MeasurableSet Q := measurableSet_centeredCube x₀ L
  have hw_at : ∀ x ∈ Q, ContDiffAt ℝ 2 w x := fun x hx ↦
    hw.contDiffAt (isOpen_ball.mem_nhds (hsub hx))
  have hψ_at : ∀ x, ContDiffAt ℝ 2 ψ x := fun x ↦ hψ.contDiffAt
  have hψ_ev : ∀ y, (∃ i : Fin n, (3 / 4 : ℝ) * L < |y i - x₀ i|) → ψ =ᶠ[𝓝 y] 0 := by
    rintro y ⟨i, hi⟩
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | (3 / 4 : ℝ) * L < |z i - x₀ i|} :=
      isOpen_lt continuous_const
        (continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).sub continuous_const))
    filter_upwards [hopen.mem_nhds hi] with z hz
    exact hψ_supp z ⟨i, hz.le⟩
  have hbd_front : ∀ y ∈ Q, (∃ i : Fin n, |y i - x₀ i| = L) →
      ∃ i : Fin n, (3 / 4 : ℝ) * L < |y i - x₀ i| := by
    rintro y _ ⟨i, hi⟩
    exact ⟨i, by rw [hi]; linarith⟩
  have hc1 : ∀ i : Fin n, ∀ x ∈ Q,
      ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ w z (EuclideanSpace.single i 1)) x := fun i x hx ↦ by
    have := (hw_at x hx).fderiv_right (m := 1) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp
      x this
  have hc1ψ : ∀ i : Fin n, ∀ x, ContDiffAt ℝ 1
      (fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single i 1)) x := fun i x ↦ by
    have := (hψ_at x).fderiv_right (m := 1) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp
      x this
  have hψ1 : ∀ x, ContDiffAt ℝ 1 ψ x := fun x ↦ (hψ_at x).of_le (by norm_num)
  have hw1 : ∀ x ∈ Q, ContDiffAt ℝ 1 w x := fun x hx ↦ (hw_at x hx).of_le (by norm_num)
  -- integration by parts, coordinate by coordinate
  have hA : ∀ i : Fin n,
      ∫ x in Q, ψ x * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) =
        -∫ x in Q, fderiv ℝ w x (EuclideanSpace.single i 1) *
          fderiv ℝ ψ x (EuclideanSpace.single i 1) := fun i ↦ by
    have h := integral_mul_fderiv_centeredCube hn hL x₀ (f := ψ)
      (g := fun z ↦ fderiv ℝ w z (EuclideanSpace.single i 1)) (fun x _ ↦ hψ1 x) (hc1 i)
      (fun y hy hi ↦ by
        obtain ⟨j, hj⟩ := hbd_front y hy hi
        exact hψ_supp y ⟨j, hj.le⟩) i
    rw [← setIntegral_congr_fun hQm fun x hx ↦ by
      rw [fderiv_partial_eq_secondDeriv (hw_at x hx) i]] at h
    exact h
  have hB : ∀ i : Fin n,
      ∫ x in Q, fderiv ℝ ψ x (EuclideanSpace.single i 1) *
          fderiv ℝ w x (EuclideanSpace.single i 1) =
        -∫ x in Q, w x * fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := fun i ↦ by
    have h := integral_mul_fderiv_centeredCube hn hL x₀
      (f := fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single i 1)) (g := w)
      (fun x _ ↦ hc1ψ i x) hw1
      (fun y hy hi ↦ by
        obtain ⟨j, hj⟩ := hbd_front y hy hi
        simp only
            [fderiv_eq_zero_of_eventually_zero (hψ_ev y ⟨j, hj⟩), ContinuousLinearMap.zero_apply])
      i
    have h2 : ∫ x in Q, w x * fderiv ℝ (fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) =
        ∫ x in Q, w x * fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := setIntegral_congr_fun hQm fun x hx ↦ by
      simp only [fderiv_partial_eq_secondDeriv (hψ_at x) i]
    rw [h2] at h
    simpa [mul_comm] using h
  -- integrability
  have hcont_w : ∀ i j : Fin n, ContinuousOn (fun x ↦ ψ x *
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Q :=
    fun i j x hx ↦ ((hψ.continuous.continuousAt).mul
      (continuousAt_secondDeriv (hw_at x hx) i j)).continuousWithinAt
  have hcont_ψ : ∀ i j : Fin n, ContinuousOn (fun x ↦ w x *
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Q :=
    fun i j x hx ↦ (((hw1 x hx).continuousAt).mul
      (continuousAt_secondDeriv (hψ_at x) i j)).continuousWithinAt
  have hdw : ∀ x ∈ Q, Laplacian.laplacian w x =
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := fun x hx ↦
    laplacian_eq_sum_fderiv_fderiv
      ((hw_at x hx).fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num))
  have hdψ : ∀ x, Laplacian.laplacian ψ x =
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := fun x ↦
    laplacian_eq_sum_fderiv_fderiv
      ((hψ_at x).fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num))
  have hI1 : ∫ y in Q, ψ y * Laplacian.laplacian w y =
      ∑ i : Fin n, ∫ x in Q, ψ x * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    rw [← integral_finset_sum _ fun i _ ↦ (hcont_w i i).integrableOn_compact hQc]
    refine setIntegral_congr_fun hQm fun x hx ↦ ?_
    simp only [hdw x hx, Finset.mul_sum]
  have hI2 : ∫ y in Q, w y * Laplacian.laplacian ψ y =
      ∑ i : Fin n, ∫ x in Q, w x * fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
    rw [← integral_finset_sum _ fun i _ ↦ (hcont_ψ i i).integrableOn_compact hQc]
    refine setIntegral_congr_fun hQm fun x hx ↦ ?_
    simp only [hdψ x, Finset.mul_sum]
  have hint1 : IntegrableOn (fun y ↦ ψ y * Laplacian.laplacian w y) Q := by
    refine ContinuousOn.integrableOn_compact hQc ?_
    exact hψ.continuous.continuousOn.mul
      (continuousOn_laplacian isOpen_ball hw |>.mono hsub)
  have hint2 : IntegrableOn (fun y ↦ w y * Laplacian.laplacian ψ y) Q := by
    refine ContinuousOn.integrableOn_compact hQc ?_
    exact ContinuousOn.mul (fun x hx ↦ (hw1 x hx).continuousAt.continuousWithinAt)
      ((continuousOn_laplacian isOpen_univ hψ.contDiffOn).mono (subset_univ _))
  rw [integral_sub hint1 hint2, hI1, hI2, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc : ∫ x in Q, fderiv ℝ w x (EuclideanSpace.single i 1) *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      ∫ x in Q, fderiv ℝ ψ x (EuclideanSpace.single i 1) *
        fderiv ℝ w x (EuclideanSpace.single i 1) := by simp_rw [mul_comm]
  rw [hA i, hc, hB i]
  ring

end PDEBase.Parabolic.LocalSubsolutionEstimates

end
