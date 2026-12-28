/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.CauchyLipschitz

/-!
# Palais–Smale Condition and the Deformation Theorem

This file formalizes the Palais–Smale compactness condition and the Deformation Theorem on a real
Hilbert space, following L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010),
Section 8.5, Theorem 1 (printed pp. 502–505).

## Proof architecture

Evans constructs the deformation `η(t, u)` as the flow of the downhill vector field
`V(u) = -g(u) h(‖I'(u)‖) I'(u)`, which is bounded (`‖V u‖ ≤ 1`) and Lipschitz on bounded subsets
of `H`. Because `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz` requires a
globally Lipschitz vector field, we compose `V` with the `2`-Lipschitz radial projection
`projBall R` onto `closedBall 0 R` to obtain globally Lipschitz cut-off vector fields agreeing
with `V` on `closedBall 0 R`; since `‖V‖ ≤ 1`, trajectories starting in `closedBall 0 (R - 2)`
stay in `closedBall 0 (R - 1)` for all `t ∈ [0, 1]`, yielding existence, uniqueness, and joint
continuity of `η` on `[0, 1] × H`.

## Main declarations

* `AnalysisBase.FixedPoints.SatisfiesPalaisSmale`: the Palais–Smale compactness condition
  (Evans §8.5, p. 502).
* `AnalysisBase.FixedPoints.deformation_theorem`: Evans §8.5, Theorem 1 (p. 503).
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace AnalysisBase.FixedPoints

/-! ### Palais–Smale condition -/

/-- **Palais–Smale compactness condition** (Evans, *Partial Differential Equations*, 2nd ed.,
Section 8.5, printed p. 502):
a differentiable functional `I : H → ℝ` with gradient `I' : H → H` satisfies the Palais–Smale
condition if every sequence `u : ℕ → H` with `I ∘ u` bounded and `I' ∘ u → 0` has a convergent
subsequence in `H`. -/
def SatisfiesPalaisSmale {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : H → ℝ) (I' : H → H) : Prop :=
  ∀ u : ℕ → H, Bornology.IsBounded (Set.range (I ∘ u)) →
    Tendsto (I' ∘ u) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (u₀ : H), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 u₀)

/-! ### Radial projection and flows of bounded locally Lipschitz vector fields -/

section FlowHelpers

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Radial projection onto the closed ball `closedBall 0 R`. -/
private def projBall (R : ℝ) (x : H) : H :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma projBall_mem_closedBall {R : ℝ} (hR : 0 ≤ R) (x : H) :
    projBall R x ∈ closedBall (0 : H) R := by
  rw [mem_closedBall_zero_iff]
  unfold projBall
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hpos.le),
      div_mul_cancel₀ R hpos.ne']

private lemma projBall_eq_self {R : ℝ} {x : H} (hx : x ∈ closedBall (0 : H) R) :
    projBall R x = x := by
  rw [mem_closedBall_zero_iff] at hx
  simp [projBall, hx]

private lemma lipschitzWith_projBall {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 2 (projBall (H := H) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖projBall R x - projBall R y‖ ≤ (2 : ℝ) * ‖x - y‖
  have hcase : ∀ a b : H, R < ‖a‖ → ‖b‖ ≤ R →
      ‖(R / ‖a‖) • a - b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hR ha
    have hsplit : (R / ‖a‖) • a - b = (R / ‖a‖) • (a - b) + (R / ‖a‖ - 1) • b := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have h1 : ‖(R / ‖a‖) • (a - b)‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR ha_pos.le)]
      have hle : R / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr ha.le
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    have h2 : ‖(R / ‖a‖ - 1) • b‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hle1 : R / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr ha.le
      rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      have hmul : (1 - R / ‖a‖) * ‖b‖ ≤ (1 - R / ‖a‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_left (hb.trans ha.le) (sub_nonneg.mpr hle1)
      have hcalc : (1 - R / ‖a‖) * ‖a‖ = ‖a‖ - R := by
        rw [sub_mul, one_mul, div_mul_cancel₀ R ha_pos.ne']
      have htri : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
      linarith
    calc ‖(R / ‖a‖) • a - b‖ ≤ ‖(R / ‖a‖) • (a - b)‖ + ‖(R / ‖a‖ - 1) • b‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 2 * ‖a - b‖ := by linarith
  have hcase2 : ∀ a b : H, R < ‖a‖ → R < ‖b‖ → ‖b‖ ≤ ‖a‖ →
      ‖(R / ‖a‖) • a - (R / ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb hba
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hR ha
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hR hb
    have hsplit : (R / ‖a‖) • a - (R / ‖b‖) • b =
        (R / ‖a‖) • (a - b) + (R / ‖a‖ - R / ‖b‖) • b := by
      rw [smul_sub, sub_smul]
      abel
    have h1 : ‖(R / ‖a‖) • (a - b)‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR ha_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one ha_pos).mpr ha.le)
    have h2 : ‖(R / ‖a‖ - R / ‖b‖) • b‖ ≤ ‖a - b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hle : R / ‖a‖ ≤ R / ‖b‖ := div_le_div_of_nonneg_left hR hb_pos hba
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have hcalc : (R / ‖b‖ - R / ‖a‖) * ‖b‖ = (R / ‖a‖) * (‖a‖ - ‖b‖) := by
        field_simp [ha_pos.ne', hb_pos.ne']
      rw [hcalc]
      have hle1 : R / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr ha.le
      have htri : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
      have hnn : 0 ≤ ‖a‖ - ‖b‖ := sub_nonneg.mpr hba
      calc (R / ‖a‖) * (‖a‖ - ‖b‖) ≤ 1 * (‖a‖ - ‖b‖) :=
            mul_le_mul_of_nonneg_right hle1 hnn
        _ = ‖a‖ - ‖b‖ := one_mul _
        _ ≤ ‖a - b‖ := htri
    calc ‖(R / ‖a‖) • a - (R / ‖b‖) • b‖
          ≤ ‖(R / ‖a‖) • (a - b)‖ + ‖(R / ‖a‖ - R / ‖b‖) • b‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ ≤ 2 * ‖a - b‖ := by linarith
  unfold projBall
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact hcase y x (lt_of_not_ge hy) hx
  · exact hcase x y (lt_of_not_ge hx) hy
  · rcases le_total ‖y‖ ‖x‖ with hle | hle
    · exact hcase2 x y (lt_of_not_ge hx) (lt_of_not_ge hy) hle
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact hcase2 y x (lt_of_not_ge hy) (lt_of_not_ge hx) hle

/-- Global flow on `[0, 1] × H` for a vector field `V` bounded by `1` and Lipschitz on every
bounded subset of `H`, built from `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz`
via radial truncation. -/
private lemma exists_flow_of_bounded_lipschitzOn [CompleteSpace H]
    {V : H → H} (hV_bdd : ∀ x, ‖V x‖ ≤ 1)
    (hV_lip : ∀ R > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (closedBall 0 R)) :
    ∃ η : ℝ → H → H,
      ContinuousOn (Function.uncurry η) (Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
      (∀ u : H, η 0 u = u) ∧
      (∀ u : H, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => η s u) (V (η t u)) (Icc (0 : ℝ) 1) t) ∧
      (∀ u : H, V u = 0 → ∀ t ∈ Icc (0 : ℝ) 1, η t u = u) := by
  have hex_single : ∀ u : H, ∃ γ : ℝ → H,
      γ 0 = u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (V (γ t)) (Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - u‖ ≤ t) := by
    intro u
    let R : ℝ := ‖u‖ + 2
    have hR_pos : 0 < R := by positivity
    obtain ⟨L, hL⟩ := hV_lip R hR_pos
    let VR : H → H := fun x => V (projBall R x)
    have hVR_lip : LipschitzWith (L * 2) VR := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h1 := hL.dist_le_mul (projBall R x) (projBall_mem_closedBall hR_pos.le x)
        (projBall R y) (projBall_mem_closedBall hR_pos.le y)
      have h2 := (lipschitzWith_projBall (H := H) hR_pos.le).dist_le_mul x y
      calc dist (VR x) (VR y) ≤ (L : ℝ) * dist (projBall R x) (projBall R y) := h1
        _ ≤ (L : ℝ) * ((2 : ℝ≥0) * dist x y) := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
        _ = ((L * 2 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    obtain ⟨γ, _, hγ0, hγ_deriv, _⟩ :=
      AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz hVR_lip u
    have hγ_disp : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - u‖ ≤ t := by
      intro t ht
      have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun s hs => hs.1
      have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt γ (VR (γ s)) (Icc 0 t) s :=
        fun s hs => (hγ_deriv s (hsub hs)).mono hsub
      have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => hd s hs) (fun s _ => hV_bdd (projBall R (γ s)))
        (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      simpa [hγ0, Real.norm_eq_abs, abs_of_nonneg ht.1] using hnorm
    refine ⟨γ, hγ0, fun t ht => ?_, hγ_disp⟩
    have hmem_R : γ t ∈ closedBall (0 : H) R := by
      rw [mem_closedBall_zero_iff]
      have h1 := hγ_disp t ht
      have htri : ‖γ t‖ ≤ ‖γ t - u‖ + ‖u‖ := norm_le_norm_sub_add (γ t) u
      dsimp [R]; linarith [ht.2]
    have hVR_eq : VR (γ t) = V (γ t) := by
      dsimp [VR]; rw [projBall_eq_self hmem_R]
    rw [← hVR_eq]
    exact (hγ_deriv t ht.1).mono Icc_subset_Ici_self
  choose γ hγ0 hγ_deriv hγ_disp using hex_single
  let η : ℝ → H → H := fun t u => γ u t
  -- Local Lipschitz stability on Icc 0 1 for trajectories starting in closedBall 0 R₀
  have hstab : ∀ R₀ > 0, ∃ K : ℝ≥0, ∀ u v : H,
      u ∈ closedBall (0 : H) R₀ → v ∈ closedBall (0 : H) R₀ →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖η t u - η t v‖ ≤ Real.exp ((K : ℝ) * t) * ‖u - v‖ := by
    intro R₀ hR₀
    let R : ℝ := R₀ + 2
    have hR_pos : 0 < R := by positivity
    obtain ⟨L, hL⟩ := hV_lip R hR_pos
    let VR : H → H := fun x => V (projBall R x)
    have hVR_lip : LipschitzWith (L * 2) VR := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h1 := hL.dist_le_mul (projBall R x) (projBall_mem_closedBall hR_pos.le x)
        (projBall R y) (projBall_mem_closedBall hR_pos.le y)
      have h2 := (lipschitzWith_projBall (H := H) hR_pos.le).dist_le_mul x y
      calc dist (VR x) (VR y) ≤ (L : ℝ) * dist (projBall R x) (projBall R y) := h1
        _ ≤ (L : ℝ) * ((2 : ℝ≥0) * dist x y) := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
        _ = ((L * 2 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    refine ⟨L * 2, fun u v hu hv t ht => ?_⟩
    rw [mem_closedBall_zero_iff] at hu hv
    have hsol_u : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (γ u) (VR (γ u s)) (Ici s) s := by
      intro s hs
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hmem : γ u s ∈ closedBall (0 : H) R := by
        rw [mem_closedBall_zero_iff]
        have htri : ‖γ u s‖ ≤ ‖γ u s - u‖ + ‖u‖ := norm_le_norm_sub_add _ _
        have hd := hγ_disp u s hs_Icc
        dsimp [R]; linarith [hs_Icc.2]
      have hVR_eq : VR (γ u s) = V (γ u s) := by dsimp [VR]; rw [projBall_eq_self hmem]
      rw [hVR_eq]
      have hnhds : Ico s 1 ∈ 𝓝[Ici s] s := by
        rw [← Ici_inter_Iio]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hs.2)
      have hsub : Ico s 1 ⊆ Icc (0 : ℝ) 1 := fun r hr => ⟨hs.1.trans hr.1, hr.2.le⟩
      exact ((hγ_deriv u s hs_Icc).mono hsub).mono_of_mem_nhdsWithin hnhds
    have hsol_v : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (γ v) (VR (γ v s)) (Ici s) s := by
      intro s hs
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hmem : γ v s ∈ closedBall (0 : H) R := by
        rw [mem_closedBall_zero_iff]
        have htri : ‖γ v s‖ ≤ ‖γ v s - v‖ + ‖v‖ := norm_le_norm_sub_add _ _
        have hd := hγ_disp v s hs_Icc
        dsimp [R]; linarith [hs_Icc.2]
      have hVR_eq : VR (γ v s) = V (γ v s) := by dsimp [VR]; rw [projBall_eq_self hmem]
      rw [hVR_eq]
      have hnhds : Ico s 1 ∈ 𝓝[Ici s] s := by
        rw [← Ici_inter_Iio]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hs.2)
      have hsub : Ico s 1 ⊆ Icc (0 : ℝ) 1 := fun r hr => ⟨hs.1.trans hr.1, hr.2.le⟩
      exact ((hγ_deriv v s hs_Icc).mono hsub).mono_of_mem_nhdsWithin hnhds
    have hu_cont : ContinuousOn (γ u) (Icc 0 1) := HasDerivWithinAt.continuousOn (hγ_deriv u)
    have hv_cont : ContinuousOn (γ v) (Icc 0 1) := HasDerivWithinAt.continuousOn (hγ_deriv v)
    have hdist := dist_le_of_trajectories_ODE (v := fun _ => VR) (fun _ => hVR_lip)
      hu_cont hsol_u hv_cont hsol_v (by rw [hγ0 u, hγ0 v]) t ht
    simpa [η, dist_eq_norm, mul_comm] using hdist
  -- Joint continuity on Icc 0 1 × univ
  have hcont : ContinuousOn (Function.uncurry η) (Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨t₀, u₀⟩ ⟨ht₀, _⟩ ε hε
    let R₀ : ℝ := ‖u₀‖ + 1
    obtain ⟨K, hK⟩ := hstab R₀ (by positivity)
    let C : ℝ := Real.exp (K : ℝ)
    have hC_pos : 0 < C := Real.exp_pos _
    let δ : ℝ := min 1 (min (ε / 2) (ε / (2 * C)))
    have hδ_pos : 0 < δ := lt_min one_pos (lt_min (half_pos hε) (by positivity))
    refine ⟨δ, hδ_pos, fun ⟨t, u⟩ ⟨ht, _⟩ hdist => ?_⟩
    have hdt : |t - t₀| < δ := by
      have h := lt_of_le_of_lt (le_max_left (dist t t₀) (dist u u₀)) hdist
      rwa [Real.dist_eq] at h
    have hdu : ‖u - u₀‖ < δ := by
      have h := lt_of_le_of_lt (le_max_right (dist t t₀) (dist u u₀)) hdist
      rwa [dist_eq_norm] at h
    have hu_mem : u ∈ closedBall (0 : H) R₀ := by
      rw [mem_closedBall_zero_iff]
      have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_le_norm_sub_add u u₀
      have hδ1 : δ ≤ 1 := min_le_left _ _
      dsimp [R₀]; linarith
    have hu₀_mem : u₀ ∈ closedBall (0 : H) R₀ := by
      rw [mem_closedBall_zero_iff]; dsimp [R₀]; linarith
    have hpart1 : ‖η t u - η t u₀‖ < ε / 2 := by
      have hs := hK u u₀ hu_mem hu₀_mem t ht
      have hexp : Real.exp ((K : ℝ) * t) ≤ C := by
        dsimp [C]
        exact Real.exp_le_exp.mpr (by nlinarith [K.coe_nonneg, ht.2])
      have h1 : ‖η t u - η t u₀‖ ≤ C * ‖u - u₀‖ :=
        hs.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
      have hδC : δ ≤ ε / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : C * ‖u - u₀‖ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left (hdu.trans_le hδC) hC_pos
      have h3 : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC_pos.ne']
      linarith
    have hpart2 : ‖η t u₀ - η t₀ u₀‖ < ε / 2 := by
      have hlip_t := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (hγ_deriv u₀) (fun s _ => hV_bdd (γ u₀ s)) (convex_Icc 0 1) ht₀ ht
      rw [one_mul, Real.norm_eq_abs] at hlip_t
      have hδe : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact lt_of_le_of_lt hlip_t (hdt.trans_le hδe)
    rw [dist_eq_norm]
    calc ‖η t u - η t₀ u₀‖ = ‖(η t u - η t u₀) + (η t u₀ - η t₀ u₀)‖ := by abel_nf
      _ ≤ ‖η t u - η t u₀‖ + ‖η t u₀ - η t₀ u₀‖ := norm_add_le _ _
      _ < ε := by linarith
  -- Fixed points: if V u = 0, then η t u = u on Icc 0 1
  have hfix : ∀ u : H, V u = 0 → ∀ t ∈ Icc (0 : ℝ) 1, η t u = u := by
    intro u hVu t ht
    let R : ℝ := ‖u‖ + 2
    have hR_pos : 0 < R := by positivity
    obtain ⟨L, hL⟩ := hV_lip R hR_pos
    let VR : H → H := fun x => V (projBall R x)
    have hVR_lip : LipschitzWith (L * 2) VR := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h1 := hL.dist_le_mul (projBall R x) (projBall_mem_closedBall hR_pos.le x)
        (projBall R y) (projBall_mem_closedBall hR_pos.le y)
      have h2 := (lipschitzWith_projBall (H := H) hR_pos.le).dist_le_mul x y
      calc dist (VR x) (VR y) ≤ (L : ℝ) * dist (projBall R x) (projBall R y) := h1
        _ ≤ (L : ℝ) * ((2 : ℝ≥0) * dist x y) := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
        _ = ((L * 2 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    have hu_R : u ∈ closedBall (0 : H) R := by rw [mem_closedBall_zero_iff]; dsimp [R]; linarith
    have hVR_u : VR u = 0 := by dsimp [VR]; rw [projBall_eq_self hu_R, hVu]
    have hsol_u : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (γ u) (VR (γ u s)) (Ici s) s := by
      intro s hs
      have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hmem : γ u s ∈ closedBall (0 : H) R := by
        rw [mem_closedBall_zero_iff]
        have htri : ‖γ u s‖ ≤ ‖γ u s - u‖ + ‖u‖ := norm_le_norm_sub_add _ _
        have hd := hγ_disp u s hs_Icc
        dsimp [R]; linarith [hs_Icc.2]
      have hVR_eq : VR (γ u s) = V (γ u s) := by dsimp [VR]; rw [projBall_eq_self hmem]
      rw [hVR_eq]
      have hnhds : Ico s 1 ∈ 𝓝[Ici s] s := by
        rw [← Ici_inter_Iio]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds hs.2)
      have hsub : Ico s 1 ⊆ Icc (0 : ℝ) 1 := fun r hr => ⟨hs.1.trans hr.1, hr.2.le⟩
      exact ((hγ_deriv u s hs_Icc).mono hsub).mono_of_mem_nhdsWithin hnhds
    have hsol_const : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun _ : ℝ => u) (VR u) (Ici s) s := by
      intro s _
      rw [hVR_u]
      exact hasDerivWithinAt_const s _ u
    have hdist := dist_le_of_trajectories_ODE (v := fun _ => VR) (fun _ => hVR_lip)
      (HasDerivWithinAt.continuousOn (hγ_deriv u)) hsol_u continuousOn_const hsol_const
      (by rw [hγ0 u]) t ht
    simp only [dist_self, zero_mul] at hdist
    exact dist_le_zero.mp hdist
  exact ⟨η, hcont, hγ0, hγ_deriv, hfix⟩

end FlowHelpers

/-! ### Auxiliary Lipschitz helpers for Evans's cutoff and rescaling -/

private def truncNorm (t : ℝ) : ℝ := (max 1 t)⁻¹

private lemma truncNorm_nonneg (t : ℝ) : 0 ≤ truncNorm t := by
  unfold truncNorm
  positivity

private lemma truncNorm_le_one (t : ℝ) : truncNorm t ≤ 1 := by
  unfold truncNorm
  exact inv_le_one_of_one_le₀ (le_max_left 1 t)

private lemma lipschitzWith_truncNorm : LipschitzWith 1 truncNorm := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  unfold truncNorm
  have hs : 1 ≤ max 1 s := le_max_left 1 s
  have ht : 1 ≤ max 1 t := le_max_left 1 t
  have hs_pos : 0 < max 1 s := lt_of_lt_of_le one_pos hs
  have ht_pos : 0 < max 1 t := lt_of_lt_of_le one_pos ht
  have hdiff : (max 1 s)⁻¹ - (max 1 t)⁻¹ = (max 1 t - max 1 s) / (max 1 s * max 1 t) := by
    field_simp [hs_pos.ne', ht_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hs_pos ht_pos)]
  have hprod : 1 ≤ max 1 s * max 1 t := by nlinarith
  have hlip : |max 1 t - max 1 s| ≤ |s - t| := by
    rw [abs_sub_comm s t, max_comm 1 t, max_comm 1 s]
    exact abs_max_sub_max_le_abs t s 1
  exact (div_le_self (abs_nonneg _) hprod).trans hlip

/-! ### Theorem 1: Deformation Theorem (Evans §8.5, p. 503) -/

/-- **Theorem 1 (Deformation Theorem)** (Evans, *Partial Differential Equations*, 2nd ed.,
Section 8.5, printed pp. 503–505):

Let `H` be a real Hilbert space and `I : H → ℝ` have Fréchet derivative
`InnerProductSpace.toDual ℝ H (I' u)` everywhere, with `I'` Lipschitz on bounded subsets of `H`
and satisfying the Palais–Smale condition. If `c ∈ ℝ` is not a critical value of `I`
(`∀ u, I u = c → I' u ≠ 0`), then for every sufficiently small `ε > 0`, there exist `0 < δ < ε`
and a continuous deformation `η : [0, 1] × H → H` satisfying:
- (i) `η 0 u = u` for all `u ∈ H`;
- (ii) `η t u = u` for all `t ∈ [0, 1]` and `u ∉ I ⁻¹' [c - ε, c + ε]`;
- (iii) `I (η t u) ≤ I u` for all `t ∈ [0, 1]` and `u ∈ H`;
- (iv) `I (η 1 u) ≤ c - δ` whenever `I u ≤ c + δ`. -/
theorem deformation_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {I : H → ℝ} {I' : H → H}
    (hI : ∀ u, HasFDerivAt I (InnerProductSpace.toDual ℝ H (I' u)) u)
    (hI'_lip : ∀ R > 0, ∃ L : ℝ≥0, LipschitzOnWith L I' (Metric.closedBall 0 R))
    (hPS : SatisfiesPalaisSmale I I')
    {c : ℝ} (hKc : ∀ u : H, I u = c → I' u ≠ 0) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ (δ : ℝ) (η : ℝ → H → H),
        0 < δ ∧ δ < ε ∧
        ContinuousOn (Function.uncurry η) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ u : H, η 0 u = u) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : H, u ∉ I ⁻¹' Set.Icc (c - ε) (c + ε) → η t u = u) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : H, I (η t u) ≤ I u) ∧
        (∀ u : H, I u ≤ c + δ → I (η 1 u) ≤ c - δ) := by
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun u => (hI u).continuousAt
  have hI'_cont : Continuous I' := by
    rw [continuous_iff_continuousAt]
    intro u
    obtain ⟨L, hL⟩ := hI'_lip (‖u‖ + 1) (by positivity)
    have hmem : closedBall (0 : H) (‖u‖ + 1) ∈ 𝓝 u := by
      refine Filter.mem_of_superset (ball_mem_nhds u one_pos) fun x hx => ?_
      rw [mem_closedBall_zero_iff]
      rw [mem_ball, dist_eq_norm] at hx
      have htri : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := norm_le_norm_sub_add x u
      linarith
    exact hL.continuousOn.continuousAt hmem
  -- Step 1 (Evans p. 503): Palais–Smale yields σ, ε₀ ∈ (0, 1) with ‖I' u‖ ≥ σ on |I u - c| ≤ ε₀
  have hstep1 : ∃ σ ε₀ : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ u : H, |I u - c| ≤ ε₀ → σ ≤ ‖I' u‖ := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ k : ℕ, ∃ u : H, |I u - c| ≤ 1 / ((k : ℝ) + 2) ∧ ‖I' u‖ < 1 / ((k : ℝ) + 2) := by
      intro k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk1 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith
      exact hnot (1 / ((k : ℝ) + 2)) (1 / ((k : ℝ) + 2)) hk hk1 hk hk1
    choose u hu_val hu_grad using hex
    have hbdd_Iu : Bornology.IsBounded (Set.range (I ∘ u)) := by
      rw [Metric.isBounded_iff_subset_closedBall c]
      refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [mem_closedBall, Real.dist_eq]
      have hk1 : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith
      exact (hu_val k).trans hk1
    have htend_inv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have htend_grad : Tendsto (I' ∘ u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hu_grad k).le) htend_inv
    obtain ⟨φ, u₀, hφ_mono, hφ_tend⟩ := hPS u hbdd_Iu htend_grad
    have hIu₀ : I u₀ = c := by
      have h1 : Tendsto (fun k => I (u (φ k))) atTop (𝓝 (I u₀)) :=
        (hI_cont.tendsto u₀).comp hφ_tend
      have h2 : Tendsto (fun k => I (u (φ k))) atTop (𝓝 c) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
          (htend_inv.comp hφ_mono.tendsto_atTop)
        rw [Real.dist_eq]
        exact hu_val (φ k)
      exact tendsto_nhds_unique h1 h2
    have hI'u₀ : I' u₀ = 0 := by
      have h1 : Tendsto (fun k => I' (u (φ k))) atTop (𝓝 (I' u₀)) :=
        (hI'_cont.tendsto u₀).comp hφ_tend
      have h2 : Tendsto (fun k => I' (u (φ k))) atTop (𝓝 0) :=
        htend_grad.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    exact hKc u₀ hIu₀ hI'u₀
  obtain ⟨σ, ε₀, hσ_pos, hσ_lt1, hε₀_pos, _, hgrad_lb⟩ := hstep1
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_le => ?_⟩
  -- Step 2 (Evans pp. 503–504): choose δ and cutoff g
  let δ : ℝ := min (ε / 2) (σ ^ 2 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by positivity)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have h2δ_le_σ2 : 2 * δ ≤ σ ^ 2 := by
    have h : δ ≤ σ ^ 2 / 4 := min_le_right _ _
    linarith
  let A : Set H := {u : H | I u ≤ c - ε ∨ c + ε ≤ I u}
  let B : Set H := {u : H | c - δ ≤ I u ∧ I u ≤ c + δ}
  -- Edge case: if B is empty, the identity map trivially works
  by_cases hB_ne : B.Nonempty
  · -- Construct cutoff g : H → ℝ with 0 ≤ g ≤ 1, g = 0 on A, g = 1 on B, Lipschitz on balls
    have hg_exists : ∃ g : H → ℝ,
        (∀ u, 0 ≤ g u ∧ g u ≤ 1) ∧
        (∀ u ∈ A, g u = 0) ∧
        (∀ u ∈ B, g u = 1) ∧
        (∀ R > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (closedBall 0 R)) := by
      by_cases hA_ne : A.Nonempty
      · -- Both A and B are nonempty: Evans's distance cutoff
        let dA : H → ℝ := fun u => infDist u A
        let dB : H → ℝ := fun u => infDist u B
        let g : H → ℝ := fun u => dA u / (dA u + dB u)
        -- Lower bound on dA u + dB u on every closedBall 0 R
        have hsum_lb : ∀ R > 0, ∃ m > 0, ∀ u ∈ closedBall (0 : H) R, m ≤ dA u + dB u := by
          intro R hR
          obtain ⟨L, hL⟩ := hI'_lip (R + 1) (by positivity)
          let M : ℝ := ‖I' 0‖ + (L : ℝ) * (R + 1) + 1
          have hM_pos : 0 < M := by positivity
          have hI_lip_ball : ∀ x ∈ closedBall (0 : H) (R + 1), ∀ y ∈ closedBall (0 : H) (R + 1),
              |I x - I y| ≤ M * ‖x - y‖ := by
            intro x hx y hy
            have hfd_bdd : ∀ z ∈ closedBall (0 : H) (R + 1),
                ‖InnerProductSpace.toDual ℝ H (I' z)‖ ≤ M := by
              intro z hz
              rw [LinearIsometryEquiv.norm_map]
              have hd := hL.dist_le_mul z hz 0 (mem_closedBall_self (by positivity))
              rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
              rw [mem_closedBall_zero_iff] at hz
              have htri : ‖I' z‖ ≤ ‖I' z - I' 0‖ + ‖I' 0‖ := norm_le_norm_sub_add _ _
              have hmul : (L : ℝ) * ‖z‖ ≤ (L : ℝ) * (R + 1) :=
                mul_le_mul_of_nonneg_left hz L.coe_nonneg
              dsimp [M]; linarith
            have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
              (fun z _ => (hI z).hasFDerivWithinAt) hfd_bdd (convex_closedBall 0 (R + 1)) hy hx
            simpa [Real.norm_eq_abs] using hmv
          refine ⟨min (1 / 2) ((ε - δ) / M), lt_min (by norm_num) (div_pos (by linarith) hM_pos),
            fun u hu => ?_⟩
          by_cases hbig : 1 / 2 ≤ dA u + dB u
          · exact (min_le_left _ _).trans hbig
          · push Not at hbig
            have hle_div : (ε - δ) / M ≤ dA u + dB u := by
              refine le_of_forall_pos_le_add fun r hr => ?_
              let r' : ℝ := min (r / 2) ((1 / 2 - (dA u + dB u)) / 2)
              have hr'_pos : 0 < r' := lt_min (half_pos hr) (by linarith)
              obtain ⟨a, haA, ha_dist⟩ :=
                (Metric.infDist_lt_iff hA_ne).mp (lt_add_of_pos_right (dA u) hr'_pos)
              obtain ⟨b, hbB, hb_dist⟩ :=
                (Metric.infDist_lt_iff hB_ne).mp (lt_add_of_pos_right (dB u) hr'_pos)
              rw [mem_closedBall_zero_iff] at hu
              have ha_ball : a ∈ closedBall (0 : H) (R + 1) := by
                rw [mem_closedBall_zero_iff]
                rw [dist_eq_norm] at ha_dist
                have htri : ‖a‖ ≤ ‖u - a‖ + ‖u‖ := by
                  rw [norm_sub_rev]; exact norm_le_norm_sub_add a u
                have h1 : dA u ≤ dA u + dB u := le_add_of_nonneg_right infDist_nonneg
                have h2 : r' ≤ (1 / 2 - (dA u + dB u)) / 2 := min_le_right _ _
                linarith
              have hb_ball : b ∈ closedBall (0 : H) (R + 1) := by
                rw [mem_closedBall_zero_iff]
                rw [dist_eq_norm] at hb_dist
                have htri : ‖b‖ ≤ ‖u - b‖ + ‖u‖ := by
                  rw [norm_sub_rev]; exact norm_le_norm_sub_add b u
                have h1 : dB u ≤ dA u + dB u := le_add_of_nonneg_left infDist_nonneg
                have h2 : r' ≤ (1 / 2 - (dA u + dB u)) / 2 := min_le_right _ _
                linarith
              have hI_gap : ε - δ ≤ |I a - I b| := by
                rcases haA with ha1 | ha2
                · have : ε - δ ≤ I b - I a := by linarith [hbB.1]
                  exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
                · have : ε - δ ≤ I a - I b := by linarith [hbB.2]
                  exact this.trans (le_abs_self _)
              have hI_lip := hI_lip_ball a ha_ball b hb_ball
              have htri_ab : ‖a - b‖ ≤ dist u a + dist u b := by
                rw [dist_eq_norm, dist_eq_norm]
                calc ‖a - b‖ = ‖(a - u) + (u - b)‖ := by abel_nf
                  _ ≤ ‖a - u‖ + ‖u - b‖ := norm_add_le _ _
                  _ = ‖u - a‖ + ‖u - b‖ := by rw [norm_sub_rev]
              have hdiv : (ε - δ) / M ≤ dist u a + dist u b := by
                rw [div_le_iff₀ hM_pos]
                have h1 : M * ‖a - b‖ ≤ M * (dist u a + dist u b) :=
                  mul_le_mul_of_nonneg_left htri_ab hM_pos.le
                linarith
              have hr'_le : r' ≤ r / 2 := min_le_left _ _
              linarith
            exact (min_le_right _ _).trans hle_div
        have hsum_pos : ∀ u : H, 0 < dA u + dB u := fun u => by
          obtain ⟨m, hm_pos, hm⟩ := hsum_lb (‖u‖ + 1) (by positivity)
          exact lt_of_lt_of_le hm_pos (hm u (by rw [mem_closedBall_zero_iff]; linarith))
        refine ⟨g, fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun R hR => ?_⟩
        · have hp := hsum_pos u
          refine ⟨div_nonneg infDist_nonneg hp.le, (div_le_one hp).mpr ?_⟩
          linarith [infDist_nonneg (x := u) (s := B)]
        · have h0 : dA u = 0 := Metric.infDist_zero_of_mem hu
          simp [g, h0]
        · have h0 : dB u = 0 := Metric.infDist_zero_of_mem hu
          have hp := hsum_pos u
          rw [h0, add_zero] at hp
          simp [g, h0, div_self hp.ne']
        · obtain ⟨m, hm_pos, hm⟩ := hsum_lb R hR
          obtain ⟨a₀, ha₀⟩ := hA_ne
          let BA : ℝ := R + ‖a₀‖
          have hdA_bdd : ∀ u ∈ closedBall (0 : H) R, dA u ≤ BA := fun u hu => by
            rw [mem_closedBall_zero_iff] at hu
            calc dA u ≤ dist u a₀ := Metric.infDist_le_dist_of_mem ha₀
              _ = ‖u - a₀‖ := dist_eq_norm u a₀
              _ ≤ ‖u‖ + ‖a₀‖ := norm_sub_le u a₀
              _ ≤ BA := by dsimp [BA]; linarith
          let Lg : ℝ≥0 := ⟨(1 + 2 * BA / m) / m, by positivity⟩
          refine ⟨Lg, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
          intro u hu v hv
          rw [Real.dist_eq, dist_eq_norm]
          have hdu_pos : 0 < dA u + dB u := lt_of_lt_of_le hm_pos (hm u hu)
          have hdv_pos : 0 < dA v + dB v := lt_of_lt_of_le hm_pos (hm v hv)
          have hdiff : g u - g v =
              (dA u - dA v) / (dA v + dB v) +
              dA u * ((dA v + dB v) - (dA u + dB u)) / ((dA u + dB u) * (dA v + dB v)) := by
            dsimp [g]
            field_simp [hdu_pos.ne', hdv_pos.ne']
            ring
          have hlipA : |dA u - dA v| ≤ ‖u - v‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using
              (Metric.lipschitz_infDist_pt A).dist_le_mul u v
          have hlipB : |dB u - dB v| ≤ ‖u - v‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using
              (Metric.lipschitz_infDist_pt B).dist_le_mul u v
          have hlipS : |(dA v + dB v) - (dA u + dB u)| ≤ 2 * ‖u - v‖ := by
            have heq : (dA v + dB v) - (dA u + dB u) = (dA v - dA u) + (dB v - dB u) := by ring
            rw [heq]
            calc |(dA v - dA u) + (dB v - dB u)| ≤ |dA v - dA u| + |dB v - dB u| := abs_add_le _ _
              _ = |dA u - dA v| + |dB u - dB v| := by rw [abs_sub_comm, abs_sub_comm (dB v)]
              _ ≤ 2 * ‖u - v‖ := by linarith
          have h1 : |(dA u - dA v) / (dA v + dB v)| ≤ (1 / m) * ‖u - v‖ := by
            rw [abs_div, abs_of_pos hdv_pos, one_div, inv_mul_eq_div]
            exact (div_le_div_of_nonneg_right hlipA hdv_pos.le).trans
              (div_le_div_of_nonneg_left (norm_nonneg _) hm_pos (hm v hv))
          have h2 : |dA u * ((dA v + dB v) - (dA u + dB u)) /
              ((dA u + dB u) * (dA v + dB v))| ≤ (2 * BA / m ^ 2) * ‖u - v‖ := by
            rw [abs_div, abs_mul, abs_of_nonneg infDist_nonneg,
              abs_of_pos (mul_pos hdu_pos hdv_pos)]
            have hnum : dA u * |(dA v + dB v) - (dA u + dB u)| ≤ BA * (2 * ‖u - v‖) :=
              mul_le_mul (hdA_bdd u hu) hlipS (abs_nonneg _) (by dsimp [BA]; positivity)
            have hden : m ^ 2 ≤ (dA u + dB u) * (dA v + dB v) := by
              rw [sq]; exact mul_le_mul (hm u hu) (hm v hv) hm_pos.le hdu_pos.le
            calc dA u * |(dA v + dB v) - (dA u + dB u)| / ((dA u + dB u) * (dA v + dB v))
                  ≤ (BA * (2 * ‖u - v‖)) / ((dA u + dB u) * (dA v + dB v)) :=
                    div_le_div_of_nonneg_right hnum (mul_pos hdu_pos hdv_pos).le
                _ ≤ (BA * (2 * ‖u - v‖)) / m ^ 2 :=
                    div_le_div_of_nonneg_left (by dsimp [BA]; positivity)
                      (sq_pos_of_pos hm_pos) hden
                _ = (2 * BA / m ^ 2) * ‖u - v‖ := by ring
          have hLg_eq : ((Lg : ℝ≥0) : ℝ) = 1 / m + 2 * BA / m ^ 2 := by
            change (1 + 2 * BA / m) / m = 1 / m + 2 * BA / m ^ 2
            field_simp [hm_pos.ne']
          rw [hdiff, hLg_eq]
          calc |(dA u - dA v) / (dA v + dB v) +
                dA u * ((dA v + dB v) - (dA u + dB u)) / ((dA u + dB u) * (dA v + dB v))|
                ≤ |(dA u - dA v) / (dA v + dB v)| +
                  |dA u * ((dA v + dB v) - (dA u + dB u)) / ((dA u + dB u) * (dA v + dB v))| :=
                  abs_add_le _ _
            _ ≤ (1 / m) * ‖u - v‖ + (2 * BA / m ^ 2) * ‖u - v‖ := add_le_add h1 h2
            _ = (1 / m + 2 * BA / m ^ 2) * ‖u - v‖ := by ring
      · -- A is empty: constant 1 cutoff
        exact ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩,
          fun u hu => (hA_ne ⟨u, hu⟩).elim, fun _ _ => rfl,
          fun _ _ => ⟨0, LipschitzWith.lipschitzOnWith (LipschitzWith.const 1)⟩⟩
    obtain ⟨g, hg_range, hg_A, hg_B, hg_lip⟩ := hg_exists
    -- Vector field V(u) = -(g u * truncNorm ‖I' u‖) • I' u
    let V : H → H := fun u => -(g u * truncNorm ‖I' u‖) • I' u
    have hV_bdd : ∀ u : H, ‖V u‖ ≤ 1 := by
      intro u
      dsimp [V]
      rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hg_range u).1 (truncNorm_nonneg _)), mul_assoc]
      have h1 : truncNorm ‖I' u‖ * ‖I' u‖ ≤ 1 := by
        unfold truncNorm
        have hpos : 0 < max 1 ‖I' u‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
        rw [inv_mul_eq_div, div_le_one hpos]
        exact le_max_right 1 ‖I' u‖
      calc g u * (truncNorm ‖I' u‖ * ‖I' u‖) ≤ 1 * 1 :=
            mul_le_mul (hg_range u).2 h1 (mul_nonneg (truncNorm_nonneg _) (norm_nonneg _))
              zero_le_one
        _ = 1 := one_mul 1
    have hV_lip : ∀ R > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (closedBall 0 R) := by
      intro R hR
      obtain ⟨Lg, hLg⟩ := hg_lip R hR
      obtain ⟨LI, hLI⟩ := hI'_lip R hR
      let MI : ℝ := ‖I' 0‖ + (LI : ℝ) * R
      have hMI_nn : 0 ≤ MI := by dsimp [MI]; positivity
      have hI'_bdd : ∀ u ∈ closedBall (0 : H) R, ‖I' u‖ ≤ MI := fun u hu => by
        have hd := hLI.dist_le_mul u hu 0 (mem_closedBall_self hR.le)
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
        rw [mem_closedBall_zero_iff] at hu
        have htri : ‖I' u‖ ≤ ‖I' u - I' 0‖ + ‖I' 0‖ := norm_le_norm_sub_add _ _
        have hmul : (LI : ℝ) * ‖u‖ ≤ (LI : ℝ) * R := mul_le_mul_of_nonneg_left hu LI.coe_nonneg
        dsimp [MI]; linarith
      let LV : ℝ≥0 := ⟨(Lg : ℝ) * MI + (LI : ℝ) * MI + (LI : ℝ), by positivity⟩
      refine ⟨LV, lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      let a := g u
      let b := truncNorm ‖I' u‖
      let a' := g v
      let b' := truncNorm ‖I' v‖
      have hsplit : V u - V v =
          -((a - a') • (b • I' u)) - (a' • ((b - b') • I' u)) - ((a' * b') • (I' u - I' v)) := by
        dsimp [V, a, b, a', b']
        simp only [neg_smul, sub_smul, smul_sub, mul_smul]
        abel
      have hdg : |a - a'| ≤ (Lg : ℝ) * ‖u - v‖ := by
        simpa [Real.dist_eq, dist_eq_norm, a, a'] using hLg.dist_le_mul u hu v hv
      have hdI : ‖I' u - I' v‖ ≤ (LI : ℝ) * ‖u - v‖ := by
        simpa [dist_eq_norm] using hLI.dist_le_mul u hu v hv
      have hdh : |b - b'| ≤ (LI : ℝ) * ‖u - v‖ := by
        have h1 : |b - b'| ≤ |‖I' u‖ - ‖I' v‖| := by
          simpa [Real.dist_eq, b, b'] using lipschitzWith_truncNorm.dist_le_mul ‖I' u‖ ‖I' v‖
        exact h1.trans ((abs_norm_sub_norm_le (I' u) (I' v)).trans hdI)
      have h1 : ‖-((a - a') • (b • I' u))‖ ≤ (Lg : ℝ) * MI * ‖u - v‖ := by
        rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (truncNorm_nonneg _)]
        have hb1 : b * ‖I' u‖ ≤ MI :=
          (mul_le_of_le_one_left (norm_nonneg _) (truncNorm_le_one _)).trans (hI'_bdd u hu)
        calc |a - a'| * (b * ‖I' u‖) ≤ ((Lg : ℝ) * ‖u - v‖) * MI :=
              mul_le_mul hdg hb1 (mul_nonneg (truncNorm_nonneg _) (norm_nonneg _)) (by positivity)
          _ = (Lg : ℝ) * MI * ‖u - v‖ := by ring
      have h2 : ‖a' • ((b - b') • I' u)‖ ≤ (LI : ℝ) * MI * ‖u - v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hg_range v).1]
        have hinner : |b - b'| * ‖I' u‖ ≤ (LI : ℝ) * MI * ‖u - v‖ := by
          calc |b - b'| * ‖I' u‖ ≤ ((LI : ℝ) * ‖u - v‖) * MI :=
                mul_le_mul hdh (hI'_bdd u hu) (norm_nonneg _) (by positivity)
            _ = (LI : ℝ) * MI * ‖u - v‖ := by ring
        exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (hg_range v).2).trans hinner
      have h3 : ‖(a' * b') • (I' u - I' v)‖ ≤ (LI : ℝ) * ‖u - v‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hg_range v).1 (truncNorm_nonneg _))]
        have hab1 : a' * b' ≤ 1 := by
          calc a' * b' ≤ 1 * 1 :=
                mul_le_mul (hg_range v).2 (truncNorm_le_one _) (truncNorm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact (mul_le_of_le_one_left (norm_nonneg _) hab1).trans hdI
      rw [hsplit]
      have htri1 := norm_sub_le (-((a - a') • (b • I' u)) - a' • ((b - b') • I' u))
        ((a' * b') • (I' u - I' v))
      have htri2 := norm_sub_le (-((a - a') • (b • I' u))) (a' • ((b - b') • I' u))
      change ‖_‖ ≤ ((Lg : ℝ) * MI + (LI : ℝ) * MI + (LI : ℝ)) * ‖u - v‖
      linarith
    -- Step 3 (Evans p. 504): solve ODE η' = V(η)
    obtain ⟨η, hη_cont, hη0, hη_deriv, hη_fix⟩ := exists_flow_of_bounded_lipschitzOn hV_bdd hV_lip
    -- Step 4 (Evans p. 504): derivative of t ↦ I(η t u) along the flow
    have hIη_deriv : ∀ u : H, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => I (η s u))
          (-(g (η t u) * truncNorm ‖I' (η t u)‖ * ‖I' (η t u)‖ ^ 2)) (Icc (0 : ℝ) 1) t := by
      intro u t ht
      have hcomp := (hI (η t u)).comp_hasDerivWithinAt t (hη_deriv u t ht)
      refine hcomp.congr_deriv ?_
      simp only [InnerProductSpace.toDual_apply_apply, V, neg_smul, inner_neg_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
    have hIη_anti : ∀ u : H, AntitoneOn (fun s => I (η s u)) (Icc (0 : ℝ) 1) := fun u =>
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (HasDerivWithinAt.continuousOn (hIη_deriv u))
        (fun t ht => (hIη_deriv u t (interior_subset ht)).mono interior_subset)
        (fun t _ => by
          have hnn : 0 ≤ g (η t u) * truncNorm ‖I' (η t u)‖ * ‖I' (η t u)‖ ^ 2 :=
            mul_nonneg (mul_nonneg (hg_range _).1 (truncNorm_nonneg _)) (sq_nonneg _)
          linarith)
    -- Verify (i)–(iv)
    refine ⟨δ, η, hδ_pos, hδ_lt_ε, hη_cont, hη0, ?_, ?_, ?_⟩
    · -- (ii) Fixed outside I⁻¹[c - ε, c + ε]
      intro t ht u hu
      have huA : u ∈ A := by
        simp only [Set.mem_preimage, Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h1 | h2
        · exact Or.inl h1.le
        · exact Or.inr h2.le
      have hVu : V u = 0 := by simp [V, hg_A u huA]
      exact hη_fix u hVu t ht
    · -- (iii) Monotone decrease I(η t u) ≤ I u
      intro t ht u
      simpa [hη0 u] using hIη_anti u ⟨le_rfl, zero_le_one⟩ ht ht.1
    · -- (iv) Step 5 (Evans p. 505): I u ≤ c + δ → I (η 1 u) ≤ c - δ
      intro u hu
      by_cases hex : ∃ t ∈ Icc (0 : ℝ) 1, I (η t u) ≤ c - δ
      · obtain ⟨t, ht, hle⟩ := hex
        exact (hIη_anti u ht ⟨zero_le_one, le_rfl⟩ ht.2).trans hle
      · push Not at hex
        have hall_B : ∀ t ∈ Icc (0 : ℝ) 1, η t u ∈ B := fun t ht => by
          refine ⟨(hex t ht).le, ?_⟩
          have hdec : I (η t u) ≤ I u := by
            simpa [hη0 u] using hIη_anti u ⟨le_rfl, zero_le_one⟩ ht ht.1
          exact hdec.trans hu
        have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun s => I (η s u) + σ ^ 2 * s)
              (-(g (η t u) * truncNorm ‖I' (η t u)‖ * ‖I' (η t u)‖ ^ 2) + σ ^ 2)
              (Icc (0 : ℝ) 1) t := fun t ht =>
          (hIη_deriv u t ht).add (by
            simpa [mul_one] using (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul (σ ^ 2))
        have hanti_shift : AntitoneOn (fun s => I (η s u) + σ ^ 2 * s) (Icc (0 : ℝ) 1) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
            (HasDerivWithinAt.continuousOn hderiv_le)
            (fun t ht => (hderiv_le t (interior_subset ht)).mono interior_subset)
            (fun t ht => by
              have ht' := interior_subset ht
              rw [hg_B (η t u) (hall_B t ht'), one_mul]
              have hB_mem := hall_B t ht'
              have habs : |I (η t u) - c| ≤ ε₀ := by
                rw [abs_le]
                constructor <;> linarith [hB_mem.1, hB_mem.2, hδ_lt_ε, hε_le]
              have hσ_le : σ ≤ ‖I' (η t u)‖ := hgrad_lb (η t u) habs
              have hσ2_le : σ ^ 2 ≤ truncNorm ‖I' (η t u)‖ * ‖I' (η t u)‖ ^ 2 := by
                unfold truncNorm
                by_cases h1 : ‖I' (η t u)‖ ≤ 1
                · rw [max_eq_left h1, inv_one, one_mul]
                  nlinarith
                · push Not at h1
                  rw [max_eq_right h1.le]
                  have hpos : 0 < ‖I' (η t u)‖ := lt_trans one_pos h1
                  have hsimp : ‖I' (η t u)‖⁻¹ * ‖I' (η t u)‖ ^ 2 = ‖I' (η t u)‖ := by
                    field_simp [hpos.ne']
                  rw [hsimp]
                  nlinarith [hσ_lt1]
              linarith)
        have h1 := hanti_shift ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
        dsimp only at h1
        rw [hη0 u, mul_zero, add_zero, mul_one] at h1
        linarith
  · -- Edge case: B is empty, so identity deformation satisfies (i)–(iv)
    refine ⟨δ, fun _ u => u, hδ_pos, hδ_lt_ε, continuous_snd.continuousOn,
      fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => le_rfl, fun u hu => ?_⟩
    by_contra hnot
    push Not at hnot
    exact hB_ne ⟨u, hnot.le, hu⟩

end AnalysisBase.FixedPoints
