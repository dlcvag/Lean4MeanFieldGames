/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Front
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.OnSetPath
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.OnSetSolution

/-!
# Theorem 2.54: the minimal time from a closed set

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1974–1985: for
`a` uniformly continuous with `0 < α ≤ a ≤ β` and `K` closed and nonempty, the maximal subsolution
`m₁(x, K)` of `H(x, p) = a(x) ‖p‖` at level `1` is the infimum of the times in which `x` can be
reached from `K` at speed at most `a`. The book says the proof "follows exactly that of
Theorem 2.49" (line 1985), which is `Front`.

Step 1 (`m₁(x, K) ≤ t`) is applied after the last time `τ` the path is in `K`:
`u(x) ≤ u(γ(τ)) + (t - τ) ≤ t`. Step 2 shows that the infimum `w` of the times is a Lipschitz
subsolution by dynamic programming, with `w = 0` on `K`.

## Main declarations

* `PDEBase.HamiltonJacobi.front_sub_le_of_mem_minimalTimeSet_on`: Step 1 for a member of the class.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_front_isGLB_minimalTimeSet_aux`: Theorem 2.54.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The momenta of the sublevel set `a(x) ‖p‖ ≤ 1` have norm at most `1 / α`. -/
theorem front_norm_le {n : ℕ} {a : E n → ℝ} {α : ℝ} (hα : 0 < α) (haα : ∀ x, α ≤ a x) (x p : E n)
    (h : a x * ‖p‖ ≤ 1) : ‖p‖ ≤ ((1 / α).toNNReal : ℝ) := by
  rw [Real.coe_toNNReal _ (by positivity), le_div_iff₀ hα]
  have : α * ‖p‖ ≤ 1 := (mul_le_mul_of_nonneg_right (haα x) (norm_nonneg p)).trans h
  linarith

/-- **Step 1 of Tran's Theorem 2.54** (`chapter2-HJ.tex`, lines 1974–1985, as for Theorem 2.49,
Step 1): every member `u` of `constrainedSubsolutions (a ‖·‖) 1 K` satisfies `u(x) ≤ t` for every
time `t` in which `x ∉ K` can be reached from `K` at speed at most `a`. -/
theorem front_sub_le_of_mem_minimalTimeSet_on {n : ℕ} {a : E n → ℝ} {α β : ℝ}
    (ha_uc : UniformContinuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β)
    {K : Set (E n)} (hK : IsClosed K)
    {u : E n → ℝ} (hu : u ∈ constrainedSubsolutions (fun (y p : E n) => a y * ‖p‖) 1 K)
    {x : E n} (hx : x ∉ K) {t : ℝ} (ht : t ∈ minimalTimeSet a K x) : u x ≤ t := by
  obtain ⟨hbdd, huc, hconv⟩ := front_hyps ha_uc hα haα haβ
  obtain ⟨ht0, γ, hγac, hγ0, hγt, hγd⟩ := ht
  have hγc : ContinuousOn γ (Icc 0 t) := by
    have := hγac.continuousOn
    rwa [uIcc_of_le ht0.le] at this
  obtain ⟨τ, hτ, hτK, hτout⟩ := exists_last_time_mem hK ht0 hγc hγ0 (by rw [hγt]; exact hx)
  have hbound : ∀ δ ∈ Ioo (0 : ℝ) (t - τ), u x ≤ u (γ (τ + δ)) + (t - τ) := by
    intro δ hδ
    have hδt : τ + δ ≤ t := by linarith [hδ.1, hδ.2]
    have hsub_mono : uIcc (τ + δ) t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hδt, uIcc_of_le ht0.le]
      exact Icc_subset_Icc (by linarith [hτ.1, hδ.1]) le_rfl
    have h := constrained_sub_le_integral_of_ac (H := fun (y p : E n) => a y * ‖p‖) (μ := 1)
      hbdd huc hconv (Cμ := (1 / α).toNNReal) (fun y p h => front_norm_le hα haα y p h)
      hK hu (a := τ + δ) (b := t) (by linarith [hδ.2]) (γ := γ) (hγac.mono hsub_mono)
      (fun s hs => hτout s ⟨by linarith [hs.1, hδ.1], hs.2⟩) (F := fun _ => (1 : ℝ))
      intervalIntegrable_const (C := 1) (by
        have hae : ∀ᵐ s ∂(volume.restrict (Ioo (τ + δ) t)), ‖deriv γ s‖ ≤ a (γ s) :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by linarith [hτ.1, hδ.1]) le_rfl)
            hγd
        filter_upwards [hae] with s hs q η hη hq
        calc inner ℝ q (deriv γ s) ≤ ‖q‖ * ‖deriv γ s‖ := real_inner_le_norm q _
          _ ≤ ‖q‖ * a (γ s) := mul_le_mul_of_nonneg_left hs (norm_nonneg q)
          _ = a (γ s) * ‖q‖ := mul_comm _ _
          _ ≤ 1 + 1 * η := by linarith)
    rw [hγt] at h
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    linarith [hδ.1]
  have hτc : τ ∈ Icc (0 : ℝ) t := ⟨hτ.1, hτ.2.le⟩
  have hT1 : Tendsto (fun δ : ℝ => τ + δ) (𝓝[>] 0) (𝓝[Icc 0 t] τ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun δ : ℝ => τ + δ) (𝓝 0) (𝓝 (τ + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t - τ by linarith [hτ.2])] with δ hδ
      exact ⟨by linarith [hτ.1, hδ.1], by linarith [hδ.2]⟩
  have hT2 : Tendsto (fun δ : ℝ => u (γ (τ + δ)) + (t - τ)) (𝓝[>] 0)
      (𝓝 (u (γ τ) + (t - τ))) :=
    (((hu.1.tendsto _).comp ((hγc.continuousWithinAt hτc).tendsto.comp hT1)).add
      tendsto_const_nhds)
  have hlim : u x ≤ u (γ τ) + (t - τ) :=
    ge_of_tendsto hT2 (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t - τ by linarith [hτ.2])] with δ hδ
      exact hbound δ hδ)
  have hu0 := hu.2.2.2 (γ τ) hτK
  linarith [hτ.1]


/-- **Tran's Theorem 2.54, the proof** (`chapter2-HJ.tex`, lines 1974–1985): for `a` uniformly
continuous with `0 < α ≤ a ≤ β` and `K` closed and nonempty, `m₁(x, K)` is the infimum of the times
in which `x` can be reached from `K` at speed at most `a`. -/
theorem maximalSubsolutionOn_front_isGLB_minimalTimeSet_aux {n : ℕ} {a : E n → ℝ} {α β : ℝ}
    (ha_uc : UniformContinuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β)
    {K : Set (E n)} (hK : IsClosed K) (hK_ne : K.Nonempty) {x : E n} (hx : x ∉ K) :
    IsGLB (minimalTimeSet a K x) (maximalSubsolutionOn (fun y p => a y * ‖p‖) 1 K x) := by
  obtain ⟨k₀, hk₀⟩ := hK_ne
  have hCμ : ∀ (y p : E n), (fun (y p : E n) => a y * ‖p‖) y p ≤ 1 →
      ‖p‖ ≤ (((1 / α).toNNReal : ℝ≥0) : ℝ) := fun y p h =>
    front_norm_le hα haα y p h
  set S : E n → Set ℝ := fun y => minimalTimeSet a K y with hS
  set w : E n → ℝ := fun y => sInf (S y) with hw
  have hbdd : ∀ y, BddBelow (S y) := fun y => ⟨0, fun t ht => ht.1.le⟩
  have hS0 : ∀ k ∈ K, ∀ t : ℝ, 0 < t → t ∈ S k := by
    intro k hk t ht
    refine ⟨ht, fun _ => k, ?_, hk, rfl, ?_⟩
    · exact (LipschitzWith.const k).lipschitzOnWith |>.absolutelyContinuousOnInterval
    · refine Filter.Eventually.of_forall fun s => ?_
      simp only [deriv_const', norm_zero]
      exact (hα.le).trans (haα _)
  have hne : ∀ y, (S y).Nonempty := by
    intro y
    refine ⟨1 + (‖y - k₀‖ / α + 1), ?_⟩
    exact minimalTimeSet_add_mem (a := a) (K := K) (y := k₀) (x := y) (c := α)
      (T := ‖y - k₀‖ / α + 1) (t := 1) hα (by positivity) (by
        rw [mul_add, mul_div_cancel₀ _ hα.ne']; linarith [norm_nonneg (y - k₀)])
      (fun r _ => haα _) (hS0 k₀ hk₀ 1 one_pos)
  have hdpp : ∀ y x' : E n, ∀ c : ℝ, 0 < c →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, c ≤ a (y + r • (x' - y))) → w x' ≤ w y + ‖x' - y‖ / c := by
    intro y x' c hc hseg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hT : 0 < ‖x' - y‖ / c + ε := by positivity
    have hxy : ‖x' - y‖ ≤ c * (‖x' - y‖ / c + ε) := by
      rw [mul_add, mul_div_cancel₀ _ hc.ne']; nlinarith [hc]
    have h1 : w x' - (‖x' - y‖ / c + ε) ≤ w y := by
      refine le_csInf (hne y) fun t ht => ?_
      have := csInf_le (hbdd x') (minimalTimeSet_add_mem hc hT hxy hseg ht)
      have h2 : w x' ≤ t + (‖x' - y‖ / c + ε) := this
      linarith
    linarith
  have hwlip : ∀ x' y, w x' ≤ w y + ‖x' - y‖ / α := fun x' y =>
    hdpp y x' α hα (fun r _ => haα _)
  have hwloc : ∀ x', ∀ κ > 0, (∀ᶠ z in 𝓝 x', κ ≤ a z) →
      ∀ᶠ y in 𝓝 x', w x' ≤ w y + ‖x' - y‖ / κ := front_loc_of_dpp hdpp
  have hwG : w ∈ globalLipschitzSubsolutions (fun (y p : E n) => a y * ‖p‖) 1 :=
    mem_globalLipschitzSubsolutions_front ha_uc.continuous hα haα hwlip hwloc
  have hwK : ∀ k ∈ K, w k ≤ 0 := by
    intro k hk
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := csInf_le (hbdd k) (hS0 k hk ε hε)
    linarith
  obtain ⟨⟨KL, hKL⟩, hwsub⟩ := hwG
  have hwS : w ∈ constrainedSubsolutions (fun (y p : E n) => a y * ‖p‖) 1 K :=
    ⟨hKL.continuous, hKL.locallyLipschitz.locallyLipschitzOn,
      (isStaticViscositySubsolution_iff_of_isOpen hK.isOpen_compl).2 fun z _ p hp =>
        (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hwsub z trivial p hp, hwK⟩
  have hne_S : (constrainedSubsolutions (fun (y p : E n) => a y * ‖p‖) 1 K).Nonempty :=
    ⟨w, hwS⟩
  refine ⟨fun t ht => ?_, fun b hb => ?_⟩
  · refine maximalSubsolutionOn_le hne_S fun u hu => ?_
    exact front_sub_le_of_mem_minimalTimeSet_on ha_uc hα haα haβ hK hu hx ht
  · have hb' : b ≤ w x := le_csInf (hne x) hb
    exact hb'.trans (le_maximalSubsolutionOn (H := fun (y p : E n) => a y * ‖p‖) (μ := 1) hCμ hK
      ⟨k₀, hk₀⟩ hwS x)

end PDEBase.HamiltonJacobi

end
