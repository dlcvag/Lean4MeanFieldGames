/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.ActionFormula
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.OnSetPath
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.OnSetSolution

/-!
# Theorem 2.53: the action formula for the maximal subsolution nonpositive on a closed set

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1960–1969:
for `H` convex, uniformly superlinear, bounded and uniformly continuous on `ℝⁿ × B(0, R)`, `K`
closed and nonempty, `μ` with `H(y, 0) ≤ μ` for every `y`, and `x ∉ K`, the maximal subsolution
`m_μ(x, K)` is the infimum of `∫₀ᵗ (L(γ, γ') + μ) ds` over absolutely continuous paths from `K`
to `x`. The book says the proof "follows exactly that of Theorem 2.47" (line 1985).

The proof follows that of Theorem 2.47 (`ActionFormula`). Step 1 (`m_μ(x, K) ≤ A`) is applied
after the last time `τ` the path is in `K`: the integrand `L + μ` is nonnegative (this is where
`H(y, 0) ≤ μ` is used, finding `TRAN-THM-2-53-PATHS`), so `u(x) ≤ u(γ(τ)) + ∫_τ^t ≤ ∫_0^t`.
Step 2 shows that the infimum `w` of the actions is a Lipschitz subsolution by dynamic
programming, with `w = 0` on `K`.

## Main declarations

* `PDEBase.HamiltonJacobi.pathActionSet_dpp_of_mem`: dynamic programming for paths from `K`.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isGLB_pathActionSet_aux`: Theorem 2.53.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Dynamic programming for the actions of paths from `K`** (Tran, proof of Theorem 2.47,
Step 2, `chapter2-HJ.tex`, lines 1771–1780): the action of a path from `K` to `y`, followed by the
straight segment from `y` to `x` in time `T'`, is the action of a path from `K` to `x`. -/
theorem pathActionSet_dpp_of_mem {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hcont : Continuous (Function.uncurry (lagrangianOfHamiltonian H)))
    {y x : EuclideanSpace ℝ (Fin n)} {T' A₀ : ℝ} (hT' : 0 < T')
    (hA₀ : A₀ ∈ pathActionSet (lagrangianOfHamiltonian H) μ K y) :
    A₀ + segCost (lagrangianOfHamiltonian H) μ y x T' ∈
      pathActionSet (lagrangianOfHamiltonian H) μ K x := by
  obtain ⟨t, ht, γ, hac, hγ0, hγt, hint, rfl⟩ := hA₀
  set L := lagrangianOfHamiltonian H with hL
  set ζ : ℝ → EuclideanSpace ℝ (Fin n) := concatPath γ (segPath y x t T') t with hζ
  have hσcont : Continuous (segPath y x t T') := by
    obtain ⟨M, hM⟩ := exists_lipschitzWith_segPath y x t T'
    exact hM.continuous
  have hint₁ : IntervalIntegrable (fun s => L (γ s) (deriv γ s) + μ) volume 0 t :=
    hint.add intervalIntegrable_const
  have hint₂ : IntervalIntegrable
      (fun s => L (segPath y x t T' s) (deriv (segPath y x t T') s) + μ) volume t (t + T') := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [deriv_segPath]
    exact (hcont.comp (hσcont.prodMk continuous_const)).add continuous_const
  obtain ⟨hintζ, hsum⟩ := integral_concatPath (fun z v => L z v + μ) (γ := γ)
    (σ := segPath y x t T') ht.le hT'.le hint₁ hint₂
  have hseg : ∫ s in t..(t + T'), (L (segPath y x t T' s) (deriv (segPath y x t T') s) + μ) =
      segCost L μ y x T' := by
    simp only [deriv_segPath, segPath, segCost]
    have := intervalIntegral.integral_comp_sub_right
      (fun s => L (y + (s / T') • (x - y)) ((1 / T') • (x - y)) + μ) (a := t) (b := t + T') t
    rw [this]
    simp
  refine ⟨t + T', by linarith, ζ, ?_, ?_, ?_, ?_, ?_⟩
  · exact absolutelyContinuousOnInterval_concatPath ht.le hT'.le hac
      (absolutelyContinuousOnInterval_segPath y x t T' _ _) (by rw [hγt, segPath_start])
  · rw [hζ, concatPath_apply_left _ _ ht.le]; exact hγ0
  · rw [hζ, concatPath_apply_right _ _ (by linarith), segPath_end y x hT'.ne']
  · have := hintζ.sub (intervalIntegrable_const (c := μ) (μ := volume) (a := 0) (b := t + T'))
    simpa using this
  · rw [hsum, hseg]


/-- `L(y, v) + μ ≥ 0` when `H(y, 0) ≤ μ`: the Fenchel inequality with `q = 0`. -/
theorem lagrangian_add_nonneg {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    (hμ : ∀ y, H y 0 ≤ μ) (y v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lagrangianOfHamiltonian H y v + μ := by
  have := inner_le_lagrangianOfHamiltonian_add hH_bdd hH_conv hH_sup y 0 v
  have h0 := hμ y
  simp only [inner_zero_left] at this
  linarith

/-- **Tran's Theorem 2.53, the proof** (`chapter2-HJ.tex`, lines 1960–1969). -/
theorem maximalSubsolutionOn_isGLB_pathActionSet_aux {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hK_ne : K.Nonempty)
    {μ : ℝ} (hμ : ∀ y, H y 0 ≤ μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
    IsGLB (pathActionSet (lagrangianOfHamiltonian H) μ K x) (maximalSubsolutionOn H μ K x) := by
  have hcont := continuous_lagrangianOfHamiltonian hH_bdd hH_uc hH_conv hH_sup
  have hcoer := isCoerciveStaticHamiltonian_of_superlinear hH_bdd hH_uc hH_sup
  obtain ⟨Cμ, hCμ⟩ := hcoer.exists_norm_le_of_le μ
  obtain ⟨M₂, hM₂⟩ := lagrangianOfHamiltonian_bounded_on_ball hH_bdd hH_conv hH_sup
    (R := 2) two_pos
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 0 (by simp))
  have hnn := lagrangian_add_nonneg hH_bdd hH_conv hH_sup hμ
  set L := lagrangianOfHamiltonian H with hL
  set P : EuclideanSpace ℝ (Fin n) → Set ℝ := fun y => pathActionSet L μ K y with hP
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => sInf (P y) with hw
  have hbaseT : ∀ k ∈ K, ∀ t : ℝ, 0 < t → (∫ _ in (0 : ℝ)..t, (L k 0 + μ)) ∈ P k := by
    intro k hk t ht
    refine ⟨t, ht, fun _ => k, (LipschitzWith.const k).lipschitzOnWith
      |>.absolutelyContinuousOnInterval, hk, rfl, ?_, ?_⟩
    · simp
    · simp
  obtain ⟨k₀, hk₀⟩ := hK_ne
  have hne : ∀ y, (P y).Nonempty := fun y =>
    ⟨_, pathActionSet_dpp_of_mem (x := y) (T' := 1) hcont one_pos (hbaseT k₀ hk₀ 1 one_pos)⟩
  have hbdd : ∀ y, BddBelow (P y) := fun y => ⟨0, fun A hA => by
    have hA' : A ∈ pathActionSet L μ K y := hA
    obtain ⟨t, ht, γ, hac, hγ0, hγt, hint, rfl⟩ := hA'
    exact intervalIntegral.integral_nonneg ht.le fun s _ => hnn _ _⟩
  have hdpp : ∀ y x' : EuclideanSpace ℝ (Fin n), ∀ T' : ℝ, 0 < T' →
      w x' ≤ w y + segCost L μ y x' T' := by
    intro y x' T' hT'
    have : w x' - segCost L μ y x' T' ≤ w y := by
      refine le_csInf (hne y) fun A hA => ?_
      have := csInf_le (hbdd x') (pathActionSet_dpp_of_mem hcont hT' hA)
      have h2 : w x' ≤ A + segCost L μ y x' T' := this
      linarith
    linarith
  obtain ⟨KL, hKL⟩ := lipschitzWith_of_dpp (μ := μ) hcont hM₂ hM₂0 hdpp
  have hwsub := isStaticViscositySubsolution_of_dpp (μ := μ) hcont hH_conv hH_sup hdpp
  have hwK : ∀ k ∈ K, w k ≤ 0 := by
    intro k hk
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := ε / (|L k 0 + μ| + 1) with ht
    have htpos : 0 < t := by positivity
    have h1 := csInf_le (hbdd k) (hbaseT k hk t htpos)
    have h2 : w k ≤ ∫ _ in (0 : ℝ)..t, (L k 0 + μ) := h1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have h3 : t * (L k 0 + μ) ≤ ε := by
      calc t * (L k 0 + μ) ≤ t * |L k 0 + μ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) htpos.le
        _ ≤ t * (|L k 0 + μ| + 1) := by nlinarith
        _ = ε := by rw [ht]; field_simp
    linarith
  have hwS : w ∈ constrainedSubsolutions H μ K :=
    ⟨hKL.continuous, hKL.locallyLipschitz.locallyLipschitzOn,
      (isStaticViscositySubsolution_iff_of_isOpen hK.isOpen_compl).2 fun z _ p hp =>
        (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hwsub z trivial p hp, hwK⟩
  have hne_S : (constrainedSubsolutions H μ K).Nonempty := ⟨w, hwS⟩
  -- Step 1: every member of the class is bounded by every action
  have hstep : ∀ A ∈ P x, maximalSubsolutionOn H μ K x ≤ A := by
    intro A hA
    have hA' : A ∈ pathActionSet L μ K x := hA
    obtain ⟨t, ht, γ, hac, hγ0, hγt, hint, rfl⟩ := hA'
    refine maximalSubsolutionOn_le hne_S fun u hu => ?_
    have hγc : ContinuousOn γ (Icc 0 t) := by
      have := hac.continuousOn
      rwa [uIcc_of_le ht.le] at this
    obtain ⟨τ, hτ, hτK, hτout⟩ := exists_last_time_mem hK ht hγc hγ0 (by rw [hγt]; exact hx)
    have hF : IntervalIntegrable (fun s => L (γ s) (deriv γ s) + μ) volume 0 t :=
      hint.add intervalIntegrable_const
    have hnonneg : ∀ s, 0 ≤ L (γ s) (deriv γ s) + μ := fun s => hnn _ _
    -- the bound after the last time in `K`
    have hbound : ∀ δ ∈ Ioo (0 : ℝ) (t - τ), u x ≤ u (γ (τ + δ)) +
        ∫ s in τ..t, (L (γ s) (deriv γ s) + μ) := by
      intro δ hδ
      have hδt : τ + δ ≤ t := by linarith [hδ.1, hδ.2]
      have hsub_mono : uIcc (τ + δ) t ⊆ uIcc 0 t := by
        rw [uIcc_of_le hδt, uIcc_of_le ht.le]
        exact Icc_subset_Icc (by linarith [hτ.1, hδ.1]) le_rfl
      have h := constrained_sub_le_integral_of_ac hH_bdd hH_uc hH_conv hCμ hK hu
        (a := τ + δ) (b := t) (by linarith [hδ.2]) (γ := γ) (hac.mono hsub_mono)
        (fun s hs => hτout s ⟨by linarith [hs.1, hδ.1], hs.2⟩)
        (F := fun s => L (γ s) (deriv γ s) + μ) (hF.mono_set hsub_mono) (C := 1)
        (Filter.Eventually.of_forall fun s q η hη hq => by
          have := inner_le_lagrangianOfHamiltonian_add hH_bdd hH_conv hH_sup (γ s) q (deriv γ s)
          linarith)
      rw [hγt] at h
      beta_reduce at h
      have hint_mono : ∫ s in (τ + δ)..t, (L (γ s) (deriv γ s) + μ) ≤
          ∫ s in τ..t, (L (γ s) (deriv γ s) + μ) := by
        have hτδ : τ ≤ τ + δ := by linarith [hδ.1]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (f := fun s => L (γ s) (deriv γ s) + μ) (a := τ) (b := τ + δ) (c := t)
          (hF.mono_set (by
            rw [uIcc_of_le hτδ, uIcc_of_le ht.le]
            exact Icc_subset_Icc hτ.1 hδt))
          (hF.mono_set hsub_mono)
        have hnn' : 0 ≤ ∫ s in τ..(τ + δ), (L (γ s) (deriv γ s) + μ) :=
          intervalIntegral.integral_nonneg hτδ fun s _ => hnonneg s
        linarith
      linarith
    -- let `δ → 0`
    have hτc : τ ∈ Icc (0 : ℝ) t := ⟨hτ.1, hτ.2.le⟩
    have hT1 : Tendsto (fun δ : ℝ => τ + δ) (𝓝[>] 0) (𝓝[Icc 0 t] τ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h0 : Tendsto (fun δ : ℝ => τ + δ) (𝓝 0) (𝓝 (τ + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rw [add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t - τ by linarith [hτ.2])] with δ hδ
        exact ⟨by linarith [hτ.1, hδ.1], by linarith [hδ.2]⟩
    have hT2 : Tendsto (fun δ : ℝ => u (γ (τ + δ)) +
        ∫ s in τ..t, (L (γ s) (deriv γ s) + μ)) (𝓝[>] 0)
        (𝓝 (u (γ τ) + ∫ s in τ..t, (L (γ s) (deriv γ s) + μ))) :=
      (((hu.1.tendsto _).comp ((hγc.continuousWithinAt hτc).tendsto.comp hT1)).add
        tendsto_const_nhds)
    have hlim : u x ≤ u (γ τ) + ∫ s in τ..t, (L (γ s) (deriv γ s) + μ) :=
      ge_of_tendsto hT2 (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t - τ by linarith [hτ.2])] with δ hδ
        exact hbound δ hδ)
    have hu0 := hu.2.2.2 (γ τ) hτK
    have hnn0 : 0 ≤ ∫ s in (0 : ℝ)..τ, (L (γ s) (deriv γ s) + μ) :=
      intervalIntegral.integral_nonneg hτ.1 fun s _ => hnonneg s
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s => L (γ s) (deriv γ s) + μ) (a := 0) (b := τ) (c := t)
      (hF.mono_set (by
        rw [uIcc_of_le hτ.1, uIcc_of_le ht.le]
        exact Icc_subset_Icc le_rfl hτ.2.le))
      (hF.mono_set (by
        rw [uIcc_of_le hτ.2.le, uIcc_of_le ht.le]
        exact Icc_subset_Icc hτ.1 le_rfl))
    linarith
  refine ⟨hstep, fun b hb => ?_⟩
  have hb' : b ≤ w x := le_csInf (hne x) hb
  exact hb'.trans (le_maximalSubsolutionOn hCμ hK ⟨k₀, hk₀⟩ hwS x)

end PDEBase.HamiltonJacobi

end
