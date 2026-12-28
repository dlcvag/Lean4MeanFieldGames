/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Metric

/-!
# A local form of the Barron–Jensen characterization

For `H` periodic, coercive and convex in `p`, a Lipschitz function `v` with `H(x, Dv) ≤ c` almost
everywhere and `H(x, Dv) ≤ c - ε` almost everywhere on an open set `V` is a viscosity subsolution
of `H(x, Du) = c - ε` on every bounded open `U` with `closure U ⊆ V`. The proof applies the global
theorem to the Hamiltonian `H - c + ε χ`, with `χ` a Lipschitz cutoff equal to `1` on `closure U`
and supported in `V`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Local Barron–Jensen** (Tran, Theorem 2.32 of `chapter2-HJ.tex` used in the proof of
Proposition 7.38, `chapter-weakkam.tex`, lines 1662–1690): a Lipschitz `v` with `H(x, Dv) ≤ c`
almost everywhere and `H(x, Dv) ≤ c - ε` almost everywhere on an open `V ⊇ closure U`, for a
bounded open `U`, is a viscosity subsolution of `H(x, Du) = c - ε` on `U`. -/
theorem isStaticViscositySubsolution_of_ae_strict {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c ε : ℝ}
        (hε : 0 < ε)
    {v : Eu n → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) {U V : Set (Eu n)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hV : IsOpen V) (hUV : closure U ⊆ V)
    (hae : ∀ᵐ z ∂volume, H z (gradient v z) ≤ c ∧ (z ∈ V → H z (gradient v z) ≤ c - ε)) :
    IsStaticViscositySubsolution U (fun x _ p => H x p - (c - ε)) v := by
  by_cases hU0 : U = ∅
  · subst hU0
    intro x hx
    exact absurd hx (notMem_empty x)
  have hK0 : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨δ, hδ, hthick⟩ := hK0.exists_thickening_subset_open hV hUV
  have hne : (closure U).Nonempty := (Set.nonempty_iff_ne_empty.2 hU0).closure
  -- the cutoff, of height `ε`
  let χ : Eu n → ℝ := fun x => max (ε - ε * infDist x (closure U) / δ) 0
  have hχ_lip : LipschitzWith (ε / δ).toNNReal χ := by
    have h1 : LipschitzWith 1 (fun x : Eu n => infDist x (closure U)) :=
      lipschitz_infDist_pt (closure U)
    have h2 : LipschitzWith (ε / δ).toNNReal
        (fun x : Eu n => ε - ε * infDist x (closure U) / δ) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have := h1.dist_le_mul x y
      rw [Real.dist_eq] at this
      have e : ε - ε * infDist x (closure U) / δ - (ε - ε * infDist y (closure U) / δ) =
          -(ε / δ * (infDist x (closure U) - infDist y (closure U))) := by field_simp; ring
      rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ε / δ)]
      have : |infDist x (closure U) - infDist y (closure U)| ≤ dist x y := by
        simpa using this
      exact mul_le_mul_of_nonneg_left this (by positivity)
    exact h2.max_const 0
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => le_max_right _ _
  have hχ1 : ∀ x, χ x ≤ ε := fun x => by
    refine max_le ?_ hε.le
    have : 0 ≤ ε * infDist x (closure U) / δ := by
      have := infDist_nonneg (x := x) (s := closure U)
      positivity
    linarith
  have hχ_on : ∀ x ∈ closure U, χ x = ε := by
    intro x hx
    simp [χ, infDist_zero_of_mem hx, hε.le]
  have hχ_off : ∀ x, x ∉ thickening δ (closure U) → χ x = 0 := by
    intro x hx
    rw [mem_thickening_iff_infDist_lt hne, not_lt] at hx
    have : ε - ε * infDist x (closure U) / δ ≤ 0 := by
      have h : ε * δ ≤ ε * infDist x (closure U) := mul_le_mul_of_nonneg_left hx hε.le
      rw [sub_nonpos, le_div_iff₀ hδ]
      linarith
    simp [χ, this]
  -- the modified Hamiltonian
  let G : Eu n → Eu n → ℝ := fun x p => H x p - c + χ x
  have hbdd : ∀ R > 0, ∃ M, ∀ x (q : Eu n), ‖q‖ < R → |G x q| ≤ M := by
    intro R _
    obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
    refine ⟨B + |c| + |ε|, fun x q hq => ?_⟩
    have h1 := hB x q hq.le
    have h2 : |χ x| ≤ |ε| := by
      rw [abs_of_nonneg (hχ0 x)]
      exact (hχ1 x).trans (le_abs_self ε)
    have h3 := abs_sub (H x q) c
    have h4 := abs_add_le (H x q - c) (χ x)
    simp only [G]
    linarith
  have huc : ∀ R > 0, UniformContinuousOn (Function.uncurry G)
      (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := by
    intro R _
    rw [uniformContinuousOn_iff_restrict]
    have hH1 := (uniformContinuousOn_iff_restrict).1 (hH.uniformContinuousOn_ball R)
    have hχ1' : UniformContinuous (fun z : (Set.univ ×ˢ Metric.ball (0 : Eu n) R :
        Set (Eu n × Eu n)) => χ z.1.1) :=
      hχ_lip.uniformContinuous.comp (uniformContinuous_fst.comp uniformContinuous_subtype_val)
    exact ((uniformContinuous_id.sub uniformContinuous_const).comp hH1).add hχ1'
  have hconvG : ∀ x, ConvexOn ℝ Set.univ (G x) := by
    intro x
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have h := (hconv x).2 (mem_univ a) (mem_univ b) hs ht hst
    have hc : s * (c - χ x) + t * (c - χ x) = c - χ x := by
      rw [← add_mul, hst, one_mul]
    simp only [smul_eq_mul, G] at h ⊢
    nlinarith
  have key := isStaticViscositySubsolution_iff_ae_of_convex (K := K) (lam := 0) (H := G)
    (u := v) hbdd huc hconvG hv
  have hae' : ∀ᵐ x ∂volume, 0 * v x + G x (gradient v x) ≤ 0 := by
    filter_upwards [hae] with x hx
    simp only [zero_mul, zero_add, G]
    by_cases hxt : x ∈ thickening δ (closure U)
    · have := hx.2 (hthick hxt)
      have := hχ1 x
      linarith
    · rw [hχ_off x hxt]
      linarith [hx.1]
  have hsub := key.mpr hae'
  rw [isStaticViscositySubsolution_iff_of_isOpen hU]
  intro x hx p hp
  have := hsub.le_zero (mem_univ x) hp
  simp only [zero_mul, zero_add, G] at this
  rw [hχ_on x (subset_closure hx)] at this
  linarith

end PDEBase.HamiltonJacobi

end
