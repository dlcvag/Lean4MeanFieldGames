/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceLocalGreen
import AnalysisBase.BoundedVariation.DeformationTraceCover
import AnalysisBase.BoundedVariation.DeformationTracePairing
import AnalysisBase.BoundedVariation.DeformationTraceNormal

/-! # The trace of a field of bounded deformation on a Lipschitz domain

Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1, the global trace by a
partition of unity. Let `Ω` be bounded and open with Lipschitz boundary, `u` have symmetric
gradient `ε` on `Ω`. With a finite cover of `∂Ω` by charts (`BoundaryCover`), the local traces
`Γₖ` of `ηₖ u` (`exists_local_trace`) combine to `Γ = ∑ₖ χₖ Γₖ`, which is a Borel field with

* the bound `∫ |Γ| dS ≤ K (∫_Ω |u| + ∑ᵢⱼ |εᵢⱼ|)`, and
* the Gauss–Green formula `∫_Ω ½ (uᵢ ∂ⱼΦ + uⱼ ∂ᵢΦ) + ∫ Φ dεᵢⱼ = ∫ Φ ½ (Γᵢ νⱼ + Γⱼ νᵢ) dS`
  for every smooth `Φ` with compact support and every outer unit normal `ν`.

* `strainPairing_eq_zero_of_vanish_near_frontier`: the pairing only sees `Φ` near `∂Ω`.
* `exists_global_trace`: the global trace for a given boundary cover.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

noncomputable section

section Interior

variable {d : ℕ} {Ω : Set (E d)} {u : E d → E d} {ε : Fin d → Fin d → SignedMeasure (E d)}

/-- **The pairing only sees the test near the boundary.** If `Ψ` vanishes on a neighbourhood
`N` of `∂Ω`, then `Bᵢⱼ(Ψ) = 0`. -/
theorem strainPairing_eq_zero_of_vanish_near_frontier (hΩ : IsOpen Ω)
    (hε : HasBDDerivative Ω u ε) {N : Set (E d)} (hN : IsOpen N) (hfr : frontier Ω ⊆ N)
    {Ψ : E d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (h0 : ∀ x ∈ N, Ψ x = 0)
    (i j : Fin d) : strainPairing Ω u ε i j Ψ = 0 := by
  set K₁ := tsupport Ψ ∩ closure Ω with hK₁
  have hK₁c : IsCompact K₁ := hΨc.inter_right isClosed_closure
  have hts : tsupport Ψ ⊆ Nᶜ := by
    refine closure_minimal (fun x hx hxN => hx (h0 x hxN)) hN.isClosed_compl
  have hK₁Ω : K₁ ⊆ Ω := fun x hx => by
    by_contra hxΩ
    have hxf : x ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hx.2, hxΩ⟩
    exact hts hx.1 (hfr hxf)
  obtain ⟨θ, hθ, hθc, hθΩ, hθ1, -⟩ := exists_cutoff_of_compact hK₁c hΩ hK₁Ω
  have hf : ContDiff ℝ ∞ fun x => θ x * Ψ x := hθ.mul hΨ
  have hfc : HasCompactSupport fun x => θ x * Ψ x := hΨc.mul_left
  have hg : ContDiff ℝ ∞ fun x => (1 - θ x) * Ψ x := (contDiff_const.sub hθ).mul hΨ
  have hgc : HasCompactSupport fun x => (1 - θ x) * Ψ x := hΨc.mul_left
  have h1 : strainPairing Ω u ε i j (fun x => θ x * Ψ x) = 0 :=
    strainPairing_eq_zero_of_tsupport_subset hε hf hfc
      ((tsupport_mul_subset_left).trans hθΩ) i j
  have h2 : strainPairing Ω u ε i j (fun x => (1 - θ x) * Ψ x) = 0 :=
    strainPairing_eq_zero_of_eqOn_zero hΩ hε (fun x hx => by
      by_cases hΨx : Ψ x = 0
      · simp [hΨx]
      · have : x ∈ K₁ := ⟨subset_tsupport _ hΨx, subset_closure hx⟩
        simp [hθ1 x this]) i j
  have h3 := strainPairing_add hε hf hfc hg hgc i j
  have h4 : (fun y => θ y * Ψ y + (1 - θ y) * Ψ y) = Ψ := funext fun y => by ring
  rw [h4] at h3
  rw [h3, h1, h2, add_zero]

end Interior

section Boundary

variable {n : ℕ}

/-- The surface integrand of the Green formula is integrable. -/
theorem integrable_boundary_pairing {σ : Measure (E (n + 1))} {g ν : E (n + 1) → E (n + 1)}
    {Φ : E (n + 1) → ℝ} (hgm : Measurable g) (hg : Integrable g σ) (hνm : Measurable ν)
    (hνn : ∀ᵐ x ∂σ, ‖ν x‖ = 1) (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B)
    (i j : Fin (n + 1)) :
    Integrable (fun x => Φ x * ((g x i * ν x j + g x j * ν x i) / 2)) σ := by
  have hco : ∀ (h : E (n + 1) → E (n + 1)), Measurable h → ∀ k : Fin (n + 1),
      Measurable fun x => h x k := fun h hh k =>
    (EuclideanSpace.proj k : E (n + 1) →L[ℝ] ℝ).continuous.measurable.comp hh
  refine Integrable.mono' (hg.norm.const_mul B) ?_ ?_
  · exact (hΦ.measurable.mul ((((hco g hgm i).mul (hco ν hνm j)).add
      ((hco g hgm j).mul (hco ν hνm i))).div_const 2)).aestronglyMeasurable
  · filter_upwards [hνn] with x hx
    have hgi : |g x i| ≤ ‖g x‖ := by simpa using PiLp.norm_apply_le (g x) i
    have hgj : |g x j| ≤ ‖g x‖ := by simpa using PiLp.norm_apply_le (g x) j
    have hνi : |ν x i| ≤ 1 := by simpa [hx] using PiLp.norm_apply_le (ν x) i
    have hνj : |ν x j| ≤ 1 := by simpa [hx] using PiLp.norm_apply_le (ν x) j
    have h1 : |(g x i * ν x j + g x j * ν x i) / 2| ≤ ‖g x‖ := by
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul hgi hνj (abs_nonneg _) (norm_nonneg _),
        mul_le_mul hgj hνi (abs_nonneg _) (norm_nonneg _)]
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hB x) h1 (abs_nonneg _) ((norm_nonneg _).trans (hB x))

/-- **The global trace** of a field of bounded deformation on a bounded Lipschitz domain, for a
given cover of the boundary by charts. -/
theorem exists_global_trace {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) (C : BoundaryCover Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : E (n + 1) → E (n + 1)}
      {ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))}, HasBDDerivative Ω u ε →
      ∃ Γ : E (n + 1) → E (n + 1), Measurable Γ ∧
        ∫⁻ x, ENNReal.ofReal ‖Γ x‖ ∂Sobolev.boundaryMeasure Ω ≤
          ENNReal.ofReal (K * ((∫ x in Ω, ‖u x‖) + strainMass ε)) ∧
        Integrable Γ (Sobolev.boundaryMeasure Ω) ∧
        (ContinuousOn u (closure Ω) → Γ =ᵐ[Sobolev.boundaryMeasure Ω] u) ∧
        ∀ {ν : E (n + 1) → E (n + 1)}, IsOuterUnitNormal Ω ν →
          ∀ {Φ : E (n + 1) → ℝ}, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → ∀ i j : Fin (n + 1),
            strainPairing Ω u ε i j Φ =
              ∫ x, Φ x * ((Γ x i * ν x j + Γ x j * ν x i) / 2)
                ∂Sobolev.boundaryMeasure Ω := by
  classical
  choose K hK0 hK using fun k => exists_local_trace (C.c k) (C.η_smooth k) (C.η_compact k)
  refine ⟨∑ k, K k, Finset.sum_nonneg fun k _ => hK0 k, ?_⟩
  intro u ε hε
  set σ := Sobolev.boundaryMeasure Ω with hσ
  have hfin := Sobolev.isFiniteMeasure_boundaryMeasure hΩ hb hL
  have hloc := fun k => hK k hΩ (C.fits k) (C.η_sub k) hε
  choose Γk hΓm hΓs hΓb hΓa hΓg using hloc
  set J := ∫ x in Ω, ‖u x‖ with hJ
  set S := strainMass ε with hS
  have hJ0 : 0 ≤ J := setIntegral_nonneg hΩ.measurableSet fun _ _ => norm_nonneg _
  have hS0 := strainMass_nonneg ε
  set Γ : E (n + 1) → E (n + 1) := fun x => ∑ k, C.χ k x • Γk k x with hΓ
  have hΓmeas : Measurable Γ :=
    Finset.measurable_sum _ fun k _ => (C.χ_smooth k).continuous.measurable.smul (hΓm k)
  -- the bound
  have hbound : ∫⁻ x, ENNReal.ofReal ‖Γ x‖ ∂σ ≤
      ENNReal.ofReal ((∑ k, K k) * (J + S)) := by
    have h1 : ∀ x, ENNReal.ofReal ‖Γ x‖ ≤ ∑ k, ENNReal.ofReal ‖Γk k x‖ := fun x => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (C.χ_nonneg k x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (C.χ_le_one k x)
    calc ∫⁻ x, ENNReal.ofReal ‖Γ x‖ ∂σ ≤ ∫⁻ x, ∑ k, ENNReal.ofReal ‖Γk k x‖ ∂σ :=
          lintegral_mono h1
      _ = ∑ k, ∫⁻ x, ENNReal.ofReal ‖Γk k x‖ ∂σ :=
          lintegral_finsetSum _ fun k _ => (hΓm k).norm.ennreal_ofReal
      _ ≤ ∑ k, ENNReal.ofReal (K k * (J + S)) := Finset.sum_le_sum fun k _ => hΓb k
      _ = ENNReal.ofReal ((∑ k, K k) * (J + S)) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
            (fun k _ => mul_nonneg (hK0 k) (add_nonneg hJ0 hS0))]
  have hΓi : ∀ k, Integrable (Γk k) σ := fun k => by
    refine ⟨(hΓm k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact (hΓb k).trans_lt ENNReal.ofReal_lt_top
  have hΓint : Integrable Γ σ := by
    refine ⟨hΓmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  have hagree : ContinuousOn u (closure Ω) → Γ =ᵐ[σ] u := by
    intro hcu
    have hfr : ∀ᵐ x ∂σ, x ∈ frontier Ω := ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [ae_all_iff.2 fun k => hΓa k hcu, hfr] with x hx hxf
    have hχη : ∀ k, C.χ k x * C.η k x = C.χ k x := fun k => by
      by_cases hk : x ∈ tsupport (C.χ k)
      · rw [C.η_one k x hk, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hk]; simp
    have : Γ x = (∑ k, C.χ k x) • u x := by
      simp only [hΓ, hx, smul_smul, Finset.sum_smul, hχη]
    rw [this, C.sum_eq_one x (C.frontier_sub hxf), one_smul]
  refine ⟨Γ, hΓmeas, hbound, hΓint, hagree, ?_⟩
  intro ν hν Φ hΦ hΦc i j
  have hνfit := fun k => IsOuterUnitNormal.ae_eq_outwardNormal hΩ hb hL hν (C.fits k)
  obtain ⟨BΦ, hBΦ⟩ := hΦ.continuous.norm.bounded_above_of_compact_support hΦc.norm
  have hBΦ' : ∀ x, ‖Φ x‖ ≤ BΦ := fun x => by simpa using hBΦ x
  -- the pieces of the test function
  have hFs : ∀ k, ContDiff ℝ ∞ fun x => C.χ k x * Φ x := fun k => (C.χ_smooth k).mul hΦ
  have hFc : ∀ k, HasCompactSupport fun x => C.χ k x * Φ x := fun k => hΦc.mul_left
  obtain ⟨hS1, hS2, hS3⟩ := strainPairing_finsetSum hε Finset.univ hFs hFc i j
  have hΦ₀ : ContDiff ℝ ∞ fun x => Φ x - ∑ k, C.χ k x * Φ x := hΦ.sub hS1
  have hΦ₀c : HasCompactSupport fun x => Φ x - ∑ k, C.χ k x * Φ x := hΦc.sub hS2
  have hzero : strainPairing Ω u ε i j (fun x => Φ x - ∑ k, C.χ k x * Φ x) = 0 :=
    strainPairing_eq_zero_of_vanish_near_frontier hΩ hε C.N_open C.frontier_sub hΦ₀ hΦ₀c
      (fun x hx => by simp [← Finset.sum_mul, C.sum_eq_one x hx]) i j
  have hsplit : strainPairing Ω u ε i j Φ =
      ∑ k, strainPairing Ω u ε i j (fun x => C.χ k x * Φ x) := by
    have h := strainPairing_add hε hS1 hS2 hΦ₀ hΦ₀c i j
    have h4 : (fun y => (∑ k, C.χ k y * Φ y) + (Φ y - ∑ k, C.χ k y * Φ y)) = Φ :=
      funext fun y => by ring
    rw [h4, hzero, hS3] at h
    linarith
  rw [hsplit]
  -- each piece
  have hpiece : ∀ k, strainPairing Ω u ε i j (fun x => C.χ k x * Φ x) =
      ∫ x, Φ x * (((C.χ k x • Γk k x) i * ν x j + (C.χ k x • Γk k x) j * ν x i) / 2) ∂σ := by
    intro k
    have hsub : tsupport (fun x => C.χ k x * Φ x) ⊆ ball (C.x₀ k) (C.c k).radius :=
      (tsupport_mul_subset_left).trans (C.χ_sub k)
    have h1 := hΓg k (hFs k) (hFc k) hsub i j
    have h2 : (fun x => C.η k x * (C.χ k x * Φ x)) = fun x => C.χ k x * Φ x := by
      funext x
      by_cases hx : x ∈ tsupport (C.χ k)
      · rw [C.η_one k x hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx]; simp
    rw [h2] at h1
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hνfit k] with x hx
    by_cases hxb : x ∈ ball (C.x₀ k) (C.c k).radius
    · rw [hx hxb]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    · have : C.χ k x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxb (C.χ_sub k h)
      simp [this]
  have hχΓm : ∀ k, Measurable fun x => C.χ k x • Γk k x := fun k =>
    (C.χ_smooth k).continuous.measurable.smul (hΓm k)
  have hχΓi : ∀ k, Integrable (fun x => C.χ k x • Γk k x) σ := fun k => by
    refine Integrable.mono' (hΓi k).norm (hχΓm k).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (C.χ_nonneg k x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (C.χ_le_one k x)
  simp_rw [hpiece]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    have hG : ∀ m : Fin (n + 1), Γ x m = ∑ k, (C.χ k x • Γk k x) m := fun m => by
      simp [hΓ]
    rw [hG i, hG j, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  · intro k _
    exact integrable_boundary_pairing (hχΓm k) (hχΓi k) hν.1 hν.2.1 hΦ.continuous hBΦ' i j

end Boundary

end

end AnalysisBase.BoundedVariation
