/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.LocalVectorRieszAux

/-!
# The functional `λ f = sup {|L g| : |g| ≤ f}`

Evans–Gariepy, revised edition, proof of Theorem 1.38, Steps 4 and 5 (Claim 3), printed
pp. 60–61. For a linear functional `L` on `C_c(X, ℝᵐ)` with local bounds, `lam L f` is a
positive additive homogeneous functional on `C_c(X, ℝ≥0)`; it is packaged as an
`ℝ≥0`-linear map `lamLinear L`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}

/-- The set of values `|L g|` over `g` dominated by `f`. -/
def lamSet (L : C_c(X, EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ) (f : X → ℝ) : Set ℝ :=
  {r | ∃ g : C_c(X, EuclideanSpace ℝ (Fin m)), (∀ x, ‖g x‖ ≤ f x) ∧ r = |L g|}

/-- The supremum of `|L g|` over `|g| ≤ f`, as a real number. -/
noncomputable def lamR (L : C_c(X, EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ) (f : X → ℝ) : ℝ :=
  sSup (lamSet L f)

section
variable (L : C_c(X, EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ)
  (hL : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(X, EuclideanSpace ℝ (Fin m)),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : X → EuclideanSpace ℝ (Fin m)) ⊆ K → L f ≤ C)

/-- A compactly supported nonnegative continuous function is bounded. -/
theorem exists_bound_nnreal (f : C_c(X, ℝ≥0)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, (f x : ℝ) ≤ M := by
  have hc : Continuous (fun x => (f x : ℝ)) := NNReal.continuous_coe.comp f.continuous
  have hs : HasCompactSupport (fun x => (f x : ℝ)) :=
    f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 => (r : ℝ)) (by simp)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun x => by
    have := hC x
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] at this
    exact this.trans (le_max_left _ _)⟩

include hL in
theorem lamSet_bddAbove (f : C_c(X, ℝ≥0)) :
    BddAbove (lamSet L (fun x => (f x : ℝ))) := by
  obtain ⟨C, -, hC⟩ := local_bound L hL f.hasCompactSupport.isCompact
  obtain ⟨M, hM0, hM⟩ := exists_bound_nnreal f
  refine ⟨C * M, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  refine hC g M hM0 (fun x => (hg x).trans (hM x)) ?_
  refine closure_mono ?_
  intro x hx
  simp only [Function.mem_support] at hx ⊢
  intro h0
  apply hx
  have := hg x
  simp only [h0, NNReal.coe_zero] at this
  have h0' : ‖g x‖ ≤ 0 := this
  simpa using h0'

/-- The part `(a / D) • g` of a field `g` dominated by `D`, where `a ≤ D`; it is `0` where
`D = 0`. Used to split `g` into pieces dominated by `a` and `D - a` (the book's `g_i`). -/
noncomputable def partField (a D : C_c(X, ℝ≥0)) (g : C_c(X, EuclideanSpace ℝ (Fin m)))
    (hg : ∀ x, ‖g x‖ ≤ D x) (hD : ∀ x, a x ≤ D x) : C_c(X, EuclideanSpace ℝ (Fin m)) where
  toFun x := if (D x : ℝ) = 0 then 0 else ((a x : ℝ) / (D x : ℝ)) • g x
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (D x : ℝ) = 0
    · have hgx : g x = 0 := by
        have := hg x
        rw [hx] at this
        simpa using this
      have hbd : ∀ y, ‖(if (D y : ℝ) = 0 then (0 : EuclideanSpace ℝ (Fin m))
          else ((a y : ℝ) / (D y : ℝ)) • g y)‖ ≤ ‖g y‖ := by
        intro y
        by_cases hy : (D y : ℝ) = 0
        · simp [hy]
        · simp only [hy, ite_false, norm_smul, Real.norm_eq_abs]
          have hDy : (0 : ℝ) < D y := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hy)
          have : |(a y : ℝ) / D y| ≤ 1 := by
            rw [abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hDy.le), div_le_one hDy]
            exact_mod_cast hD y
          calc |(a y : ℝ) / D y| * ‖g y‖ ≤ 1 * ‖g y‖ :=
                mul_le_mul_of_nonneg_right this (norm_nonneg _)
            _ = ‖g y‖ := one_mul _
      have hgt : Tendsto (fun y => ‖g y‖) (𝓝 x) (𝓝 0) := by
        have h := (g.continuous.tendsto x).norm
        simpa [hgx] using h
      have : Tendsto (fun y => (if (D y : ℝ) = 0 then (0 : EuclideanSpace ℝ (Fin m))
          else ((a y : ℝ) / (D y : ℝ)) • g y)) (𝓝 x) (𝓝 0) :=
        squeeze_zero_norm hbd hgt
      change Tendsto _ _ (𝓝 (if (D x : ℝ) = 0 then (0 : EuclideanSpace ℝ (Fin m))
          else ((a x : ℝ) / (D x : ℝ)) • g x))
      simpa [hx] using this
    · have hDc : Continuous (fun y => (D y : ℝ)) := NNReal.continuous_coe.comp D.continuous
      have hev : ∀ᶠ y in 𝓝 x, (D y : ℝ) ≠ 0 := hDc.continuousAt.eventually_ne hx
      have hac : Continuous (fun y => (a y : ℝ)) := NNReal.continuous_coe.comp a.continuous
      have hcont : ContinuousAt (fun y => ((a y : ℝ) / (D y : ℝ)) • g y) x :=
        ((hac.continuousAt.div hDc.continuousAt hx).smul g.continuous.continuousAt)
      refine hcont.congr ?_
      filter_upwards [hev] with y hy
      simp [hy]
  hasCompactSupport' := by
    refine HasCompactSupport.intro g.hasCompactSupport (fun x hx => ?_)
    have : g x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [this]

theorem partField_apply (a D : C_c(X, ℝ≥0)) (g : C_c(X, EuclideanSpace ℝ (Fin m)))
    (hg : ∀ x, ‖g x‖ ≤ D x) (hD : ∀ x, a x ≤ D x) (x : X) :
    partField a D g hg hD x = if (D x : ℝ) = 0 then 0 else ((a x : ℝ) / (D x : ℝ)) • g x := rfl

theorem norm_partField_le (a D : C_c(X, ℝ≥0)) (g : C_c(X, EuclideanSpace ℝ (Fin m)))
    (hg : ∀ x, ‖g x‖ ≤ D x) (hD : ∀ x, a x ≤ D x) (x : X) :
    ‖partField a D g hg hD x‖ ≤ a x := by
  rw [partField_apply]
  by_cases hx : (D x : ℝ) = 0
  · simp [hx]
  · simp only [hx, ite_false, norm_smul, Real.norm_eq_abs]
    have hDy : (0 : ℝ) < D x := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hx)
    rw [abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hDy.le), div_mul_eq_mul_div,
      div_le_iff₀ hDy]
    exact mul_le_mul_of_nonneg_left (hg x) (NNReal.coe_nonneg _)

theorem partField_add (a b : C_c(X, ℝ≥0)) (g : C_c(X, EuclideanSpace ℝ (Fin m)))
    (hg : ∀ x, ‖g x‖ ≤ (a + b) x) :
    partField a (a + b) g hg (fun x => by simp) + partField b (a + b) g hg (fun x => by simp)
      = g := by
  apply DFunLike.ext
  intro x
  simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, partField_apply,
    NNReal.coe_add]
  by_cases hx : (a x : ℝ) + b x = 0
  · have hgx : g x = 0 := by
      have := hg x
      simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, NNReal.coe_add, hx] at this
      simpa using this
    simp [hx, hgx]
  · simp only [hx, ite_false]
    rw [← add_smul, ← add_div, div_self hx, one_smul]

include hL in
theorem le_lamR {f : C_c(X, ℝ≥0)} {g : C_c(X, EuclideanSpace ℝ (Fin m))}
    (hg : ∀ x, ‖g x‖ ≤ f x) : |L g| ≤ lamR L (fun x => (f x : ℝ)) :=
  le_csSup (lamSet_bddAbove L hL f) ⟨g, hg, rfl⟩

theorem lamR_le {f : C_c(X, ℝ≥0)} {c : ℝ}
    (h : ∀ g : C_c(X, EuclideanSpace ℝ (Fin m)), (∀ x, ‖g x‖ ≤ f x) → |L g| ≤ c) :
    lamR L (fun x => (f x : ℝ)) ≤ c :=
  csSup_le ⟨|L 0|, 0, fun x => by simp, rfl⟩ (by rintro r ⟨g, hg, rfl⟩; exact h g hg)

include hL in
theorem lamR_nonneg (f : C_c(X, ℝ≥0)) : 0 ≤ lamR L (fun x => (f x : ℝ)) :=
  (abs_nonneg (L 0)).trans (le_lamR L hL (g := 0) (fun x => by simp))

theorem exists_pos_field {f : C_c(X, ℝ≥0)} {g : C_c(X, EuclideanSpace ℝ (Fin m))}
    (hg : ∀ x, ‖g x‖ ≤ f x) :
    ∃ g' : C_c(X, EuclideanSpace ℝ (Fin m)), (∀ x, ‖g' x‖ ≤ f x) ∧ L g' = |L g| := by
  rcases le_total 0 (L g) with h | h
  · exact ⟨g, hg, (abs_of_nonneg h).symm⟩
  · exact ⟨-g, fun x => by simpa using hg x, by rw [map_neg, abs_of_nonpos h]⟩

include hL in
theorem lamR_add (a b : C_c(X, ℝ≥0)) :
    lamR L (fun x => ((a + b) x : ℝ)) =
      lamR L (fun x => (a x : ℝ)) + lamR L (fun x => (b x : ℝ)) := by
  apply le_antisymm
  · refine lamR_le L (fun g hg => ?_)
    have hg' : ∀ x, ‖g x‖ ≤ (a + b) x := hg
    have e := partField_add a b g hg'
    have h1 := le_lamR L hL (norm_partField_le a (a + b) g hg' (fun x => by simp))
    have h2 := le_lamR L hL (norm_partField_le b (a + b) g hg' (fun x => by simp))
    calc |L g| = |L (partField a (a + b) g hg' (fun x => by simp) +
          partField b (a + b) g hg' (fun x => by simp))| := by rw [e]
      _ ≤ _ := by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have key : ∀ g1 g2 : C_c(X, EuclideanSpace ℝ (Fin m)),
        (∀ x, ‖g1 x‖ ≤ a x) → (∀ x, ‖g2 x‖ ≤ b x) →
        |L g1| + |L g2| ≤ lamR L (fun x => ((a + b) x : ℝ)) := by
      intro g1 g2 h1 h2
      obtain ⟨g1', h1', e1⟩ := exists_pos_field L h1
      obtain ⟨g2', h2', e2⟩ := exists_pos_field L h2
      have : ∀ x, ‖(g1' + g2') x‖ ≤ (a + b) x := fun x => by
        simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply, NNReal.coe_add]
        exact (norm_add_le _ _).trans (add_le_add (h1' x) (h2' x))
      have := le_lamR L hL this
      rw [map_add, e1, e2] at this
      exact (le_abs_self _).trans this
    have step : ∀ g2 : C_c(X, EuclideanSpace ℝ (Fin m)), (∀ x, ‖g2 x‖ ≤ b x) →
        lamR L (fun x => (a x : ℝ)) ≤ lamR L (fun x => ((a + b) x : ℝ)) - |L g2| := by
      intro g2 h2
      refine lamR_le L (fun g1 h1 => ?_)
      linarith [key g1 g2 h1 h2]
    have : lamR L (fun x => (b x : ℝ)) ≤
        lamR L (fun x => ((a + b) x : ℝ)) - lamR L (fun x => (a x : ℝ)) :=
      lamR_le L (fun g2 h2 => by linarith [step g2 h2])
    linarith

theorem lamR_zero_le : lamR L (fun x => ((0 : C_c(X, ℝ≥0)) x : ℝ)) ≤ 0 := by
  refine lamR_le L (fun g hg => ?_)
  have : g = 0 := by
    apply DFunLike.ext
    intro x
    have := hg x
    simp only [CompactlySupportedContinuousMap.coe_zero, Pi.zero_apply,
      NNReal.coe_zero] at this
    simpa using this
  simp [this]

include hL in
theorem lamR_smul (c : ℝ≥0) (f : C_c(X, ℝ≥0)) :
    lamR L (fun x => ((c • f) x : ℝ)) = c * lamR L (fun x => (f x : ℝ)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (0 : ℝ≥0) • f = 0 := zero_smul _ _
    rw [h0]
    have := lamR_zero_le L (X := X)
    have h2 := lamR_nonneg L hL (0 : C_c(X, ℝ≥0))
    simp only [NNReal.coe_zero, zero_mul]
    linarith
  · have hcpos : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.mpr hc
    apply le_antisymm
    · refine lamR_le L (fun g hg => ?_)
      have hg' : ∀ x, ‖(c : ℝ)⁻¹ • g x‖ ≤ f x := fun x => by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hcpos, inv_mul_le_iff₀ hcpos]
        have := hg x
        simpa [mul_comm] using this
      have h := le_lamR L hL (g := (c : ℝ)⁻¹ • g) (f := f) hg'
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hcpos] at h
      have := mul_le_mul_of_nonneg_left h hcpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
      exact this
    · have : lamR L (fun x => (f x : ℝ)) ≤ (c : ℝ)⁻¹ * lamR L (fun x => ((c • f) x : ℝ)) := by
        refine lamR_le L (fun g hg => ?_)
        have hg' : ∀ x, ‖(c : ℝ) • g x‖ ≤ (c • f) x := fun x => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
          simpa using mul_le_mul_of_nonneg_left (hg x) hcpos.le
        have h := le_lamR L hL (g := (c : ℝ) • g) (f := c • f) hg'
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hcpos] at h
        rw [le_inv_mul_iff₀ hcpos]
        linarith
      rw [le_inv_mul_iff₀ hcpos] at this
      linarith

/-- The functional `f ↦ sup {|L g| : |g| ≤ f}` as an `ℝ≥0`-linear map on `C_c(X, ℝ≥0)`. -/
noncomputable def lamLinear (hL : ∀ K : Set X, IsCompact K →
      ∃ C : ℝ, ∀ f : C_c(X, EuclideanSpace ℝ (Fin m)),
        (∀ x, ‖f x‖ ≤ 1) → tsupport (f : X → EuclideanSpace ℝ (Fin m)) ⊆ K → L f ≤ C) :
    C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := (lamR L (fun x => (f x : ℝ))).toNNReal
  map_add' a b := by
    rw [lamR_add L hL, Real.toNNReal_add (lamR_nonneg L hL a) (lamR_nonneg L hL b)]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (lamR_nonneg L hL f), lamR_smul L hL,
      Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg c) (lamR_nonneg L hL f))]

include hL in
theorem coe_lamLinear (f : C_c(X, ℝ≥0)) :
    ((lamLinear L hL f : ℝ≥0) : ℝ) = lamR L (fun x => (f x : ℝ)) :=
  Real.coe_toNNReal _ (lamR_nonneg L hL f)

end

end AnalysisBase.FunctionalAnalysis
