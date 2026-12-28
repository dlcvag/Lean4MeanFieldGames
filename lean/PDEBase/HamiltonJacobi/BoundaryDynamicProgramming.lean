/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Interface.AbsolutelyContinuousCurves
import PDEBase.HamiltonJacobi.BoundaryDomain
import PDEBase.HamiltonJacobi.BoundaryValueFunction
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Paths

/-!
# Dynamic programming for the boundary value function

These are preliminary facts for the dynamic programming argument for Tran's Theorem E.3
(`appendix-boundary-value.tex`, lines 133–148). A time shift preserves local absolute
continuity and the constraint on the path. Finite discounted action remains finite after
the shift, and splits into its initial interval and the discounted action of the shifted path.

The action splitting follows the change of variables used in
`PDEBase.Control.DiscountedValue`, with integrability assumed for the particular path.
No bound on its velocity or on the running cost is imposed. Concatenation preserves the
closed-domain constraint, local absolute continuity and finite action. These facts prove
the dynamic programming identity as a greatest lower bound over the challenge's full
finite-action path class. Boundedness below is supplied by `BoundaryValueFunction`.
-/

set_option autoImplicit false

open Set MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- Translation of the time interval preserves absolute continuity of a finite dimensional
path. The proof uses the existing integral representation of an absolutely continuous path. -/
theorem boundaryPath_absolutelyContinuous_translate {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b t : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun s => γ (s + t)) (a - t) (b - t) := by
  have hi := PDEBase.Interface.intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hγ
  have his := hi.comp_add_right t
  have hp := PDEBase.Interface.absolutelyContinuousOnInterval_intervalIntegral his
    (left_mem_uIcc : a - t ∈ uIcc (a - t) (b - t))
  have ha : AbsolutelyContinuousOnInterval
      (fun s => γ a + ∫ r in (a - t)..s, deriv γ (r + t)) (a - t) (b - t) :=
    (LipschitzWith.const (γ a)).lipschitzOnWith.absolutelyContinuousOnInterval.add hp
  apply ha.congr
  intro s hs
  have hs' : a - t ≤ s ∧ s ≤ b - t := by
    simpa [uIcc_of_le (sub_le_sub_right hab t)] using hs
  have hseg : AbsolutelyContinuousOnInterval γ a (s + t) := hγ.mono (by
    rw [uIcc_of_le (by linarith : a ≤ s + t), uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl (by linarith))
  change γ a + (∫ r in (a - t)..s, deriv γ (r + t)) = γ (s + t)
  rw [intervalIntegral.integral_comp_add_right, sub_add_cancel,
    PDEBase.Interface.integral_deriv_eq_sub_of_absolutelyContinuousOnInterval hseg]
  abel

/-- Restarting a locally absolutely continuous path at a nonnegative time preserves
local absolute continuity. This uses the existing fundamental theorem of calculus interface. -/
theorem boundaryPath_absolutelyContinuous_shift {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ T, 0 < T → AbsolutelyContinuousOnInterval (fun s => γ (s + t)) 0 T := by
  intro T hT
  have hfull := hγ (T + t) (by linarith)
  have hac : AbsolutelyContinuousOnInterval γ t (T + t) := hfull.mono (by
    rw [uIcc_of_le (by linarith : t ≤ T + t), uIcc_of_le (by linarith : 0 ≤ T + t)]
    exact Icc_subset_Icc ht le_rfl)
  have hi := PDEBase.Interface.intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hac
  have his : IntervalIntegrable (fun s => deriv γ (s + t)) volume 0 T := by
    simpa using hi.comp_add_right t
  have hp := PDEBase.Interface.absolutelyContinuousOnInterval_intervalIntegral his
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 T)
  have ha : AbsolutelyContinuousOnInterval
      (fun s => γ t + ∫ r in (0 : ℝ)..s, deriv γ (r + t)) 0 T :=
    (LipschitzWith.const (γ t)).lipschitzOnWith.absolutelyContinuousOnInterval.add hp
  apply ha.congr
  intro s hs
  have hs' : 0 ≤ s ∧ s ≤ T := by simpa [uIcc_of_le hT.le] using hs
  have hseg : AbsolutelyContinuousOnInterval γ t (s + t) := hac.mono (by
    rw [uIcc_of_le (by linarith : t ≤ s + t), uIcc_of_le (by linarith : t ≤ T + t)]
    exact Icc_subset_Icc le_rfl (by linarith))
  change γ t + (∫ r in (0 : ℝ)..s, deriv γ (r + t)) = γ (s + t)
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    PDEBase.Interface.integral_deriv_eq_sub_of_absolutelyContinuousOnInterval hseg]
  abel

/-- A restarted path still takes all its nonnegative-time values in the closed domain. -/
theorem boundaryPath_mem_closure_shift {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ closure U) {t : ℝ} (ht : 0 ≤ t) :
    ∀ s, 0 ≤ s → γ (s + t) ∈ closure U := by
  intro s hs
  exact hγ (s + t) (add_nonneg hs ht)

/-- Translation takes an integrable tail to an integrable function on the positive half-line. -/
private theorem boundary_integrableOn_translate {f : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Ici t)) : IntegrableOn (fun s => f (s + t)) (Ici 0) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) t).integrableOn_comp_preimage
    (MeasurableEquiv.addRight t).measurableEmbedding |>.mpr hf
  have heq : (fun s : ℝ => s + t) ⁻¹' Ici t = Ici 0 := by
    ext s
    simp
  simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, heq] using h

/-- An integrable discounted running cost has an integrable discounted tail after restarting. -/
theorem boundary_discounted_integrable_shift {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => Real.exp (-s) * f s) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => Real.exp (-s) * f (s + t)) (Ici 0) := by
  have htail := boundary_integrableOn_translate (hf.mono_set (Ici_subset_Ici.mpr ht))
  have hmul := htail.const_mul (Real.exp t)
  have heq : (fun s => Real.exp t * (Real.exp (-(s + t)) * f (s + t))) =
      (fun s => Real.exp (-s) * f (s + t)) := by
    funext s
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq] at hmul
  exact hmul

/-- Split a finite discounted running cost at a nonnegative time. -/
theorem boundary_discounted_integral_split {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => Real.exp (-s) * f s) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ici (0 : ℝ), Real.exp (-s) * f s) =
      (∫ s in (0 : ℝ)..t, Real.exp (-s) * f s) +
        Real.exp (-t) * ∫ s in Ici (0 : ℝ), Real.exp (-s) * f (s + t) := by
  let q : ℝ → ℝ := fun s => Real.exp (-s) * f s
  have hq : IntegrableOn q (Ioi 0) := hf.mono_set Ioi_subset_Ici_self
  have hsplit : (∫ s in Ici (0 : ℝ), q s) =
      (∫ s in (0 : ℝ)..t, q s) + ∫ s in Ioi t, q s := by
    rw [integral_Ici_eq_integral_Ioi, ← Ioc_union_Ioi_eq_Ioi ht,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hq.mono_set Ioc_subset_Ioi_self) (hq.mono_set (Ioi_subset_Ioi ht)),
      intervalIntegral.integral_of_le ht]
  have hshift : (∫ s in Ioi t, q s) = ∫ s in Ioi (0 : ℝ), q (s + t) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (indicator (Ioi t) q) t]
    congr 1
    funext s
    by_cases hs : 0 < s
    · simp [hs, show t < s + t by linarith]
    · simp [hs, show ¬ t < s + t by linarith]
  rw [hsplit, hshift, integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with s
  dsimp [q]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The challenge's finite-action condition is preserved by a time shift. Translation
commutes with `deriv`, including at points where the derivative takes its default value. -/
theorem boundary_discountedAction_integrable_shift {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ (s + t))
      (-deriv (fun r => γ (r + t)) s)) (Ici 0) := by
  simpa only [deriv_comp_add_const] using boundary_discounted_integrable_shift hγ ht

/-- The discounted action of a finite-action path is its initial action plus the
discounted action of its restarted path. -/
theorem boundary_discountedAction_split {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ici (0 : ℝ), Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) =
      (∫ s in (0 : ℝ)..t, Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * ∫ s in Ici (0 : ℝ),
          Real.exp (-s) * lagrangianOfHamiltonian H (γ (s + t))
            (-deriv (fun r => γ (r + t)) s) := by
  simpa only [deriv_comp_add_const] using boundary_discounted_integral_split hγ ht

/-- Concatenation of two locally absolutely continuous paths is locally absolutely
continuous when the second path starts at the first path's joining point. -/
theorem boundaryPath_absolutelyContinuous_concat {n : ℕ}
    {γ σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T)
    (hσ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval σ 0 T)
    {t : ℝ} (ht : 0 ≤ t) (hjoin : γ t = σ 0) :
    ∀ T, 0 < T →
      AbsolutelyContinuousOnInterval (concatPath γ (fun s => σ (s - t)) t) 0 T := by
  intro T hT
  by_cases hTt : T ≤ t
  · apply (hγ T hT).congr
    intro s hs
    have hsT : s ≤ T := (uIcc_of_le hT.le ▸ hs).2
    exact (concatPath_apply_left γ (fun s => σ (s - t)) (hsT.trans hTt)).symm
  · have htT : t < T := lt_of_not_ge hTt
    have hγt : AbsolutelyContinuousOnInterval γ 0 t := by
      by_cases ht0 : t = 0
      · subst t
        exact AbsolutelyContinuousOnInterval.refl γ 0
      · exact hγ t (lt_of_le_of_ne ht (Ne.symm ht0))
    have htail : AbsolutelyContinuousOnInterval (fun s => σ (s - t)) t T := by
      have hshift := boundaryPath_absolutelyContinuous_translate
        (a := 0) (b := T - t) (t := -t) (by linarith : 0 ≤ T - t)
        (hσ (T - t) (by linarith))
      simpa [sub_eq_add_neg, add_assoc] using hshift
    have hT_eq : t + (T - t) = T := by ring
    have htail' : AbsolutelyContinuousOnInterval (fun s => σ (s - t)) t (t + (T - t)) := by
      simpa only [hT_eq] using htail
    have hcat := absolutelyContinuousOnInterval_concatPath ht (sub_nonneg.mpr htT.le)
      hγt htail' (by simpa using hjoin)
    simpa only [hT_eq] using hcat

/-- Concatenation preserves the closed-domain constraint. -/
theorem boundaryPath_mem_closure_concat {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {γ σ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ closure U)
    (hσ : ∀ s, 0 ≤ s → σ s ∈ closure U) (t : ℝ) :
    ∀ s, 0 ≤ s → concatPath γ (fun r => σ (r - t)) t s ∈ closure U := by
  intro s hs
  by_cases hst : s ≤ t
  · rw [concatPath_apply_left _ _ hst]
    exact hγ s hs
  · rw [concatPath_apply_right _ _ (lt_of_not_ge hst)]
    exact hσ (s - t) (sub_nonneg.mpr (lt_of_not_ge hst).le)

/-- Joining two finite discounted actions preserves integrability and adds their costs,
with the second action discounted by the joining time. Only the initial piece on `(0, t]`
has to be integrable. Equality at the joining point is
irrelevant to this integral identity; it is required separately for absolute continuity. -/
theorem boundary_discountedAction_concat {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ σ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hγint : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ioc 0 t))
    (hσint : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (σ s) (-deriv σ s)) (Ici 0))
    (ht : 0 ≤ t) :
    IntegrableOn
      (fun s => Real.exp (-s) *
        lagrangianOfHamiltonian H (concatPath γ (fun r => σ (r - t)) t s)
          (-deriv (concatPath γ (fun r => σ (r - t)) t) s)) (Ici 0) ∧
      (∫ s in Ici (0 : ℝ), Real.exp (-s) *
        lagrangianOfHamiltonian H (concatPath γ (fun r => σ (r - t)) t s)
          (-deriv (concatPath γ (fun r => σ (r - t)) t) s)) =
        (∫ s in (0 : ℝ)..t,
          Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * ∫ s in Ici (0 : ℝ),
          Real.exp (-s) * lagrangianOfHamiltonian H (σ s) (-deriv σ s) := by
  let η : ℝ → EuclideanSpace ℝ (Fin n) := fun s => σ (s - t)
  let ζ : ℝ → EuclideanSpace ℝ (Fin n) := concatPath γ η t
  have hpreimage : (fun s : ℝ => s - t) ⁻¹' Ici 0 = Ici t := by
    ext s
    change (0 ≤ s + -t ↔ t ≤ s)
    constructor <;> intro h <;> linarith
  have htranslated :=
    (measurePreserving_add_right (volume : Measure ℝ) (-t)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (-t)).measurableEmbedding |>.mpr hσint
  have htranslated' : IntegrableOn
      (fun s => Real.exp (-(s - t)) *
        lagrangianOfHamiltonian H (σ (s - t)) (-deriv σ (s - t))) (Ici t) := by
    simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, hpreimage, ← sub_eq_add_neg] using
        htranslated
  have htail : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (η s) (-deriv η s))
      (Ici t) := by
    have hmul := htranslated'.const_mul (Real.exp (-t))
    have heq : (fun s => Real.exp (-t) * (Real.exp (-(s - t)) *
        lagrangianOfHamiltonian H (σ (s - t)) (-deriv σ (s - t)))) =
        (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (η s) (-deriv η s)) := by
      funext s
      dsimp [η]
      rw [deriv_comp_sub_const, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq] at hmul
    exact hmul
  have haeleft :
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
        =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [(volume : Measure ℝ).ae_ne t] with s hne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hne
    dsimp [ζ]
    rw [concatPath_apply_left γ η hst.le, deriv_concatPath_left γ η hst]
  have hleft : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s))
      (Ioc 0 t) :=
    hγint.congr_fun_ae haeleft
  have hright : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s))
      (Ioi t) := by
    apply (htail.mono_set Ioi_subset_Ici_self).congr_fun _ measurableSet_Ioi
    intro s hs
    dsimp [ζ]
    rw [concatPath_apply_right γ η hs, deriv_concatPath_right γ η hs]
  have hζint : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s))
      (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi, ← Ioc_union_Ioi_eq_Ioi ht]
    exact hleft.union hright
  refine ⟨hζint, ?_⟩
  change (∫ s in Ici (0 : ℝ),
      Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s)) = _
  rw [boundary_discounted_integral_split hζint ht]
  congr 1
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne t] with s hne hs
    rw [uIoc_of_le ht] at hs
    have hst : s < t := lt_of_le_of_ne hs.2 hne
    dsimp [ζ]
    rw [concatPath_apply_left γ η hst.le, deriv_concatPath_left γ η hst]
  · congr 1
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hst : t < s + t := by change 0 < s at hs; linarith
    dsimp [ζ]
    rw [concatPath_apply_right γ η hst, deriv_concatPath_right γ η hst]
    dsimp [η]
    rw [deriv_comp_sub_const, add_sub_cancel_right]

/-- Replacing the tail of a finite-action path by the value at its endpoint can only
reduce its split cost. This is the direct inequality in the dynamic programming argument. -/
theorem boundaryDiscountedValue_run_add_le_action {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγU : ∀ s, 0 ≤ s → γ s ∈ closure U)
    (hγac : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T)
    (hγint : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (boundaryDiscountedCosts U H (γ t))) :
    (∫ s in (0 : ℝ)..t, Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * boundaryDiscountedValue U H (γ t) ≤
      ∫ s in Ici (0 : ℝ), Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s) := by
  have htail : (∫ s in Ici (0 : ℝ),
      Real.exp (-s) * lagrangianOfHamiltonian H (γ (s + t))
        (-deriv (fun r => γ (r + t)) s)) ∈ boundaryDiscountedCosts U H (γ t) := by
    refine ⟨fun s => γ (s + t), by simp, boundaryPath_mem_closure_shift hγU ht,
      boundaryPath_absolutelyContinuous_shift hγac ht,
      boundary_discountedAction_integrable_shift hγint ht, rfl⟩
  have hval : boundaryDiscountedValue U H (γ t) ≤ ∫ s in Ici (0 : ℝ),
      Real.exp (-s) * lagrangianOfHamiltonian H (γ (s + t))
        (-deriv (fun r => γ (r + t)) s) := csInf_le hbdd htail
  rw [boundary_discountedAction_split hγint ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hval (Real.exp_pos _).le)

/-- A suitable admissible path has Bellman cost below the value plus any prescribed
positive error. This is the approximation direction of dynamic programming;
the converse follows below from concatenation. -/
theorem boundaryDiscountedValue_exists_bellman_lt {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
      (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
      (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
      IntegrableOn
        (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ici 0) ∧
      (∫ s in (0 : ℝ)..t,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * boundaryDiscountedValue U H (γ t) <
          boundaryDiscountedValue U H x + ε := by
  obtain ⟨A, ⟨γ, hγ0, hγU, hγac, hγint, hA⟩, _, hlt⟩ :=
    boundaryDiscountedValue_exists_cost_lt hx (hbdd x hx) hε
  refine ⟨γ, hγ0, hγU, hγac, hγint, ?_⟩
  apply (boundaryDiscountedValue_run_add_le_action hγU hγac hγint ht
    (hbdd (γ t) (hγU t ht))).trans_lt
  simpa only [hA] using hlt

/-- Following a finite-action path for a fixed time and then restarting optimally gives
an upper bound for the value at its starting point. The proof glues arbitrary finite
continuations and applies the greatest-lower-bound property at the joining point. -/
theorem boundaryDiscountedValue_le_run_add_value {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγU : ∀ s, 0 ≤ s → γ s ∈ closure U)
    (hγac : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T)
    (hγint : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    boundaryDiscountedValue U H (γ 0) ≤
      (∫ s in (0 : ℝ)..t,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * boundaryDiscountedValue U H (γ t) := by
  let a : ℝ := ∫ s in (0 : ℝ)..t,
    Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)
  have hc : 0 < Real.exp (-t) := Real.exp_pos _
  have hbound : (boundaryDiscountedValue U H (γ 0) - a) / Real.exp (-t) ≤
      boundaryDiscountedValue U H (γ t) := by
    apply (boundaryDiscountedValue_isGLB (hγU t ht) (hbdd (γ t) (hγU t ht))).2
    rintro A ⟨σ, hσ0, hσU, hσac, hσint, hA⟩
    let ζ : ℝ → EuclideanSpace ℝ (Fin n) :=
      concatPath γ (fun s => σ (s - t)) t
    have hcost := boundary_discountedAction_concat
      (hγint.mono_set (show Ioc 0 t ⊆ Ici 0 from fun _ hs => hs.1.le)) hσint ht
    have hmem : (∫ s in Ici (0 : ℝ),
        Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s)) ∈
        boundaryDiscountedCosts U H (γ 0) := by
      refine ⟨ζ, ?_, boundaryPath_mem_closure_concat hγU hσU t,
        boundaryPath_absolutelyContinuous_concat hγac hσac ht hσ0.symm,
        hcost.1, rfl⟩
      exact concatPath_apply_left γ (fun s => σ (s - t)) ht
    have hval : boundaryDiscountedValue U H (γ 0) ≤
        ∫ s in Ici (0 : ℝ),
          Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s) :=
      csInf_le (hbdd (γ 0) (hγU 0 le_rfl)) hmem
    change boundaryDiscountedValue U H (γ 0) ≤
      ∫ s in Ici (0 : ℝ), Real.exp (-s) *
        lagrangianOfHamiltonian H (concatPath γ (fun r => σ (r - t)) t s)
          (-deriv (concatPath γ (fun r => σ (r - t)) t) s) at hval
    rw [hcost.2, ← hA] at hval
    apply (div_le_iff₀ hc).mpr
    dsimp [a]
    nlinarith
  have hscaled := (div_le_iff₀ hc).mp hbound
  change boundaryDiscountedValue U H (γ 0) ≤
    a + Real.exp (-t) * boundaryDiscountedValue U H (γ t)
  nlinarith

/-- Concatenation of a path that is absolutely continuous on `[0, t]` only with a locally
absolutely continuous path starting at its endpoint is locally absolutely continuous. -/
theorem boundaryPath_absolutelyContinuous_concat_segment {n : ℕ}
    {γ σ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (hγt : AbsolutelyContinuousOnInterval γ 0 t)
    (hσ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval σ 0 T) (hjoin : γ t = σ 0) :
    ∀ T, 0 < T →
      AbsolutelyContinuousOnInterval (concatPath γ (fun s => σ (s - t)) t) 0 T := by
  intro T hT
  by_cases hTt : T ≤ t
  · apply (hγt.mono (by
      rw [uIcc_of_le hT.le, uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hTt)).congr
    intro s hs
    have hsT : s ≤ T := (uIcc_of_le hT.le ▸ hs).2
    exact (concatPath_apply_left γ (fun s => σ (s - t)) (hsT.trans hTt)).symm
  · have htT : t < T := lt_of_not_ge hTt
    have htail : AbsolutelyContinuousOnInterval (fun s => σ (s - t)) t T := by
      have hshift := boundaryPath_absolutelyContinuous_translate
        (a := 0) (b := T - t) (t := -t) (by linarith : 0 ≤ T - t)
        (hσ (T - t) (by linarith))
      simpa [sub_eq_add_neg, add_assoc] using hshift
    have hT_eq : t + (T - t) = T := by ring
    have htail' : AbsolutelyContinuousOnInterval (fun s => σ (s - t)) t (t + (T - t)) := by
      simpa only [hT_eq] using htail
    have hcat := absolutelyContinuousOnInterval_concatPath ht (sub_nonneg.mpr htT.le)
      hγt htail' (by simpa using hjoin)
    simpa only [hT_eq] using hcat

/-- Following a path that is only given on `[0, t]` (absolutely continuous, in the closed
domain, with integrable discounted action there) and then restarting optimally gives an upper
bound for the value at its starting point. This is the form used for short connectors. -/
theorem boundaryDiscountedValue_le_segment_add_value {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (hγU : ∀ s ∈ Icc 0 t, γ s ∈ closure U)
    (hγac : AbsolutelyContinuousOnInterval γ 0 t)
    (hγint : IntegrableOn
      (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ioc 0 t)) :
    boundaryDiscountedValue U H (γ 0) ≤
      (∫ s in (0 : ℝ)..t,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * boundaryDiscountedValue U H (γ t) := by
  let a : ℝ := ∫ s in (0 : ℝ)..t,
    Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)
  have hγ0 : γ 0 ∈ closure U := hγU 0 ⟨le_rfl, ht⟩
  have hγt' : γ t ∈ closure U := hγU t ⟨ht, le_rfl⟩
  have hc : 0 < Real.exp (-t) := Real.exp_pos _
  have hbound : (boundaryDiscountedValue U H (γ 0) - a) / Real.exp (-t) ≤
      boundaryDiscountedValue U H (γ t) := by
    apply (boundaryDiscountedValue_isGLB hγt' (hbdd (γ t) hγt')).2
    rintro A ⟨σ, hσ0, hσU, hσac, hσint, hA⟩
    let ζ : ℝ → EuclideanSpace ℝ (Fin n) :=
      concatPath γ (fun s => σ (s - t)) t
    have hcost := boundary_discountedAction_concat hγint hσint ht
    have hζU : ∀ s, 0 ≤ s → ζ s ∈ closure U := by
      intro s hs
      by_cases hst : s ≤ t
      · have h0 := hγU s ⟨hs, hst⟩
        rw [← concatPath_apply_left γ (fun s => σ (s - t)) hst] at h0
        exact h0
      · have h := concatPath_apply_right γ (fun s => σ (s - t)) (lt_of_not_ge hst)
        change ζ s ∈ closure U
        simp only [ζ, h]
        exact hσU (s - t) (sub_nonneg.mpr (lt_of_not_ge hst).le)
    have hmem : (∫ s in Ici (0 : ℝ),
        Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s)) ∈
        boundaryDiscountedCosts U H (γ 0) := by
      refine ⟨ζ, ?_, hζU,
        boundaryPath_absolutelyContinuous_concat_segment ht hγac hσac hσ0.symm,
        hcost.1, rfl⟩
      exact concatPath_apply_left γ (fun s => σ (s - t)) ht
    have hval : boundaryDiscountedValue U H (γ 0) ≤
        ∫ s in Ici (0 : ℝ),
          Real.exp (-s) * lagrangianOfHamiltonian H (ζ s) (-deriv ζ s) :=
      csInf_le (hbdd (γ 0) hγ0) hmem
    change boundaryDiscountedValue U H (γ 0) ≤
      ∫ s in Ici (0 : ℝ), Real.exp (-s) *
        lagrangianOfHamiltonian H (concatPath γ (fun r => σ (r - t)) t s)
          (-deriv (concatPath γ (fun r => σ (r - t)) t) s) at hval
    rw [hcost.2, ← hA] at hval
    apply (div_le_iff₀ hc).mpr
    dsimp [a]
    nlinarith
  have hscaled := (div_le_iff₀ hc).mp hbound
  change boundaryDiscountedValue U H (γ 0) ≤
    a + Real.exp (-t) * boundaryDiscountedValue U H (γ t)
  nlinarith

/-- Running along a straight segment of the closed domain at speed at most `1` costs at most
`h * M` over a time `h`, where `M` bounds the Lagrangian on unit velocities, and then one
restarts optimally. This is the one-segment estimate for the continuity of the value. -/
theorem boundaryDiscountedValue_le_segment_cost {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    {M : ℝ} (hM : ∀ z ∈ closure U, ∀ v, ‖v‖ ≤ 1 → |lagrangianOfHamiltonian H z v| ≤ M)
    (hL : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 →
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    {x y : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x y ⊆ closure U)
    {h : ℝ} (hh : 0 < h) (hxy : ‖y - x‖ ≤ h) :
    boundaryDiscountedValue U H x ≤
      h * M + Real.exp (-h) * boundaryDiscountedValue U H y := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := segPath x y 0 h
  have hγ0 : γ 0 = x := segPath_start x y 0 h
  have hγh : γ h = y := by
    have := segPath_end x y (t₁ := 0) (T := h) hh.ne'
    simpa using this
  have hγU : ∀ s ∈ Icc 0 h, γ s ∈ closure U := by
    intro s hs
    apply hseg
    rw [segment_eq_image']
    refine ⟨s / h, ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2⟩, ?_⟩
    simp [γ, segPath]
  have hγcont : Continuous γ := by
    change Continuous fun s : ℝ => x + ((s - 0) / h) • (y - x)
    fun_prop
  have hv : ‖-deriv γ 0‖ ≤ 1 := by
    rw [norm_neg]
    simp only [γ, deriv_segPath, norm_smul, Real.norm_eq_abs, one_div,
      abs_inv, abs_of_pos hh]
    rw [inv_mul_le_iff₀ hh]
    linarith
  have hderiv : ∀ s, -deriv γ s = -deriv γ 0 := by
    intro s
    simp only [γ, deriv_segPath]
  have hcontint : ContinuousOn (fun s => Real.exp (-s) *
      lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Icc 0 h) := by
    simp_rw [hderiv]
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.mul ?_
    exact (hL _ hv).comp hγcont.continuousOn (fun s hs => hγU s hs)
  have hint : IntegrableOn (fun s => Real.exp (-s) *
      lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ioc 0 h) :=
    (hcontint.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmain := boundaryDiscountedValue_le_segment_add_value hbdd hh.le hγU
    (absolutelyContinuousOnInterval_segPath x y 0 h 0 h) hint
  rw [hγ0, hγh] at hmain
  have hbound : (∫ s in (0 : ℝ)..h,
      Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) ≤ h * M := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := M)
      (f := fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (by
        intro s hs
        rw [uIoc_of_le hh.le] at hs
        have hs0 : 0 ≤ s := hs.1.le
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 := hM (γ s) (hγU s ⟨hs0, hs.2⟩) (-deriv γ s) (by rw [hderiv]; exact hv)
        have h3 : 0 ≤ |lagrangianOfHamiltonian H (γ s) (-deriv γ s)| := abs_nonneg _
        calc Real.exp (-s) * |lagrangianOfHamiltonian H (γ s) (-deriv γ s)|
            ≤ 1 * |lagrangianOfHamiltonian H (γ s) (-deriv γ s)| :=
              mul_le_mul_of_nonneg_right h1 h3
          _ ≤ M := by rw [one_mul]; exact h2)
    rw [abs_of_pos (by linarith : (0:ℝ) < h - 0)] at this
    have h4 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ this)
    linarith
  linarith

/-- One step of the connector estimate: the value at the start of a short segment of the closed
domain exceeds the value at its end by at most `h * (M + C)`, where `M` bounds the Lagrangian on
unit velocities and `C` bounds the value. -/
theorem boundaryDiscountedValue_le_add_of_segment {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    {M C : ℝ} (hM : ∀ z ∈ closure U, ∀ v, ‖v‖ ≤ 1 → |lagrangianOfHamiltonian H z v| ≤ M)
    (hL : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 →
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    (hC : ∀ z ∈ closure U, |boundaryDiscountedValue U H z| ≤ C)
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closure U)
    (hseg : segment ℝ x y ⊆ closure U) {h : ℝ} (hh : 0 < h) (hxy : ‖y - x‖ ≤ h) :
    boundaryDiscountedValue U H x ≤ boundaryDiscountedValue U H y + h * (M + C) := by
  have h1 := boundaryDiscountedValue_le_segment_cost hbdd hM hL hseg hh hxy
  have he1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  have hCy := (abs_le.mp (hC y hy))
  have hCy' : 0 ≤ C := (abs_nonneg _).trans (hC y hy)
  nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hCy.2),
    mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr (by linarith [hCy.1] : -C ≤
      boundaryDiscountedValue U H y)) ]

/-- **Continuity of the state-constraint value up to the boundary.** The value
`boundaryDiscountedValue` is continuous on the closed domain. The proof joins nearby points of
the closure by a short three-segment polygon of the closed domain, runs it at speed at most `1`
(at cost `O(h)`), and follows an almost optimal path from the far end. -/
theorem boundaryDiscountedValue_continuousOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ContinuousOn (boundaryDiscountedValue U H) (closure U) := by
  have hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y) := fun y _ =>
    boundaryDiscountedCosts_bddBelow hU_bdd hH hH_conv hH_sup y
  obtain ⟨C, hC⟩ := boundaryDiscountedValue_bounded hU_ne hU_bdd hH hH_conv hH_sup
  obtain ⟨M, hM⟩ := boundary_lagrangian_bounded_on_ball hU_ne hU_bdd hH hH_conv hH_sup
    (R := 2) (by norm_num)
  have hM' : ∀ z ∈ closure U, ∀ v, ‖v‖ ≤ 1 → |lagrangianOfHamiltonian H z v| ≤ M :=
    fun z hz v hv => hM z hz v (by linarith)
  have hucont := boundary_lagrangian_uniformContinuousOn_ball hU_bdd hH hH_conv hH_sup 2
  have hL : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 →
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U) := by
    intro v hv
    have hv' : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
      rw [mem_ball_zero_iff]; linarith
    have hcomp : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) => (z, v)) (closure U) :=
      (continuousOn_id.prodMk continuousOn_const)
    have hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin n) => (z, v)) (closure U)
        (closure U ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) :=
      fun z hz => Set.mk_mem_prod hz hv'
    have hc := hucont.continuousOn.comp hcomp hmaps
    refine hc.congr (fun z _ => ?_)
    simp only [Function.comp_apply, Function.uncurry_apply_pair]
  -- the one-sided uniform estimate
  have key : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < δ →
      boundaryDiscountedValue U H x ≤ boundaryDiscountedValue U H y + ε := by
    intro ε hε
    set K : ℝ := |M| + |C| + 1 with hK
    have hKpos : 0 < K := by positivity
    set h : ℝ := ε / (3 * K) with hh_def
    have hh : 0 < h := by positivity
    obtain ⟨δ, hδ, hconn⟩ :=
      boundaryDomain_short_polygonal_connections hU_bdd hρ hUρ hρ_grad hh
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, b, hxa, hab, hby, hlen⟩ := hconn x hx y hy hxy
    have hUc : U ⊆ closure U := subset_closure
    have ha : a ∈ closure U := hxa (right_mem_segment ℝ x a)
    have hb : b ∈ closure U := hUc (hab (right_mem_segment ℝ a b))
    have d1 : ‖a - x‖ ≤ h := by
      rw [← dist_eq_norm, dist_comm]; linarith [dist_nonneg (x := a) (y := b),
        dist_nonneg (x := b) (y := y), dist_nonneg (x := x) (y := a)]
    have d2 : ‖b - a‖ ≤ h := by
      rw [← dist_eq_norm, dist_comm]; linarith [dist_nonneg (x := a) (y := b),
        dist_nonneg (x := b) (y := y), dist_nonneg (x := x) (y := a)]
    have d3 : ‖y - b‖ ≤ h := by
      rw [← dist_eq_norm, dist_comm]; linarith [dist_nonneg (x := a) (y := b),
        dist_nonneg (x := b) (y := y), dist_nonneg (x := x) (y := a)]
    have s1 := boundaryDiscountedValue_le_add_of_segment hbdd hM' hL hC ha hxa hh d1
    have s2 := boundaryDiscountedValue_le_add_of_segment hbdd hM' hL hC hb
      (hab.trans hUc) hh d2
    have s3 := boundaryDiscountedValue_le_add_of_segment hbdd hM' hL hC hy hby hh d3
    have hMC : M + C ≤ K := by
      have := le_abs_self M; have := le_abs_self C; rw [hK]; linarith [abs_nonneg M, abs_nonneg C]
    have h3 : 3 * (h * (M + C)) ≤ ε := by
      have : h * (M + C) ≤ h * K := mul_le_mul_of_nonneg_left hMC hh.le
      have h4 : 3 * (h * K) = ε := by rw [hh_def]; field_simp
      linarith
    linarith
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hk⟩ := key (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hk y hy x hx hyx
  have h2 := hk x hx y hy (by rwa [dist_comm])
  constructor <;> linarith

/-- Dynamic programming for the finite-action state-constraint value: the value is the
greatest lower bound of the initial cost plus the discounted value at the joining point.
The paths range over the same full finite-action class as the representation challenge. -/
theorem boundaryDiscountedValue_dpp {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : ∀ y ∈ closure U, BddBelow (boundaryDiscountedCosts U H y))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U)
    {t : ℝ} (ht : 0 ≤ t) :
    IsGLB {A | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
      (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
      (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
      IntegrableOn
        (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) (Ici 0) ∧
      A = (∫ s in (0 : ℝ)..t,
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-t) * boundaryDiscountedValue U H (γ t)}
      (boundaryDiscountedValue U H x) := by
  constructor
  · rintro A ⟨γ, hγ0, hγU, hγac, hγint, rfl⟩
    simpa only [hγ0] using
      boundaryDiscountedValue_le_run_add_value hbdd hγU hγac hγint ht
  · intro b hb
    by_contra hnot
    have hε : 0 < b - boundaryDiscountedValue U H x :=
      sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨γ, hγ0, hγU, hγac, hγint, hlt⟩ :=
      boundaryDiscountedValue_exists_bellman_lt hbdd hx ht hε
    have hlo := hb ⟨γ, hγ0, hγU, hγac, hγint, rfl⟩
    linarith

end PDEBase.HamiltonJacobi

end
