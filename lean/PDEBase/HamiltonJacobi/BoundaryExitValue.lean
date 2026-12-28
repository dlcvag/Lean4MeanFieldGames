/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoundaryDirichletExit
import PDEBase.HamiltonJacobi.BoundarySupersolution

/-!
# The exit-time value of the Dirichlet problem

The value function in the representation formula of Theorem E.5 of Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`appendix-boundary-value.tex`, lines 209–230): the infimum
of the discounted action until the first time the path meets `∂U`, plus the discounted exit
cost `g`. The value is used at points of the open domain only. Its boundary values are obtained
later as limits, so paths that run along the boundary never have to be approximated by paths in
the interior.

## Main declarations

* `boundaryExitCosts`, `boundaryExitValue`: the costs of Theorem E.5 and their infimum.
* `boundaryExitValue_le_run_add_value`: running inside `U` and then restarting optimally.
* `boundaryExitValue_run_add_le_exit`, `boundaryExitValue_run_add_le_never`: the value along a
  path is at most the remaining cost.
* `boundaryExitValue_le_segment_exit`: leaving the domain along a short segment.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The discounted running cost `e^{-s} L(γ(s), -γ'(s))` along a path. -/
abbrev boundaryRunningCost {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)

/-- The costs in the representation formula of Theorem E.5: the discounted action until the
first positive time at which the path meets `∂U`, plus the discounted exit cost, or the whole
discounted action for a path that never meets `∂U`. -/
def boundaryExitCosts {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {A | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
    (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
    (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
    (({t | 0 < t ∧ γ t ∈ frontier U}.Nonempty ∧
      IntervalIntegrable
        (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
        volume 0 (sInf {t | 0 < t ∧ γ t ∈ frontier U}) ∧
      A = (∫ s in (0 : ℝ)..sInf {t | 0 < t ∧ γ t ∈ frontier U},
          Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
        Real.exp (-sInf {t | 0 < t ∧ γ t ∈ frontier U}) *
          g (γ (sInf {t | 0 < t ∧ γ t ∈ frontier U}))) ∨
    ({t | 0 < t ∧ γ t ∈ frontier U} = ∅ ∧
      IntegrableOn
        (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
        (Ici 0) ∧
      A = ∫ s in Ici (0 : ℝ),
        Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)))}

/-- The exit-time value: the infimum of the costs of Theorem E.5. -/
def boundaryExitValue {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (boundaryExitCosts U H g x)

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- A path whose first contact with the boundary is at time `τ` gives an exit cost. -/
theorem mem_boundaryExitCosts_of_isLeast {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγU : ∀ s, 0 ≤ s → γ s ∈ closure U)
    (hγ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) {τ : ℝ}
    (hτ : IsLeast {t | 0 < t ∧ γ t ∈ frontier U} τ)
    (hint : IntervalIntegrable (boundaryRunningCost H γ) volume 0 τ) :
    (∫ s in (0 : ℝ)..τ, boundaryRunningCost H γ s) + Real.exp (-τ) * g (γ τ) ∈
      boundaryExitCosts U H g (γ 0) :=
  ⟨γ, rfl, hγU, hγ, Or.inl ⟨⟨τ, hτ.1⟩, by rw [hτ.csInf_eq]; exact hint, by rw [hτ.csInf_eq]⟩⟩

/-- The two kinds of exit costs from an interior point, with the first contact time attained. -/
theorem boundaryExitCosts_cases (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    {A : ℝ} (hA : A ∈ boundaryExitCosts U H g x) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧ (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
      (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
      ((∃ τ, IsLeast {t | 0 < t ∧ γ t ∈ frontier U} τ ∧
          IntervalIntegrable (boundaryRunningCost H γ) volume 0 τ ∧
          A = (∫ s in (0 : ℝ)..τ, boundaryRunningCost H γ s) + Real.exp (-τ) * g (γ τ)) ∨
        ({t | 0 < t ∧ γ t ∈ frontier U} = ∅ ∧
          IntegrableOn (boundaryRunningCost H γ) (Ici 0) ∧
          A = ∫ s in Ici (0 : ℝ), boundaryRunningCost H γ s)) := by
  obtain ⟨γ, hγ0, hγU, hγ, h | h⟩ := hA
  · exact ⟨γ, hγ0, hγU, hγ, Or.inl ⟨_, boundaryFirstExit_isLeast hU (hγ0 ▸ hx)
      (continuousOn_Ici_of_absolutelyContinuousOnInterval hγ) h.1, h.2.1, h.2.2⟩⟩
  · exact ⟨γ, hγ0, hγU, hγ, Or.inr h⟩

/-- A path of the closed domain is in the open domain at a time without boundary contact. -/
theorem boundaryPath_mem_of_not_contact {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h0 : γ 0 ∈ U)
    (hγU : ∀ s, 0 ≤ s → γ s ∈ closure U) {s : ℝ} (hs : 0 ≤ s)
    (hc : 0 < s → γ s ∉ frontier U) : γ s ∈ U := by
  rcases hs.eq_or_lt with rfl | h
  · exact h0
  · by_contra hsU
    exact hc h ⟨hγU s hs, fun hi => hsU (interior_subset hi)⟩

/-- The constant path gives the cost `L(x, 0)`. -/
theorem boundaryExitCosts_nonempty (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) : lagrangianOfHamiltonian H x 0 ∈ boundaryExitCosts U H g x := by
  refine ⟨fun _ => x, rfl, fun _ _ => subset_closure hx, fun T _ => ?_, Or.inr
    ⟨boundaryContactTimes_const_eq_empty hU hx, ?_, ?_⟩⟩
  · exact (contDiff_const.contDiffOn).absolutelyContinuousOnInterval
  · simpa using boundary_integrableOn_exp_neg_mul (lagrangianOfHamiltonian H x 0)
  · simpa using (boundary_integral_exp_neg_mul (lagrangianOfHamiltonian H x 0)).symm

/-- The integral of `e^{-s}` over `[0, τ]`. -/
theorem boundary_integral_exp_neg (m τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, Real.exp (-s) * m = (1 - Real.exp (-τ)) * m := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
    (f := fun s => -(Real.exp (-s) * m)) (f' := fun s => Real.exp (-s) * m)
    (fun s _ => by simpa using (((hasDerivAt_neg s).exp).mul_const m).fun_neg)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h]; simp; ring

/-- Lower bounds for the Lagrangian and the exit cost bound every cost from below. -/
theorem boundaryExitCosts_lower_bound (hU : IsOpen U) {m : ℝ}
    (hm : ∀ z ∈ closure U, ∀ v, m ≤ lagrangianOfHamiltonian H z v)
    (hg : ∀ z ∈ frontier U, m ≤ g z) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    m ∈ lowerBounds (boundaryExitCosts U H g x) := by
  intro A hA
  obtain ⟨γ, -, hγU, -, ⟨τ, hτ, hint, rfl⟩ | ⟨-, hint, rfl⟩⟩ := boundaryExitCosts_cases hU hx hA
  · have hτ0 : 0 ≤ τ := hτ.1.1.le
    have h1 : ∫ s in (0 : ℝ)..τ, Real.exp (-s) * m ≤
        ∫ s in (0 : ℝ)..τ, boundaryRunningCost H γ s :=
      intervalIntegral.integral_mono_on hτ0
        (Continuous.intervalIntegrable (by fun_prop) _ _) hint fun s hs =>
          mul_le_mul_of_nonneg_left (hm _ (hγU s hs.1) _) (Real.exp_pos _).le
    rw [boundary_integral_exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left (hg _ hτ.1.2) (Real.exp_pos (-τ)).le
    linarith
  · rw [← boundary_integral_exp_neg_mul m]
    exact setIntegral_mono_on (boundary_integrableOn_exp_neg_mul m) hint measurableSet_Ici
      fun s hs => mul_le_mul_of_nonneg_left (hm _ (hγU s hs) _) (Real.exp_pos _).le

/-- The running cost of a shifted path. -/
theorem boundaryRunningCost_shift (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    boundaryRunningCost H (fun r => γ (r + t)) s =
      Real.exp t * boundaryRunningCost H γ (s + t) := by
  simp only [boundaryRunningCost, deriv_comp_add_const]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The running cost over a path glued at time `t` from `γ` and a path `σ` restarted there. -/
theorem boundaryRunningCost_concat {γ σ : ℝ → EuclideanSpace ℝ (Fin n)} {t τ : ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hγ : IntervalIntegrable (boundaryRunningCost H γ) volume 0 t)
    (hσ : IntervalIntegrable (boundaryRunningCost H σ) volume 0 τ) :
    IntervalIntegrable (boundaryRunningCost H (concatPath γ (fun r => σ (r - t)) t))
        volume 0 (t + τ) ∧
      ∫ s in (0 : ℝ)..(t + τ), boundaryRunningCost H (concatPath γ (fun r => σ (r - t)) t) s =
        (∫ s in (0 : ℝ)..t, boundaryRunningCost H γ s) +
          Real.exp (-t) * ∫ s in (0 : ℝ)..τ, boundaryRunningCost H σ s := by
  set ζ := concatPath γ (fun r => σ (r - t)) t with hζ
  have h1 : (boundaryRunningCost H γ) =ᵐ[volume.restrict (Ioc 0 t)]
      (boundaryRunningCost H ζ) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [(volume : Measure ℝ).ae_ne t] with s hne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hne
    simp only [boundaryRunningCost, hζ]
    rw [concatPath_apply_left _ _ hst.le, deriv_concatPath_left _ _ hst]
  have h2 : ∀ s ∈ Ioc t (t + τ), Real.exp (-t) * boundaryRunningCost H σ (s - t) =
      boundaryRunningCost H ζ s := by
    intro s hs
    simp only [boundaryRunningCost, hζ]
    rw [concatPath_apply_right _ _ hs.1, deriv_concatPath_right _ _ hs.1, deriv_comp_sub_const,
      ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hτt : t ≤ t + τ := by linarith
  have i1 : IntervalIntegrable (boundaryRunningCost H ζ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hγ ⊢
    exact hγ.congr_fun_ae h1
  have hs : IntervalIntegrable (fun s => Real.exp (-t) * boundaryRunningCost H σ (s - t))
      volume t (t + τ) := by
    have h := (hσ.comp_sub_right t).const_mul (Real.exp (-t))
    rwa [zero_add, add_comm τ t] at h
  have i2 : IntervalIntegrable (boundaryRunningCost H ζ) volume t (t + τ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτt] at hs ⊢
    exact hs.congr_fun h2 measurableSet_Ioc
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  · rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact (integral_congr_ae h1).symm
  · rw [intervalIntegral.integral_of_le hτt, ← setIntegral_congr_fun measurableSet_Ioc h2,
      ← intervalIntegral.integral_of_le hτt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun s => boundaryRunningCost H σ s) t, sub_self,
      add_sub_cancel_left]

/-- **Dynamic programming, first half.** Running inside `U` until time `t` and then restarting
optimally bounds the exit-time value from above. -/
theorem boundaryExitValue_le_run_add_value (hU : IsOpen U)
    (hbdd : ∀ y ∈ U, BddBelow (boundaryExitCosts U H g y))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (hγU : ∀ s ∈ Icc 0 t, γ s ∈ U) (hγ : AbsolutelyContinuousOnInterval γ 0 t)
    (hint : IntervalIntegrable (boundaryRunningCost H γ) volume 0 t) :
    boundaryExitValue U H g (γ 0) ≤ (∫ s in (0 : ℝ)..t, boundaryRunningCost H γ s) +
      Real.exp (-t) * boundaryExitValue U H g (γ t) := by
  have hγt : γ t ∈ U := hγU t ⟨ht, le_rfl⟩
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have key : ∀ A ∈ boundaryExitCosts U H g (γ t), boundaryExitValue U H g (γ 0) ≤
      (∫ s in (0 : ℝ)..t, boundaryRunningCost H γ s) + Real.exp (-t) * A := by
    intro A hA
    obtain ⟨σ, hσ0, hσU, hσ, hcase⟩ := boundaryExitCosts_cases hU hγt hA
    set ζ := concatPath γ (fun r => σ (r - t)) t with hζ
    have hl : ∀ s, s ≤ t → ζ s = γ s := fun s hs => concatPath_apply_left _ _ hs
    have hr : ∀ s, t < s → ζ s = σ (s - t) := fun s hs => concatPath_apply_right _ _ hs
    have hζ0 : ζ 0 = γ 0 := hl 0 ht
    have hζU : ∀ s, 0 ≤ s → ζ s ∈ closure U := by
      intro s hs
      rcases le_or_gt s t with h | h
      · rw [hl s h]; exact subset_closure (hγU s ⟨hs, h⟩)
      · rw [hr s h]; exact hσU _ (by linarith)
    have hζac := boundaryPath_absolutelyContinuous_concat_segment ht hγ hσ hσ0.symm
    have hcontact : ∀ s, 0 < s → ζ s ∈ frontier U → t < s ∧ σ (s - t) ∈ frontier U := by
      intro s hs hsf
      rcases le_or_gt s t with h | h
      · rw [hl s h, hU.frontier_eq] at hsf
        exact absurd (hγU s ⟨hs.le, h⟩) hsf.2
      · exact ⟨h, hr s h ▸ hsf⟩
    rw [← hζ0]
    rcases hcase with ⟨τ, hτ, hτi, rfl⟩ | ⟨hemp, hσi, rfl⟩
    · have hτ0 : 0 < τ := hτ.1.1
      have hζτ : ζ (t + τ) = σ τ := by rw [hr _ (by linarith), add_sub_cancel_left]
      have hleast : IsLeast {s | 0 < s ∧ ζ s ∈ frontier U} (t + τ) := by
        refine ⟨⟨by linarith, hζτ ▸ hτ.1.2⟩, fun s hs => ?_⟩
        obtain ⟨h1, h2⟩ := hcontact s hs.1 hs.2
        have := hτ.2 ⟨sub_pos.mpr h1, h2⟩
        linarith
      obtain ⟨hi, hv⟩ := boundaryRunningCost_concat ht hτ0.le hint hτi
      have hmem := mem_boundaryExitCosts_of_isLeast (g := g) hζU hζac hleast hi
      have h := csInf_le (hbdd (ζ 0) (hζ0 ▸ hγU 0 ⟨le_rfl, ht⟩)) hmem
      rw [hv, hζτ, neg_add, Real.exp_add] at h
      change boundaryExitValue U H g (ζ 0) ≤ _ at h
      linarith
    · have hζe : {s | 0 < s ∧ ζ s ∈ frontier U} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro s ⟨hs, hsf⟩
        obtain ⟨h1, h2⟩ := hcontact s hs hsf
        have : s - t ∈ {s | 0 < s ∧ σ s ∈ frontier U} := ⟨sub_pos.mpr h1, h2⟩
        rw [hemp] at this
        exact this
      obtain ⟨hi, hv⟩ := boundary_discountedAction_concat
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint) hσi ht
      have h := csInf_le (hbdd (ζ 0) (hζ0 ▸ hγU 0 ⟨le_rfl, ht⟩))
        ⟨ζ, rfl, hζU, hζac, Or.inr ⟨hζe, hi, rfl⟩⟩
      rw [hv] at h
      exact h
  have h1 : (boundaryExitValue U H g (γ 0) - ∫ s in (0 : ℝ)..t, boundaryRunningCost H γ s) /
      Real.exp (-t) ≤ boundaryExitValue U H g (γ t) := by
    refine le_csInf ⟨_, boundaryExitCosts_nonempty hU hγt⟩ fun A hA => ?_
    rw [div_le_iff₀ he]
    linarith [key A hA]
  rw [div_le_iff₀ he] at h1
  linarith

/-- **Dynamic programming, second half, before the exit.** Along a path that meets `∂U` first at
time `τ`, the value at an earlier time `t` is at most the remaining cost. -/
theorem boundaryExitValue_run_add_le_exit (hbdd : ∀ y ∈ U, BddBelow (boundaryExitCosts U H g y))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h0 : γ 0 ∈ U)
    (hγU : ∀ s, 0 ≤ s → γ s ∈ closure U)
    (hγ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) {τ : ℝ}
    (hτ : IsLeast {t | 0 < t ∧ γ t ∈ frontier U} τ)
    (hint : IntervalIntegrable (boundaryRunningCost H γ) volume 0 τ) {t : ℝ} (ht : 0 ≤ t)
    (htτ : t < τ) :
    γ t ∈ U ∧ (∫ s in (0 : ℝ)..t, boundaryRunningCost H γ s) +
      Real.exp (-t) * boundaryExitValue U H g (γ t) ≤
        (∫ s in (0 : ℝ)..τ, boundaryRunningCost H γ s) + Real.exp (-τ) * g (γ τ) := by
  have htU : γ t ∈ U := boundaryPath_mem_of_not_contact h0 hγU ht fun h hc =>
    absurd (hτ.2 ⟨h, hc⟩) (not_le.mpr htτ)
  refine ⟨htU, ?_⟩
  have hs1 : uIcc 0 t ⊆ uIcc 0 τ := by
    rw [uIcc_of_le ht, uIcc_of_le (ht.trans htτ.le)]; exact Icc_subset_Icc_right htτ.le
  have hs2 : uIcc t τ ⊆ uIcc 0 τ := by
    rw [uIcc_of_le htτ.le, uIcc_of_le (ht.trans htτ.le)]; exact Icc_subset_Icc_left ht
  have hleast : IsLeast {s | 0 < s ∧ (fun r => γ (r + t)) s ∈ frontier U} (τ - t) := by
    refine ⟨⟨by linarith, by simpa using hτ.1.2⟩, fun s hs => ?_⟩
    have := hτ.2 (show s + t ∈ {t | 0 < t ∧ γ t ∈ frontier U} from ⟨by linarith [hs.1], hs.2⟩)
    linarith
  have hi : IntervalIntegrable (boundaryRunningCost H fun r => γ (r + t)) volume 0 (τ - t) := by
    have h := ((hint.mono_set hs2).comp_add_right t).const_mul (Real.exp t)
    rw [sub_self] at h
    exact h.congr fun s _ => (boundaryRunningCost_shift γ t s).symm
  have hmem := mem_boundaryExitCosts_of_isLeast (g := g)
    (boundaryPath_mem_closure_shift hγU ht) (boundaryPath_absolutelyContinuous_shift hγ ht)
    hleast hi
  have h1 := csInf_le (hbdd _ (by simpa using htU)) hmem
  have h2 : ∫ s in (0 : ℝ)..(τ - t), boundaryRunningCost H (fun r => γ (r + t)) s =
      Real.exp t * ∫ s in t..τ, boundaryRunningCost H γ s := by
    simp only [boundaryRunningCost_shift]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun s => boundaryRunningCost H γ s) t, zero_add,
      sub_add_cancel]
  rw [h2] at h1
  simp only [zero_add, sub_add_cancel] at h1
  change boundaryExitValue U H g (γ t) ≤ _ at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t)).le
  have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h5 : Real.exp (-t) * Real.exp (-(τ - t)) = Real.exp (-τ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add, ← mul_assoc, ← mul_assoc, h4, h5, one_mul] at h3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hs1)
    (hint.mono_set hs2)]
  linarith

/-- **Dynamic programming, second half, without exit.** Along a path that never meets `∂U` the
value at any time is at most the remaining cost. -/
theorem boundaryExitValue_run_add_le_never (hbdd : ∀ y ∈ U, BddBelow (boundaryExitCosts U H g y))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (h0 : γ 0 ∈ U)
    (hγU : ∀ s, 0 ≤ s → γ s ∈ closure U)
    (hγ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T)
    (hemp : {t | 0 < t ∧ γ t ∈ frontier U} = ∅)
    (hint : IntegrableOn (boundaryRunningCost H γ) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ U ∧ (∫ s in (0 : ℝ)..t, boundaryRunningCost H γ s) +
      Real.exp (-t) * boundaryExitValue U H g (γ t) ≤
        ∫ s in Ici (0 : ℝ), boundaryRunningCost H γ s := by
  have hno : ∀ s, 0 < s → γ s ∉ frontier U := fun s hs hc => by
    have : s ∈ {t | 0 < t ∧ γ t ∈ frontier U} := ⟨hs, hc⟩
    rw [hemp] at this
    exact this
  have htU : γ t ∈ U := boundaryPath_mem_of_not_contact h0 hγU ht (hno t)
  refine ⟨htU, ?_⟩
  have hemp' : {s | 0 < s ∧ (fun r => γ (r + t)) s ∈ frontier U} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro s ⟨hs, hsf⟩
    exact hno (s + t) (by linarith) hsf
  have h1 := csInf_le (hbdd (γ t) htU)
    ⟨fun r => γ (r + t), by simp, boundaryPath_mem_closure_shift hγU ht,
      boundaryPath_absolutelyContinuous_shift hγ ht,
      Or.inr ⟨hemp', boundary_discountedAction_integrable_shift hint ht, rfl⟩⟩
  change _ ≤ ∫ s in Ici (0 : ℝ),
    Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)
  rw [boundary_discountedAction_split hint ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

/-- The running cost of a straight segment at speed at most `1`: it is integrable, and its
integral over a time `h` is at most `h M`. -/
theorem boundaryRunningCost_segment
    {M : ℝ} (hM : ∀ z ∈ closure U, ∀ v, ‖v‖ ≤ 1 → |lagrangianOfHamiltonian H z v| ≤ M)
    (hL : ∀ v : EuclideanSpace ℝ (Fin n),
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    {x y : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x y ⊆ closure U)
    {h : ℝ} (hh : 0 < h) (hxy : ‖y - x‖ ≤ h) :
    IntervalIntegrable (boundaryRunningCost H (segPath x y 0 h)) volume 0 h ∧
      ∫ s in (0 : ℝ)..h, boundaryRunningCost H (segPath x y 0 h) s ≤ h * M := by
  have hγU : ∀ s ∈ Icc 0 h, segPath x y 0 h s ∈ closure U := by
    intro s hs
    apply hseg
    rw [segment_eq_image']
    exact ⟨s / h, ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2⟩, by simp [segPath]⟩
  have hc : Continuous (segPath x y 0 h) := by
    change Continuous fun s : ℝ => x + ((s - 0) / h) • (y - x)
    fun_prop
  have hv : ‖-((1 / h) • (y - x))‖ ≤ 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hh]
    linarith
  have hi : IntervalIntegrable (boundaryRunningCost H (segPath x y 0 h)) volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hh.le]
    change ContinuousOn (fun s => boundaryRunningCost H (segPath x y 0 h) s) _
    simp only [boundaryRunningCost, deriv_segPath]
    exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-s)).continuousOn.mul
      ((hL _).comp hc.continuousOn hγU)
  refine ⟨hi, ?_⟩
  have h1 := intervalIntegral.integral_mono_on hh.le hi
    (intervalIntegrable_const (c := M)) fun s hs => by
      simp only [boundaryRunningCost, deriv_segPath]
      have h2 := hM _ (hγU s hs) _ hv
      have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      calc _ ≤ Real.exp (-s) * M :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (Real.exp_pos _).le
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right h3 ((abs_nonneg _).trans h2)
        _ = M := one_mul M
  simpa using h1

/-- Along a segment of the open domain of length at most `h` the value drops by at most
`h (M + C)`. -/
theorem boundaryExitValue_le_add_of_segment (hU : IsOpen U)
    (hbdd : ∀ y ∈ U, BddBelow (boundaryExitCosts U H g y))
    {M C : ℝ} (hM : ∀ z ∈ closure U, ∀ v, ‖v‖ ≤ 1 → |lagrangianOfHamiltonian H z v| ≤ M)
    (hL : ∀ v : EuclideanSpace ℝ (Fin n),
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    (hC : ∀ z ∈ U, |boundaryExitValue U H g z| ≤ C)
    {x y : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x y ⊆ U)
    {h : ℝ} (hh : 0 < h) (hxy : ‖y - x‖ ≤ h) :
    boundaryExitValue U H g x ≤ boundaryExitValue U H g y + h * (M + C) := by
  obtain ⟨hi, hv⟩ := boundaryRunningCost_segment hM hL (hseg.trans subset_closure) hh hxy
  have hγU : ∀ s ∈ Icc 0 h, segPath x y 0 h s ∈ U := by
    intro s hs
    apply hseg
    rw [segment_eq_image']
    exact ⟨s / h, ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2⟩, by simp [segPath]⟩
  have h1 := boundaryExitValue_le_run_add_value (g := g) hU hbdd hh.le hγU
    (absolutelyContinuousOnInterval_segPath x y 0 h 0 h) hi
  have hend : segPath x y 0 h h = y := by
    simpa using segPath_end x y (t₁ := 0) (T := h) hh.ne'
  rw [segPath_start, hend] at h1
  have he1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  have hCy := abs_le.mp (hC y (hseg (right_mem_segment ℝ x y)))
  have h2 := mul_nonneg (sub_nonneg.mpr he1)
    (by linarith only [hCy.1] : 0 ≤ C + boundaryExitValue U H g y)
  have h3 := mul_nonneg (by linarith only [he2] : 0 ≤ h - (1 - Real.exp (-h)))
    (by linarith only [hCy.1, hCy.2] : 0 ≤ C)
  linarith only [h1, hv, h2, h3]

/-- A segment of the closed domain that meets the complement of `U` only at its end `z` stays
in `U` before it reaches `z`. -/
theorem boundary_segPath_mem_of_lt {x z : EuclideanSpace ℝ (Fin n)} (hzU : z ∉ U) (hx : x ∈ U)
    (hseg : segment ℝ x z ⊆ insert z U) {h : ℝ} (hh : 0 < h) :
    ∀ s ∈ Ico 0 h, segPath x z 0 h s ∈ U := by
  have hzx : z - x ≠ 0 := fun h0 => hzU (by rwa [sub_eq_zero.mp h0])
  intro s hs
  have hmem : segPath x z 0 h s ∈ segment ℝ x z := by
    rw [segment_eq_image']
    exact ⟨s / h, ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2.le⟩, by simp [segPath]⟩
  rcases hseg hmem with h1 | h1
  · exfalso
    have h3 : x + (s / h) • (z - x) = z := by simpa [segPath] using h1
    have h4 : (s / h) • (z - x) = z - x := by rw [eq_sub_iff_add_eq, add_comm]; exact h3
    have h2 : (1 - s / h) • (z - x) = 0 := by rw [sub_smul, one_smul, h4, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have := (div_lt_one hh).mpr hs.2
      linarith
    · exact hzx h3
  · exact h1

/-- The elementary bound for a running cost `I ≤ h M` followed by a discounted exit cost. -/
theorem boundary_exit_bound {I h M C G : ℝ} (hh : 0 ≤ h) (hI : I ≤ h * M) (hG : |G| ≤ C) :
    I + Real.exp (-h) * G ≤ G + h * (M + C) := by
  have he1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  have hCz := abs_le.mp hG
  have h2 := mul_nonneg (sub_nonneg.mpr he1) (by linarith only [hCz.1] : 0 ≤ C + G)
  have h3 := mul_nonneg (by linarith only [he2] : 0 ≤ h - (1 - Real.exp (-h)))
    (by linarith only [hCz.1, hCz.2] : 0 ≤ C)
  linarith only [hI, h2, h3]

/-- Leaving the domain along a segment of length at most `h` that meets `∂U` only at its end
`z` gives the bound `g(z) + h (M + C)` for the value. -/
theorem boundaryExitValue_le_segment_exit (hU : IsOpen U)
    (hbdd : ∀ y ∈ U, BddBelow (boundaryExitCosts U H g y))
    {M C : ℝ} (hM : ∀ z ∈ closure U, ∀ v, ‖v‖ ≤ 1 → |lagrangianOfHamiltonian H z v| ≤ M)
    (hL : ∀ v : EuclideanSpace ℝ (Fin n),
      ContinuousOn (fun z => lagrangianOfHamiltonian H z v) (closure U))
    {x z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hz : z ∈ frontier U) (hC : |g z| ≤ C)
    (hseg : segment ℝ x z ⊆ insert z U) {h : ℝ} (hh : 0 < h) (hxz : ‖z - x‖ ≤ h) :
    boundaryExitValue U H g x ≤ g z + h * (M + C) := by
  have hzc : z ∈ closure U := frontier_subset_closure hz
  have hzU : z ∉ U := by rw [hU.frontier_eq] at hz; exact hz.2
  have hsegc : segment ℝ x z ⊆ closure U :=
    hseg.trans (insert_subset hzc subset_closure)
  obtain ⟨hi, hv⟩ := boundaryRunningCost_segment hM hL hsegc hh hxz
  set γ := segPath x z 0 h with hγ
  have hend : γ h = z := by simpa using segPath_end x z (t₁ := 0) (T := h) hh.ne'
  have hγc : ∀ s ∈ Icc 0 h, γ s ∈ segment ℝ x z := by
    intro s hs
    rw [segment_eq_image']
    exact ⟨s / h, ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2⟩, by simp [hγ, segPath]⟩
  have hγU : ∀ s ∈ Ico 0 h, γ s ∈ U := boundary_segPath_mem_of_lt hzU hx hseg hh
  -- stop at `z`
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = concatPath γ (fun r => (fun _ : ℝ => z) (r - h)) h := ⟨_, rfl⟩
  have hl : ∀ s, s ≤ h → ζ s = γ s := fun s hs => by
    rw [hζ]; exact concatPath_apply_left _ _ hs
  have hr : ∀ s, h < s → ζ s = z := fun s hs => by
    rw [hζ]; exact concatPath_apply_right _ _ hs
  have hζU : ∀ s, 0 ≤ s → ζ s ∈ closure U := by
    intro s hs
    rcases le_or_gt s h with h1 | h1
    · rw [hl s h1]; exact hsegc (hγc s ⟨hs, h1⟩)
    · rw [hr s h1]; exact hzc
  have hζac : ∀ T, 0 < T → AbsolutelyContinuousOnInterval ζ 0 T := by
    rw [hζ]
    exact boundaryPath_absolutelyContinuous_concat_segment (σ := fun _ : ℝ => z) hh.le
      (absolutelyContinuousOnInterval_segPath x z 0 h 0 h)
      (fun T _ => (contDiff_const.contDiffOn).absolutelyContinuousOnInterval) hend
  have hζh : ζ h = z := (hl h le_rfl).trans hend
  have hleast : IsLeast {s | 0 < s ∧ ζ s ∈ frontier U} h := by
    have hm : ζ h ∈ frontier U := by rw [hζh]; exact hz
    refine ⟨And.intro hh hm, ?_⟩
    intro s hs
    by_contra hsh
    push Not at hsh
    have h1 := hs.2
    rw [hl s hsh.le, hU.frontier_eq] at h1
    exact h1.2 (hγU s ⟨hs.1.le, hsh⟩)
  obtain ⟨hi', hv'⟩ := boundaryRunningCost_concat (H := H) (σ := fun _ : ℝ => z) hh.le le_rfl hi
    IntervalIntegrable.refl
  rw [← hζ, add_zero] at hi' hv'
  rw [intervalIntegral.integral_same, mul_zero, add_zero] at hv'
  have hmem := mem_boundaryExitCosts_of_isLeast (g := g) hζU hζac hleast hi'
  have hζ0 : ζ 0 = x := (hl 0 hh.le).trans (segPath_start x z 0 h)
  rw [hζ0, hv', hζh] at hmem
  have h1 : boundaryExitValue U H g x ≤ _ := csInf_le (hbdd x hx) hmem
  exact h1.trans (boundary_exit_bound hh.le hv hC)

end PDEBase.HamiltonJacobi

end
