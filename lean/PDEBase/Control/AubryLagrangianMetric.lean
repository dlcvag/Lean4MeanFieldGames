/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.Spec.HamiltonJacobi.AubrySetLoops
import PDEBase.Control.AubryLagrangianHamiltonian
import PDEBase.Control.CauchyValue
import PDEBase.Control.ActionValueBasics
import PDEBase.Interface.AbsolutelyContinuousCurves
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.ActionFormula
import PDEBase.HamiltonJacobi.AubrySet.Basic
import PDEBase.HamiltonJacobi.AubrySet.PeriodicBump
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# The action formula for `S(x, y)` on the torus: the actions of paths

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorem 7.41 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 1787–1794).
The proof follows the proof of Theorem 2.47 on `ℝⁿ` (`chapter2-HJ.tex`, lines 1719–1800), which
the library has in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.ActionFormula`, on the torus.

This file has the facts about the actions of the paths `path x t ω` of the velocities `ω` of
`freeTimeActionValues`: a path is absolutely continuous with derivative `ω` almost everywhere,
a periodic Lipschitz subsolution is bounded by every action (Step 1 of the proof), and the actions
satisfy dynamic programming and are invariant under integer translations (Step 2).

## Main declarations

* `PDEBase.Control.absolutelyContinuousOnInterval_path`
* `PDEBase.Control.sub_le_of_mem_freeTimeActionValues`: `v(x) - v(y) ≤ r` for every action `r`
* `PDEBase.Control.mem_freeTimeActionValues_add_segCost`: dynamic programming.
-/

open Set Filter Topology MeasureTheory intervalIntegral

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- The path of an interval integrable velocity is absolutely continuous on `[0, t]`. -/
lemma absolutelyContinuousOnInterval_path {x : Euc n} {t : ℝ} {ω : ℝ → Euc n}
    (hω : IntervalIntegrable ω volume 0 t) :
    AbsolutelyContinuousOnInterval (path x t ω) 0 t := by
  have h := PDEBase.Interface.absolutelyContinuousOnInterval_intervalIntegral hω
    (c := t) right_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => x) 0 t :=
    (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval
  have := hc.add h
  exact this

/-- The path of an interval integrable velocity `ω` has derivative `ω` almost everywhere. -/
lemma ae_hasDerivAt_path {x : Euc n} {t : ℝ} {ω : ℝ → Euc n}
    (hω : IntervalIntegrable ω volume 0 t) :
    ∀ᵐ s : ℝ, s ∈ uIcc 0 t → HasDerivAt (path x t ω) (ω s) s := by
  filter_upwards [hω.ae_hasDerivAt_integral] with s hs hmem
  exact (hs hmem t right_mem_uIcc).const_add x

/-- The action integrand along the path of `ω` equals the one along the derivative of the path,
almost everywhere. -/
lemma ae_lagrangian_path_eq {x : Euc n} {t : ℝ} {ω : ℝ → Euc n}
    (hω : IntervalIntegrable ω volume 0 t) :
    ∀ᵐ s : ℝ, s ∈ uIoc 0 t → L (path x t ω s) (deriv (path x t ω) s) = L (path x t ω s) (ω s) := by
  filter_upwards [ae_hasDerivAt_path (x := x) hω] with s hs hmem
  have hmem' : s ∈ uIcc 0 t := uIoc_subset_uIcc hmem
  rw [(hs hmem').deriv]

/-- **Step 1** (Tran, proof of Theorem 2.47, `chapter2-HJ.tex`, lines 1740–1768, on the torus): a
periodic Lipschitz subsolution `u` of `H(x, Du) = c` is bounded by every action:
`u(x) - u(y) ≤ ∫₀ᵗ (L(γ, γ') + c) ds` for the path `γ` of an admissible velocity from `y` to `x`
in time `t > 0`. -/
theorem sub_le_of_mem_freeTimeActionValues (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) {x y : Euc n} {r : ℝ}
    (hr : r ∈ freeTimeActionValues L c x y) : u x - u y ≤ r := by
  obtain ⟨t, ht, ω, ⟨hω1, hω2⟩, ⟨k, hk⟩, rfl⟩ := hr
  have hglob : u ∈ globalLipschitzSubsolutions (hamOfTonelli L) c := ⟨hu.1, hu.2.2⟩
  have hac := absolutelyContinuousOnInterval_path (x := x) hω1
  have hae := ae_lagrangian_path_eq (L := L) (x := x) hω1
  have hint : IntervalIntegrable
      (fun s => lagrangianOfHamiltonian (hamOfTonelli L) (path x t ω s) (deriv (path x t ω) s))
      volume 0 t := by
    rw [lagrangianOfHamiltonian_hamOfTonelli hL]
    refine intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hω2).congr
      ((ae_restrict_iff' measurableSet_uIoc).mpr ?_))
    filter_upwards [hae] with s hs hmem
    exact (hs hmem).symm
  have key := sub_le_integral_lagrangian_of_ac (hamOfTonelli_bdd hL)
    (fun R _ => (isPeriodicCoerciveHamiltonian_hamOfTonelli hL).uniformContinuousOn_ball R)
    (convexOn_hamOfTonelli hL) (hamOfTonelli_superlinear hL) hglob ht hac hint
  rw [lagrangianOfHamiltonian_hamOfTonelli hL] at key
  have hcongr : ∫ s in (0 : ℝ)..t, (L (path x t ω s) (deriv (path x t ω) s) + c) =
      ∫ s in (0 : ℝ)..t, (L (path x t ω s) (ω s) + c) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hmem
    rw [hs hmem]
  rw [hcongr, path_self, hk, hu.2.1 k y] at key
  exact key

/-- The path of the same velocity ending at `x + v` is the path ending at `x` shifted by `v`. -/
lemma path_add_const (x v : Euc n) (t : ℝ) (ω : ℝ → Euc n) (s : ℝ) :
    path (x + v) t ω s = path x t ω s + v := by
  unfold path
  abel

/-- **Invariance of the actions under integer translations of the end point** (the actions of
paths from `y + ℤⁿ` to `x` and to `x + k` agree, because `L` is `ℤⁿ`-periodic in the position). -/
lemma mem_freeTimeActionValues_add_lattice (hL : IsPeriodicTonelli L θ) {c : ℝ} {x y : Euc n}
    {r : ℝ} (hr : r ∈ freeTimeActionValues L c x y) (k : Fin n → ℤ) :
    r ∈ freeTimeActionValues L c (x + latticeVec k) y := by
  obtain ⟨t, ht, ω, ⟨hω1, hω2⟩, ⟨k₀, hk₀⟩, rfl⟩ := hr
  have hLper : ∀ (z w : Euc n), L (z + latticeVec k) w = L z w := fun z w => hL.periodic w k z
  have hcongr : ∀ s, L (path (x + latticeVec k) t ω s) (ω s) = L (path x t ω s) (ω s) := by
    intro s
    rw [path_add_const, hLper]
  refine ⟨t, ht, ω, ⟨hω1, ?_⟩, ⟨k₀ + k, ?_⟩, ?_⟩
  · simpa only [hcongr] using hω2
  · rw [path_add_const, hk₀]
    ext i
    simp [latticeVec, add_assoc]
  · simp only [hcongr]

/-- The set of actions is invariant under integer translations of the end point. -/
lemma mem_freeTimeActionValues_add_lattice_iff (hL : IsPeriodicTonelli L θ) {c : ℝ}
    {x y : Euc n} {r : ℝ} (k : Fin n → ℤ) :
    r ∈ freeTimeActionValues L c (x + latticeVec k) y ↔ r ∈ freeTimeActionValues L c x y := by
  refine ⟨fun h => ?_, fun h => mem_freeTimeActionValues_add_lattice hL h k⟩
  have := mem_freeTimeActionValues_add_lattice hL h (-k)
  have e : x + latticeVec k + latticeVec (-k) = x := by
    ext i
    simp [latticeVec]
  rwa [e] at this

/-- The constant velocity `(1 / T') • (x - z)` of the straight segment from `z` to `x`. -/
private def segVel (z x : Euc n) (T' : ℝ) : ℝ → Euc n := fun _ => (1 / T') • (x - z)

private lemma path_segVel (z x : Euc n) {t T' : ℝ} (hT' : 0 < T') (s : ℝ) :
    path x (t + T') (segVel z x T') s = z + ((s - t) / T') • (x - z) := by
  unfold path segVel
  rw [intervalIntegral.integral_const]
  have : T' ≠ 0 := hT'.ne'
  have h : x + (s - (t + T')) • ((1 / T') • (x - z)) = z + ((s - t) / T') • (x - z) := by
    rw [smul_smul]
    have e : (s - (t + T')) * (1 / T') = (s - t) / T' - 1 := by field_simp; ring
    rw [e, sub_smul, one_smul]
    abel
  exact h

/-- **Dynamic programming for the actions** (Tran, proof of Theorem 2.47, Step 2,
`chapter2-HJ.tex`, lines 1771–1780, on the torus): an action of a path from `y + ℤⁿ` to `z`,
followed by the straight segment from `z` to `x` in time `T'`, is an action of a path from
`y + ℤⁿ` to `x`. -/
theorem mem_freeTimeActionValues_add_segCost (hL : IsPeriodicTonelli L θ) {c : ℝ}
    {x y z : Euc n} {T' A₀ : ℝ} (hT' : 0 < T') (hA₀ : A₀ ∈ freeTimeActionValues L c z y) :
    A₀ + segCost L c z x T' ∈ freeTimeActionValues L c x y := by
  obtain ⟨t, ht, ω, ⟨hω1, hω2⟩, ⟨k, hk⟩, rfl⟩ := hA₀
  have hLcont : Continuous (Function.uncurry L) := hL.contDiff.continuous
  have hTpos : 0 < t + T' := by linarith
  have hpath₂ : ∀ s, path x (t + T') (segVel z x T') s = z + ((s - t) / T') • (x - z) :=
    path_segVel z x hT'
  have hcont₂ : Continuous fun r => L (path x (t + T') (segVel z x T') r) (segVel z x T' r) := by
    have e : (fun r => L (path x (t + T') (segVel z x T') r) (segVel z x T' r)) =
        fun r : ℝ => L (z + ((r - t) / T') • (x - z)) ((1 / T') • (x - z)) :=
      funext fun r => by rw [hpath₂]; rfl
    rw [e]
    exact hLcont.comp (by fun_prop : Continuous fun r : ℝ =>
      (z + ((r - t) / T') • (x - z), (1 / T') • (x - z)))
  have hω₂ : CauchyAdmissible L x (t + T') (segVel z x T') :=
    ⟨intervalIntegrable_const, hcont₂.intervalIntegrable _ _⟩
  have hpt : path x (t + T') (segVel z x T') t = z := by
    rw [hpath₂]; simp
  have hω₁ : CauchyAdmissible L (path x (t + T') (segVel z x T') t) t ω := by
    rw [hpt]; exact ⟨hω1, hω2⟩
  have hact := fun u₀ : Euc n → ℝ =>
    (cauchyAction_concat (L := L) (u₀ := u₀) (x := x) ht.le (by linarith : t ≤ t + T') hω₂ hω₁)
  obtain ⟨hadm, -⟩ := hact (fun _ => 0)
  have h0 := (hact (fun _ => 0)).2
  have hg := (hact (fun p => ‖p - (y + WithLp.toLp 2 fun i => (k i : ℝ))‖)).2
  set ωc : ℝ → Euc n := fun r => if r ≤ t then ω r else segVel z x T' r with hωc
  simp only [cauchyAction, hpt] at h0 hg
  have hstart : path x (t + T') ωc 0 = y + WithLp.toLp 2 fun i => (k i : ℝ) := by
    simp only [hk, sub_self, norm_zero] at hg
    have h : ‖path x (t + T') ωc 0 - (y + WithLp.toLp 2 fun i => (k i : ℝ))‖ = 0 := by
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h)
  have hseg : (∫ τ in t..(t + T'), L (path x (t + T') (segVel z x T') τ) (segVel z x T' τ)) =
      ∫ s in (0 : ℝ)..T', L (z + (s / T') • (x - z)) ((1 / T') • (x - z)) := by
    have e : ∀ τ, L (path x (t + T') (segVel z x T') τ) (segVel z x T' τ) =
        (fun s : ℝ => L (z + (s / T') • (x - z)) ((1 / T') • (x - z))) (τ - t) := by
      intro τ; rw [hpath₂]; rfl
    simp only [e]
    rw [intervalIntegral.integral_comp_sub_right
      (fun s : ℝ => L (z + (s / T') • (x - z)) ((1 / T') • (x - z))) t]
    simp
  refine ⟨t + T', hTpos, ωc, hadm, ⟨k, hstart⟩, ?_⟩
  have hLint₁ : IntervalIntegrable (fun r => L (path z t ω r) (ω r)) volume 0 t := hω2
  have hLint₂ : IntervalIntegrable (fun s : ℝ => L (z + (s / T') • (x - z)) ((1 / T') • (x - z)))
      volume 0 T' := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact hLcont.comp (by fun_prop : Continuous fun s : ℝ =>
      (z + (s / T') • (x - z), (1 / T') • (x - z)))
  unfold segCost
  rw [intervalIntegral.integral_add hLint₁ intervalIntegrable_const,
    intervalIntegral.integral_add hLint₂ intervalIntegrable_const,
    intervalIntegral.integral_add hadm.2 intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [← hseg]
  linarith

/-- **Theorem 7.41** (Tran, `chapter-weakkam.tex`, lines 1787–1794): for a periodic Tonelli
Lagrangian `L` and `c = H̄(0)`, `S(x, y)` is the greatest lower bound of the actions of the paths
from `y + ℤⁿ` to `x`. The proof is that of Theorem 2.47 (`chapter2-HJ.tex`, lines 1719–1800): the
infimum `w` of the actions is a Lipschitz periodic subsolution by dynamic programming, with
`w(y) = 0`, and every periodic subsolution is below every action (Step 1). -/
theorem isGLB_freeTimeAction_aux (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) (x y : Euc n) :
    IsGLB (freeTimeActionValues L c x y) (periodicMetricSubsolution (hamOfTonelli L) c x y) := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hHbdd := hamOfTonelli_bdd hL
  have hHuc := fun R (_ : R > 0) => hH.uniformContinuousOn_ball R
  have hHconv := convexOn_hamOfTonelli hL
  have hHsup := hamOfTonelli_superlinear hL
  have hLcont : Continuous (Function.uncurry L) := hL.contDiff.continuous
  obtain ⟨u, hu⟩ := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨M, hM⟩ := lagrangianOfHamiltonian_bounded_on_ball hHbdd hHconv hHsup (R := 2) two_pos
  rw [lagrangianOfHamiltonian_hamOfTonelli hL] at hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by simp))
  set P : Euc n → Set ℝ := fun x' => freeTimeActionValues L c x' y with hP
  -- the actions of the constant paths at `y`
  have hbase : ∀ t : ℝ, 0 < t → t * (L y 0 + c) ∈ P y := by
    intro t ht
    refine ⟨t, ht, 0, cauchyAdmissible_zero L y t, ⟨0, by ext i; simp [path]⟩, ?_⟩
    simp [path]
    ring
  have hne : ∀ x', (P x').Nonempty := fun x' => by
    have h1 := hbase 1 one_pos
    have h2 := mem_freeTimeActionValues_add_segCost (x := x') (z := y) hL one_pos h1
    exact ⟨_, h2⟩
  have hbdd : ∀ x', BddBelow (P x') := fun x' => by
    refine ⟨u x' - u y, fun r hr => sub_le_of_mem_freeTimeActionValues hL hu hr⟩
  set w : Euc n → ℝ := fun x' => sInf (P x') with hw
  have hdpp : ∀ z x' : Euc n, ∀ T' : ℝ, 0 < T' → w x' ≤ w z + segCost L c z x' T' := by
    intro z x' T' hT'
    have : w x' - segCost L c z x' T' ≤ w z := by
      refine le_csInf (hne z) fun A hA => ?_
      have h1 := csInf_le (hbdd x') (mem_freeTimeActionValues_add_segCost hL hT' hA)
      have h2 : w x' ≤ A + segCost L c z x' T' := h1
      linarith
    linarith
  obtain ⟨K, hK⟩ := lipschitzWith_of_dpp (μ := c) hLcont hM hM0 hdpp
  have hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => hamOfTonelli L x p - c) w := by
    refine isStaticViscositySubsolution_of_dpp (H := hamOfTonelli L) (μ := c) ?_ hHconv hHsup ?_
    · rw [lagrangianOfHamiltonian_hamOfTonelli hL]; exact hLcont
    · rw [lagrangianOfHamiltonian_hamOfTonelli hL]; exact hdpp
  have hper : IsPeriodic w := by
    intro k x'
    have : P (x' + WithLp.toLp 2 fun i => (k i : ℝ)) = P x' :=
      Set.ext fun r => mem_freeTimeActionValues_add_lattice_iff hL k
    simp only [hw, this]
  have hwmem : w ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c := ⟨⟨K, hK⟩, hper, hsub⟩
  have hwy : w y = 0 := by
    refine le_antisymm ?_ (le_csInf (hne y) fun A hA => by
      have := sub_le_of_mem_freeTimeActionValues hL hu hA
      simpa using this)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := ε / (|L y 0 + c| + 1) with ht
    have htpos : 0 < t := by positivity
    have h1 := csInf_le (hbdd y) (hbase t htpos)
    have h2 : w y ≤ t * (L y 0 + c) := h1
    have h3 : t * (L y 0 + c) ≤ ε := by
      calc t * (L y 0 + c) ≤ t * |L y 0 + c| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) htpos.le
        _ ≤ t * (|L y 0 + c| + 1) := by nlinarith
        _ = ε := by rw [ht]; field_simp
    linarith
  refine ⟨fun r hr => ?_, fun b hb => ?_⟩
  · refine csSup_le ⟨u x - u y, Set.mem_image_of_mem _ hu⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact sub_le_of_mem_freeTimeActionValues hL hv hr
  · have hb' : b ≤ w x := le_csInf (hne x) hb
    have hbdd' := periodicMetricSubsolution_bddAbove hH c x y
    have h1 : w x - w y ≤ periodicMetricSubsolution (hamOfTonelli L) c x y :=
      le_periodicMetricSubsolution hH hwmem x y
    linarith

end PDEBase.Control

end
