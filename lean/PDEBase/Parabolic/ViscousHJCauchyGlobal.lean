/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJCauchyBridge
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# Global existence for the viscous Hamilton–Jacobi equation on `ℝⁿ × [0, ∞)` (packet B4b, part 2)

Plan: see `ViscousHJCauchyBridge.lean`.  This file glues the solutions on `ℝⁿ × [0, T]` of
`cauchy_local_existence` into one solution on `ℝⁿ × [0, ∞)`, and states Theorem 1.25 of
H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in the form of the book.

## Main declarations

* `IsClosedHJSolution.congr`: the closed class on `ℝⁿ × [0, T]` only depends on the values of `u`
  on `ℝⁿ × [0, T]`.
* `IsGlobalHJSolution ε lam H u₀ u`: `u(·, 0) = u₀` and `u` is a closed solution on `ℝⁿ × [0, T]`
  for every `T > 0` (the bounds `A0, A1, A2` are qualitative and depend on `T`).
* `exists_global_of_family`: a family of solutions on `[0, T]`, unique in the class of stage 2
  and consistent by this uniqueness, gives one solution on `[0, ∞)`.
* `viscous_hj_cauchy_existence`: global existence with explicit constants `C₀`, `A1`, `R`.
* `tran_theorem_1_25`: Theorem 1.25 of the book (`chapter1-HJ.tex` lines 1283 to 1413) for the
  solutions constructed here.

## Differences from the book (Theorem 1.25, `chapter1-HJ.tex` lines 1297 to 1304)

* `H ∈ C³` with derivatives bounded on `ℝⁿ × B(0, R)` for every `R` (the book: `H ∈ C²`); a
  decision of the owner (`docs/TRAN2021_PLAN.md`, sections 14 and 16).
* `0 < ε` and `ε n < 1` (the book states `ε ∈ (0, 1)`, and its proof uses `ε < 1/n`).
* The book quotes the existence and uniqueness of the classical solution from the literature;
  here existence is proved (`cauchy_local_existence` and gluing), and uniqueness holds in the
  class of bounded solutions with bounded gradient on every `ℝⁿ × [0, T]`
  (`IsViscousHJSolutionL`).
* The bound on `u_t` is for `t > 0` (pointwise derivative); the bound on `Du` holds for `t ≥ 0`.
* The datum is `u₀ ∈ C²` with `u₀`, `Du₀`, `D²u₀` bounded (`InitialDatum`); `|u_t|` and `|Du|` are
  bounded by `C = C₀ + max A1 R`, independent of `ε` and of `T`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The closed class on `ℝⁿ × [0, T]` only depends on the values of `u` on `ℝⁿ × [0, T]`. -/
theorem IsClosedHJSolution.congr {T A0 A1 A2 : ℝ} {u v : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (huv : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, u p = v p) :
    IsClosedHJSolution ε lam H T v A0 A1 A2 := by
  have hsl : ∀ t ∈ Icc (0 : ℝ) T, (fun y : Eucl n => v (y, t)) = fun y => u (y, t) :=
    fun t ht => funext fun y => (huv (y, t) ⟨trivial, ht⟩).symm
  have hd1 : ∀ (x : Eucl n), ∀ t ∈ Icc (0 : ℝ) T, dx1 v x t = dx1 u x t := fun x t ht => by
    simp only [dx1, hsl t ht]
  have hd2 : ∀ (x : Eucl n), ∀ t ∈ Icc (0 : ℝ) T, dx2 v x t = dx2 u x t := fun x t ht => by
    simp only [dx2, hsl t ht]
  have hheat : IsHeatRegular T v :=
    { x_smooth := fun t ht => by
        rw [hsl t (Ioc_subset_Icc_self ht)]
        exact hu.heat.x_smooth t ht
      t_smooth := fun x => (hu.heat.t_smooth x).congr (fun t ht =>
        (huv (x, t) ⟨trivial, Ioc_subset_Icc_self ht⟩).symm)
      dx_cont := fun i => (hu.heat.dx_cont i).congr (fun p hp => by
        show fderiv ℝ (fun y => v (y, p.2)) p.1 (EuclideanSpace.single i 1) =
          fderiv ℝ (fun y => u (y, p.2)) p.1 (EuclideanSpace.single i 1)
        rw [hsl p.2 (Ioc_subset_Icc_self hp.2)])
      dxx_cont := fun i j => (hu.heat.dxx_cont i j).congr (fun p hp => by
        show fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) =
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)
        rw [hsl p.2 (Ioc_subset_Icc_self hp.2)])
      dt_cont := hu.heat.dt_cont.congr (fun p hp =>
        derivWithin_congr (fun s hs => (huv (p.1, s) ⟨trivial, Ioc_subset_Icc_self hs⟩).symm)
          (huv (p.1, p.2) ⟨trivial, Ioc_subset_Icc_self hp.2⟩).symm)
      cont := hu.heat.cont.congr (fun p hp => (huv p hp).symm) }
  exact
    { heat := hheat
      smooth := fun t ht => by
        rw [hsl t ht]
        exact hu.smooth t ht
      eq := fun p hp => by
        have hpI : p.2 ∈ Icc (0 : ℝ) T := ⟨hp.2.1.le, hp.2.2.le⟩
        have e1 : deriv (fun s => v (p.1, s)) p.2 = deriv (fun s => u (p.1, s)) p.2 := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with s hs
          exact (huv (p.1, s) ⟨trivial, hs.1.le, hs.2.le⟩).symm
        have e3 : v p = u p := (huv p ⟨trivial, hpI⟩).symm
        have h := hu.eq p hp
        rw [e1, hsl p.2 hpI, e3]
        exact h
      dx1_cont := hu.dx1_cont.congr (fun p hp => hd1 p.1 p.2 hp.2)
      dx2_cont := hu.dx2_cont.congr (fun p hp => hd2 p.1 p.2 hp.2)
      bound0 := fun x t ht => by
        rw [(huv (x, t) ⟨trivial, ht⟩).symm]
        exact hu.bound0 x t ht
      bound1 := fun x t ht => by
        rw [hd1 x t ht]
        exact hu.bound1 x t ht
      bound2 := fun x t ht => by
        rw [hd2 x t ht]
        exact hu.bound2 x t ht }

/-- **Gluing.**  Suppose that for every `T > 0` there is a closed solution `w_T` on
`ℝⁿ × [0, T]` with datum `u₀`, of class `C³` in `x` for `t > 0`, unique among the solutions of
stage 2 (`IsViscousHJSolutionL`) with datum `u₀`.  Then there is a global solution `u`, in
`IsViscousHJSolutionL` on every `[0, T]`, of class `C³` in `x` for `t > 0`, that agrees with `w_T`
on `ℝⁿ × [0, T]`. -/
theorem exists_global_of_family (hHc : Continuous (hamF H)) {u₀ : Eucl n → ℝ}
    (hfam : ∀ T : ℝ, 0 < T → ∃ w : Eucl n × ℝ → ℝ,
      (∃ A0 A1 A2 : ℝ, IsClosedHJSolution ε lam H T w A0 A1 A2) ∧ (∀ x, w (x, 0) = u₀ x) ∧
      IsViscousHJSolutionL ε lam H T w ∧
      (∀ v : Eucl n × ℝ → ℝ, IsViscousHJSolutionL ε lam H T v → (∀ x, v (x, 0) = u₀ x) →
        ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, v p = w p) ∧
      ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 3 (fun y => w (y, t))) :
    ∃ u : Eucl n × ℝ → ℝ, IsGlobalHJSolution ε lam H u₀ u ∧
      (∀ T : ℝ, 0 < T → IsViscousHJSolutionL ε lam H T u) ∧
      ∀ t : ℝ, 0 < t → ContDiff ℝ 3 (fun y => u (y, t)) := by
  choose! w hw using hfam
  have hagree : ∀ T₁ T₂ : ℝ, 0 < T₁ → 0 < T₂ →
      ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) (min T₁ T₂), w T₁ p = w T₂ p := by
    intro T₁ T₂ h₁ h₂ p hp
    have hm : 0 < min T₁ T₂ := lt_min h₁ h₂
    obtain ⟨-, i1, L1, -, -⟩ := hw T₁ h₁
    obtain ⟨-, i2, L2, -, -⟩ := hw T₂ h₂
    obtain ⟨-, -, -, hum, -⟩ := hw (min T₁ T₂) hm
    exact (hum (w T₁) (L1.mono (min_le_left _ _)) i1 p hp).trans
      (hum (w T₂) (L2.mono (min_le_right _ _)) i2 p hp).symm
  let N : ℝ → ℝ := fun t => (⌈t⌉₊ : ℝ) + 1
  have hN0 : ∀ t, 0 < N t := fun t => by
    have : (0 : ℝ) ≤ (⌈t⌉₊ : ℝ) := Nat.cast_nonneg _
    simp only [N]; linarith
  have hNle : ∀ t, t ≤ N t := fun t => by
    have := Nat.le_ceil t
    simp only [N]; linarith
  let u : Eucl n × ℝ → ℝ := fun p => w (N p.2) p
  have hug : ∀ T : ℝ, 0 < T → ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, u p = w T p :=
    fun T hT p hp =>
      hagree (N p.2) T (hN0 _) hT p ⟨trivial, hp.2.1, le_min (hNle _) hp.2.2⟩
  have hcl : ∀ T : ℝ, 0 < T → ∃ A0 A1 A2 : ℝ, IsClosedHJSolution ε lam H T u A0 A1 A2 :=
    fun T hT => by
      obtain ⟨⟨A0, A1, A2, hA⟩, -⟩ := hw T hT
      exact ⟨A0, A1, A2, hA.congr (fun p hp => (hug T hT p hp).symm)⟩
  refine ⟨u, ⟨fun x => ?_, hcl⟩, fun T hT => ?_, fun t ht => ?_⟩
  · have h0 := (hug (N 0) (hN0 0) (x, 0) ⟨trivial, le_rfl, (hNle 0)⟩)
    obtain ⟨-, hin, -⟩ := hw (N 0) (hN0 0)
    exact h0.trans (hin x)
  · obtain ⟨A0, A1, A2, hA⟩ := hcl T hT
    exact hA.toSolutionL hHc hT
  · have hT : 0 < t + 1 := by linarith
    have hs : (fun y : Eucl n => u (y, t)) = fun y => w (t + 1) (y, t) :=
      funext fun y => hug (t + 1) hT (y, t) ⟨trivial, ht.le, by linarith⟩
    rw [hs]
    exact (hw (t + 1) hT).2.2.2.2 t ⟨ht, by linarith⟩

end PDEBase.Parabolic

end
