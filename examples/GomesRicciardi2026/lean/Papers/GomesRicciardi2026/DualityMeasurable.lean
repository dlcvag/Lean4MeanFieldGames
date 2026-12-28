/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityTransfer

/-!
# Joint measurability of the action integrand

Record: `docs/proposals/GR-DUALITY-2.md`. The integral of the action
`F(t,x,m) + m L(x,w/m)` (`def:M`) is treated with the library's `erealIntegral`, whose
finiteness criteria need jointly measurable `F` and `L`. The paper's data are defined (and
hypotheses made) only on the open cylinder and `m ≥ 0`, so the statements are for the pieces
cut off there; they agree with `Fprim` and `LagE` at the points that matter (a.e. for
`m ≥ 0`).

* `Fprim_continuousOn`: `(t,x,s) ↦ F(t,x,max s 0)` is continuous on `Q_T × ℝ` (the joint continuity
  of the primitive despite the possible jump of `f` at `m = 0`, from the library);
* `Fcut_measurable`: the cut-off `F` is jointly measurable;
* `Hstar_measurable`, `Lcut_measurable`: `H^*` and the cut-off `L` are jointly measurable
  (`H^*` is a supremum of continuous functions, hence lower semicontinuous).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- `F` cut off outside the open cylinder, and continued by `F(t,x,0)` for `m < 0`. -/
def Fcut (a b : Point N) (T : ℝ) (f : ℝ → Point N → ℝ → ℝ) (z : SpaceTime N) (s : ℝ) : ℝ :=
  open scoped Classical in if z ∈ cylinder a b T then Fprim f z.1 z.2 (max s 0) else 0

/-- `L(x,·)` cut off outside the open box. -/
def Lcut (a b : Point N) (H : Point N → Point N → ℝ) (z : SpaceTime N)
    (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  open scoped Classical in if z.2 ∈ boxOpen a b then LagE H z.2 v else 0

theorem isOpen_cylinder (a b : Point N) (T : ℝ) : IsOpen (cylinder a b T) :=
  isOpen_Ioo.prod (isOpen_boxOpen a b)

section

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

theorem Fprim_continuousOn :
    ContinuousOn (fun w : SpaceTime N × ℝ => Fprim f w.1.1 w.1.2 (max w.2 0))
      (cylinder a b T ×ˢ univ) := by
  have hg : Continuous (fun zm : ParamSet a b T × ℝ => (zm.1.1.1, zm.1.1.2, zm.2)) := by
    fun_prop
  have hF : ContinuousOn (fun zm : ParamSet a b T × ℝ => f zm.1.1.1 zm.1.1.2 zm.2)
      (univ ×ˢ Ioi 0) :=
    hp.f_continuous.comp hg.continuousOn (fun zm hzm => ⟨zm.1.2.1, zm.1.2.2, hzm.2⟩)
  have hcp := continuous_coupling_primitive
    (fun (z : ParamSet a b T) (m : ℝ) => f z.1.1 z.1.2 m) q C hp.q_gt hp.C_pos hF
    (fun z m hm => hp.f_growth z.1.1 z.2.1 z.1.2 z.2.2 m hm)
  rw [continuousOn_iff_continuous_domRestrict]
  have hφ : Continuous (fun w : ↥(cylinder a b T ×ˢ (univ : Set ℝ)) =>
      ((⟨(w.1.1.1, w.1.1.2), Ioo_subset_Icc_self w.2.1.1, w.2.1.2⟩ : ParamSet a b T),
        max w.1.2 0)) := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_ <;> fun_prop
  exact hcp.comp_continuous hφ (fun w => ⟨mem_univ _, mem_Ici.mpr (le_max_right _ _)⟩)

theorem Fcut_measurable : Measurable (Function.uncurry (Fcut a b T f)) := by
  classical
  have hS : IsOpen (cylinder a b T ×ˢ (univ : Set ℝ)) :=
    (isOpen_cylinder a b T).prod isOpen_univ
  have := (Fprim_continuousOn hp (T := T)).measurable_piecewise (s := cylinder a b T ×ˢ univ)
    (f := fun w : SpaceTime N × ℝ => Fprim f w.1.1 w.1.2 (max w.2 0)) (g := fun _ => 0)
    continuousOn_const hS.measurableSet
  convert this using 1
  funext w
  simp [Function.uncurry, Fcut, Set.piecewise]

theorem Hstar_measurable : Measurable (fun w : Point N × Point N =>
    open scoped Classical in if w.1 ∈ boxOpen a b then Hstar H w.1 w.2 else 0) := by
  classical
  set S : Set (Point N × Point N) := {w | w.1 ∈ boxOpen a b} with hS
  have hSm : MeasurableSet S := (measurableSet_boxOpen a b).preimage measurable_fst
  have hlsc : LowerSemicontinuous (fun w : ↥S => Hstar H w.1.1 w.1.2) := by
    have hc : ∀ y : Point N, LowerSemicontinuous (fun w : ↥S => y ⬝ w.1.2 - H w.1.1 y) := by
      intro y
      refine Continuous.lowerSemicontinuous ?_
      refine Continuous.sub ?_ ?_
      · unfold dotProduct; fun_prop
      · have hHc : ContinuousOn (fun xp : Point N × Point N => H xp.1 xp.2)
            (boxOpen a b ×ˢ univ) := hp.H_continuous
        exact hHc.comp_continuous (f := fun w : ↥S => (w.1.1, y))
          (by fun_prop) (fun w => ⟨w.2, mem_univ _⟩)
    exact lowerSemicontinuous_ciSup (f := fun y (w : ↥S) => y ⬝ w.1.2 - H w.1.1 y)
      (fun w => Hstar_bddAbove hp w.2 w.1.2) hc
  refine measurable_of_restrict_of_restrict_compl hSm ?_ ?_
  · have : S.domRestrict (fun w : Point N × Point N =>
        if w.1 ∈ boxOpen a b then Hstar H w.1 w.2 else 0) = fun w : ↥S => Hstar H w.1.1 w.1.2 := by
      funext w
      have hw : w.1.1 ∈ boxOpen a b := w.2
      simp [Set.domRestrict, hw]
    rw [this]; exact hlsc.measurable
  · have : Sᶜ.domRestrict (fun w : Point N × Point N =>
        if w.1 ∈ boxOpen a b then Hstar H w.1 w.2 else 0) = fun _ => 0 := by
      funext w
      have hw : w.1.1 ∉ boxOpen a b := w.2
      simp [Set.domRestrict, hw]
    rw [this]; exact measurable_const

theorem Lcut_measurable : Measurable (Function.uncurry (Lcut a b H)) := by
  classical
  have h := (Hstar_measurable hp (T := T)).comp
    (show Measurable (fun w : SpaceTime N × EuclideanSpace ℝ (Fin N) =>
        (w.1.2, -(WithLp.ofLp w.2))) by
      refine Measurable.prodMk (measurable_snd.comp measurable_fst) ?_
      exact (continuous_neg.comp (PiLp.continuous_ofLp 2 _)).measurable.comp measurable_snd)
  convert h using 1
  funext w
  simp [Function.uncurry, Lcut, LagE]

end

end GomesRicciardiChallenge
end
