/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryConverge

/-!
# The smooth pair of the recovery lemma at one scale (packet P7)

Record: `docs/proposals/GR-RECOVERY-2.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

* `patchSource`: the repaired smooth source `S = (1-ζ)(ᾱ ⋆ ρ + ω) + ζ B + ζ' D`
  (`GR-SMOOTH-SOURCE`).
* `recovery_smooth_pair`: for `0 < ε ≤ b - a` and a cutoff `ζ`, the patched function is an element
  `v` of `C¹(Q̄_T)` with `v(T,·) = u_T` (so `v ∈ 𝓘`, hence `C1Cyl.relaxedAdmissible`), with
  `-v_t + H(x,∇v) ≤ S` in the open cylinder and `∇v = (1-ζ)∇ũ + ζ ∇u_T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T ε : ℝ}

/-- The repaired source of step 3: `(1-ζ)(A + ω) + ζ B + ζ' D`. -/
def patchSource (ζ : ℝ → ℝ) (A : SpaceTime N → ℝ) (om B D : ℝ) : SpaceTime N → ℝ :=
  fun z => (1 - ζ z.1) * (A z + om) + ζ z.1 * B + deriv ζ z.1 * D

theorem contDiff_patchSource {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {A : SpaceTime N → ℝ}
    (hA : ContDiff ℝ ∞ A) (om B D : ℝ) : ContDiff ℝ ∞ (patchSource ζ A om B D) := by
  have h1 : ContDiff ℝ ∞ fun z : SpaceTime N => ζ z.1 := hζ.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : SpaceTime N => deriv ζ z.1 :=
    (contDiff_infty_iff_deriv.1 hζ).2.comp contDiff_fst
  unfold patchSource
  exact (((contDiff_const.sub h1).mul (hA.add contDiff_const)).add (h1.mul contDiff_const)).add
    (h2.mul contDiff_const)


section Pair

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

/-- `(D z.2).comp snd` is continuous on the closed cylinder when `D` is continuous on the closed
box. -/
theorem continuousOn_comp_snd {D : Point N → (Point N →L[ℝ] ℝ)} {S : Set (SpaceTime N)}
    (hD : ContinuousOn D (boxClosed a b)) (hS : ∀ z ∈ S, z.2 ∈ boxClosed a b) :
    ContinuousOn
      (fun z : SpaceTime N => (D z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Point N))) S := by
  let sn : (Point N →L[ℝ] ℝ) →L[ℝ] (SpaceTime N →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (SpaceTime N) (Point N) ℝ).flip (ContinuousLinearMap.snd ℝ ℝ _)
  have h1 : ContinuousOn (fun z : SpaceTime N => D z.2) S :=
    hD.comp continuous_snd.continuousOn hS
  exact sn.continuous.comp_continuousOn h1

/-- **The smooth pair at one scale.** For `0 < ε ≤ b - a` (and `ε ≤ 1` is not needed here), a cutoff
`ζ`, the patched function `V = (1-ζ) ũ + ζ (u_T + λ (T-t))` is an element `v` of `C¹(Q̄_T)`,
`v(T,·) = u_T`, `∇v = (1-ζ) ∇ũ + ζ ∇u_T`, and `-v_t + H(x,∇v) ≤ S` in the open cylinder, `S` the
repaired source `patchSource`. -/
theorem recovery_smooth_pair (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r)
    (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ} (hlam0 : lam ≤ 0)
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0)
    (hε : 0 < ε) (hεab : ∀ i, ε ≤ b i - a i) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζ01 : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) (hζ0 : ∀ t, t ≤ T - ε → ζ t = 0)
    (hζ1 : ∀ t, T ≤ t → ζ t = 1) (hζd : ∀ t, 0 ≤ deriv ζ t) {L : NNReal}
    (hL : LipschitzOnWith L uT (Icc a b)) {B : ℝ}
    (hB : ∀ y ∈ boxOpen a b, H y (gradField uT y) ≤ B) :
    ∃ v : C1Cyl a b T, v ∈ termSet a b T uT ∧
      (∀ z ∈ closedCylinder a b T,
        v.val z = patchFun ζ T lam uT (mollU a b T ε lam hε uT d) z) ∧
      (∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤
        patchSource ζ (mollA a b T ε hε d) (omegaBound a b T ε lam uT d CH θ ς r) B
          ((3 * |lam| + L) * ε) z) ∧
      (∀ z ∈ cylinder a b T, ∀ i, v.grad z i =
        (1 - ζ z.1) * fderiv ℝ (mollU a b T ε lam hε uT d) z (0, Pi.single i 1) +
          ζ z.1 * gradField uT z.2 i) := by
  have hab := hp.box_nondeg
  have hU : UniqueDiffOn ℝ (boxClosed a b) := uniqueDiffOn_boxClosed hab
  have hsm := mollU_contDiff hp hHe hd hlam hε
  set u := mollU a b T ε lam hε uT d with hu
  set DuT : Point N → (Point N →L[ℝ] ℝ) := fderivWithin ℝ uT (boxClosed a b) with hDuT
  have hDc : ContinuousOn DuT (boxClosed a b) := hp.uT_c1.continuousOn_fderivWithin hU le_rfl
  have huTc : ContinuousOn uT (boxClosed a b) := hp.uT_c1.continuousOn
  have hcylB : ∀ z ∈ closedCylinder a b T, z.2 ∈ boxClosed a b := fun z hz => hz.2
  let dfun : SpaceTime N → (SpaceTime N →L[ℝ] ℝ) := fun z =>
    patchDer ζ T lam (uT z.2) (DuT z.2) (u z) (fderiv ℝ u z) z.1
  have hζc : Continuous ζ := hζ.continuous
  have hζ'c : Continuous (deriv ζ) := (contDiff_infty_iff_deriv.1 hζ).2.continuous
  have hg : ContinuousOn (patchFun ζ T lam uT u) (closedCylinder a b T) := by
    have h1 : ContinuousOn (fun z : SpaceTime N => uT z.2) (closedCylinder a b T) :=
      huTc.comp continuous_snd.continuousOn hcylB
    unfold patchFun
    exact (((continuous_const.sub (hζc.comp continuous_fst)).mul hsm.continuous).continuousOn).add
      (((hζc.comp continuous_fst).continuousOn).mul
        (h1.add ((continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn)))
  have hdc : ContinuousOn dfun (closedCylinder a b T) := by
    have h1 : ContinuousOn (fun z : SpaceTime N => uT z.2) (closedCylinder a b T) :=
      huTc.comp continuous_snd.continuousOn hcylB
    have h2 := continuousOn_comp_snd (a := a) (b := b) hDc hcylB
    have hdu : Continuous (fun z : SpaceTime N => fderiv ℝ u z) :=
      hsm.continuous_fderiv (by simp)
    unfold dfun patchDer
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact ((continuous_const.sub (hζc.comp continuous_fst)).smul hdu).continuousOn
    · refine ContinuousOn.fun_smul ?_ continuousOn_const
      refine ContinuousOn.sub (ContinuousOn.mul (hζ'c.comp continuous_fst).continuousOn
        ((h1.add ((continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn)).sub
          hsm.continuous.continuousOn))
        (((hζc.comp continuous_fst).mul continuous_const).continuousOn)
    · exact ContinuousOn.fun_smul (hζc.comp continuous_fst).continuousOn h2
  have hder : ∀ z ∈ cylinder a b T, HasFDerivAt (patchFun ζ T lam uT u) (dfun z) z := by
    intro z hz
    have hnhB : boxClosed a b ∈ 𝓝 z.2 :=
      mem_of_superset ((isOpen_boxOpen a b).mem_nhds hz.2) (boxOpen_subset a b)
    have e : DuT z.2 = fderiv ℝ uT z.2 := fderivWithin_of_mem_nhds hnhB
    have := (patched_inequality hp hHe hCH hθ hθr hς hH hd hlam0 hlam hε hεab hζ hζ01 hζ0 hζd
      hL hB hz).1
    simpa [dfun, e] using this
  set V := C1Cyl.ofData a b T (patchFun ζ T lam uT u) dfun hg hdc hder with hV
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hzK : ((T, x) : SpaceTime N) ∈ closedCylinder a b T := ⟨⟨hp.time_pos.le, le_rfl⟩, hx⟩
    rw [C1Cyl.ofData_val hzK]
    simp [patchFun, hζ1 T le_rfl]
  · intro z hz
    exact C1Cyl.ofData_val hz
  · intro z hz
    have hzK := cylinder_subset_closedCylinder a b T hz
    have hnhB : boxClosed a b ∈ 𝓝 z.2 :=
      mem_of_superset ((isOpen_boxOpen a b).mem_nhds hz.2) (boxOpen_subset a b)
    have e : DuT z.2 = fderiv ℝ uT z.2 := fderivWithin_of_mem_nhds hnhB
    have h2 := (patched_inequality hp hHe hCH hθ hθr hς hH hd hlam0 hlam hε hεab hζ hζ01 hζ0 hζd
      hL hB hz).2
    have hdt : V.dt z = dfun z (1, 0) := by simp [C1Cyl.dt, hV, C1Cyl.ofData_der hzK]
    have hgr : V.grad z = fun i => dfun z (0, Pi.single i 1) := by
      funext i; simp [C1Cyl.grad, hV, C1Cyl.ofData_der hzK]
    rw [hdt, hgr]
    simp only [dfun, e]
    exact h2
  · intro z hz i
    have hzK := cylinder_subset_closedCylinder a b T hz
    have hnhB : boxClosed a b ∈ 𝓝 z.2 :=
      mem_of_superset ((isOpen_boxOpen a b).mem_nhds hz.2) (boxOpen_subset a b)
    have e : DuT z.2 = fderiv ℝ uT z.2 := fderivWithin_of_mem_nhds hnhB
    simp [C1Cyl.grad, hV, C1Cyl.ofData_der hzK, dfun, e, patchDer, gradField]

end Pair

end GomesRicciardiChallenge

end
