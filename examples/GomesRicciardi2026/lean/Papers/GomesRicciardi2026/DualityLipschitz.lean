/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityUnique

/-!
# `C¹` tests are Lipschitz tests (the easy half of `gap:affine-tests`)

Record: `docs/proposals/GR-DUALITY-2.md`. The dual constraint is obtained from the
Fenchel–Rockafellar step against `C¹` pairs (`dual_maximizer_affine`), while the paper's `𝓜` uses
`W^{1,∞}` tests (`TestLip`). The easy direction, used for the *lower bound* of the primal value and
for the minimality of the dual maximizer in `𝓜`, is that a `C¹` pair vanishing at `T` is a Lipschitz
test with the same derivatives:

* `closure_cylinder`: `closure Q_T = Q̄_T`;
* `C1Cyl.toTestLip`: the pair `ξ`, as a function on `ℝ × ℝᴺ`, is Lipschitz on `Q̄_T` (mean value
  theorem on the open cylinder, then closure), with `∂_t ξ = ξ_t`, `∇ξ` in `Q_T`;
* `c1_equation_of_admissible`: an admissible pair satisfies the continuity equation against all
  `C¹` pairs vanishing at `T`.

The converse direction (`C¹ ⇒ W^{1,∞}`) is the second half of `gap:affine-tests`, not proved
here (it is in `DualityLipschitzExt.lean`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

theorem closure_cylinder (hT : 0 < T) (hab : ∀ i, a i < b i) :
    closure (cylinder a b T) = closedCylinder a b T := by
  unfold cylinder closedCylinder boxOpen boxClosed
  rw [closure_prod_eq, closure_Ioo hT.ne, closure_pi_set]
  simp [closure_Ioo (hab _).ne]

theorem C1Cyl.hasFDerivAt_val (ξ : C1Cyl a b T) {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    HasFDerivAt ξ.val (ξ.der z) z := by
  have hz' : z ∈ interior (closedCylinder a b T) := by
    rw [interior_closedCylinder]; exact hz
  exact ξ.2 z hz'

theorem C1Cyl.fderiv_val (ξ : C1Cyl a b T) {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    fderiv ℝ ξ.val z = ξ.der z := (ξ.hasFDerivAt_val hz).fderiv

theorem C1Cyl.lipschitzOn (hT : 0 < T) (hab : ∀ i, a i < b i) (ξ : C1Cyl a b T) :
    ∃ K : NNReal, LipschitzOnWith K ξ.val (closedCylinder a b T) := by
  refine ⟨‖ξ‖₊, ?_⟩
  have hconv : Convex ℝ (cylinder a b T) :=
    (convex_Ioo 0 T).prod (convex_pi fun i _ => convex_Ioo (a i) (b i))
  have h1 : LipschitzOnWith ‖ξ‖₊ ξ.val (cylinder a b T) :=
    hconv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz => (ξ.hasFDerivAt_val hz).hasFDerivWithinAt)
      (fun z _ => by
        rw [← NNReal.coe_le_coe]; exact ξ.norm_der_le z)
  have := LipschitzOnWith.closure (by rw [closure_cylinder hT hab]; exact ξ.continuousOn_val) h1
  rwa [closure_cylinder hT hab] at this

/-- A `C¹` pair vanishing at `T` is a Lipschitz test with the same derivatives in `Q_T`. -/
theorem C1Cyl.exists_testLip (hT : 0 < T) (hab : ∀ i, a i < b i) (ξ : C1Cyl a b T)
    (hξ : ξ ∈ topVanish a b T) :
    ∃ ξ' : TestLip N a b T, (∀ z ∈ closedCylinder a b T, ξ'.toFun z = ξ.val z) ∧
      ∀ z ∈ cylinder a b T, ξ'.timeDeriv z = ξ.dt z ∧ ξ'.spaceGrad z = ξ.grad z := by
  obtain ⟨K, hK⟩ := ξ.lipschitzOn hT hab
  refine ⟨⟨ξ.val, ⟨K, hK⟩, fun x hx => ?_⟩, fun z _ => rfl, fun z hz => ?_⟩
  · have hmem : ((T, x) : SpaceTime N) ∈ closedCylinder a b T := ⟨⟨hT.le, le_rfl⟩, hx⟩
    rw [C1Cyl.val_of_mem ξ hmem]
    exact hξ ⟨(T, x), hmem⟩ rfl
  · refine ⟨?_, ?_⟩
    · simp only [TestLip.timeDeriv, C1Cyl.dt, ξ.fderiv_val hz]
    · funext i
      simp only [TestLip.spaceGrad, C1Cyl.grad, ξ.fderiv_val hz]

section FromAdmissible

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- An admissible pair satisfies the continuity equation against every `C¹` pair vanishing at `T`
(restriction of the equation for Lipschitz tests). -/
theorem c1_equation_of_admissible {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hm : IsAdmissible a b T m0 j m w) (ξ : C1Cyl a b T) (hξ : ξ ∈ topVanish a b T) :
    (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0 := by
  have hab : ∀ i, a i < b i := hp.box_nondeg
  obtain ⟨ξ', h1, h2⟩ := ξ.exists_testLip hp.time_pos hab hξ
  have e := hm.equation ξ'
  have hA : (∫ z, (m z * ξ'.timeDeriv z + w z ⬝ ξ'.spaceGrad z) ∂(cylMeasure a b T)) =
      ∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    rw [(h2 z hz).1, (h2 z hz).2]
  have hB : (∫ x, ξ'.toFun (0, x) * m0 x ∂(boxMeasure a b)) =
      ∫ x, ξ.val (0, x) * m0 x ∂(boxMeasure a b) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [h1 (0, x) ⟨⟨le_rfl, hp.time_pos.le⟩, boxOpen_subset a b hx⟩]
  have hC : (∫ z, j z * ξ'.toFun z ∂(lateralMeasure a b T)) =
      ∫ z, j z * ξ.val z ∂(lateralMeasure a b T) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
    rw [h1 z (lateralSet_subset a b T hz)]
  rw [hA, hB, hC] at e
  unfold lamFun
  linarith

end FromAdmissible

end GomesRicciardiChallenge
end
