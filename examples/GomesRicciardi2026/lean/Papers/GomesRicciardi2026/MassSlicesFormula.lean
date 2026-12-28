/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.MassSlicesPairing

/-!
# `generalformula`: the weak equation with time-dependent tests, up to every time `t`

Record: `docs/proposals/GR-SLICES.md`. The Corollary of the paper (1002–1064): for an
admissible pair `(m, w)`, every `t ∈ [0,T]` and every function `ξ` Lipschitz on `Q̄_T` (no
vanishing at `T` is required)

`∬_{Q_t} (m ξ_s + w·∇ξ) + ∫ ξ(0,x) m₀ + ∫_{(0,t)×∂Ω} j ξ = ⟨m(t), ξ(t,·)⟩`

with `⟨m(t),·⟩ = slicePairing`. The proof is the paper's: the test `(ξ − ξ(t,·)) 1_{s<t}` is a
Lipschitz test vanishing at `T`, and in the weak equation the term `∫ w·∇ξ(t,·)` is the pairing
(a definition here, a consequence of the normal-trace theorem in the paper).

* `cutTest`, `lipschitzWith_cutTest`: the test `(g − g(t,·)) 1_{s<t}` is `2K`-Lipschitz;
* `generalformula_lip`: for a globally Lipschitz `g`;
* `generalformula`: for `ξ` Lipschitz on `Q̄_T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ}
  {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}

/-- The test `(g − g(t,·)) 1_{s<t}` of the proof of `generalformula` (1013–1018). -/
def cutTest (g : SpaceTime N → ℝ) (t : ℝ) (z : SpaceTime N) : ℝ :=
  if z.1 < t then g z - g (t, z.2) else 0

theorem lipschitzWith_cutTest {g : SpaceTime N → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (t : ℝ) :
    LipschitzWith (2 * K) (cutTest g t) := by
  have hd : ∀ x y : SpaceTime N, dist (g x) (g y) ≤ K * dist x y := fun x y => hg.dist_le_mul x y
  have hx1 : ∀ x y : SpaceTime N, dist x.1 y.1 ≤ dist x y := fun x y => by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have hmid : ∀ x : SpaceTime N, dist (g x) (g (t, x.2)) ≤ K * |x.1 - t| := fun x => by
    refine (hd x (t, x.2)).trans ?_
    rw [Prod.dist_eq]
    simp [Real.dist_eq]
  have half : ∀ x y : SpaceTime N, x.1 < t → t ≤ y.1 →
      dist (cutTest g t x) (cutTest g t y) ≤ K * dist x y := by
    intro x y hx hy
    simp only [cutTest, ite_eq_left hx, ite_eq_right (not_lt.2 hy), Real.dist_eq, sub_zero]
    have h1 := hmid x
    rw [Real.dist_eq] at h1
    have h2 : |x.1 - t| ≤ dist x y := by
      have h3 : |x.1 - t| ≤ |x.1 - y.1| := by
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      exact h3.trans (by simpa [Real.dist_eq] using hx1 x y)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have e : ((2 * K : ℝ≥0) : ℝ) = 2 * K := by push_cast; ring
  rw [e]
  have hxy : 0 ≤ dist x y := dist_nonneg
  by_cases hx : x.1 < t <;> by_cases hy : y.1 < t
  · simp only [cutTest, ite_eq_left hx, ite_eq_left hy]
    have a1 := hd x y
    have a2 := hd (t, x.2) (t, y.2)
    have h3 : dist ((t, x.2) : SpaceTime N) (t, y.2) = dist x.2 y.2 := by
      rw [Prod.dist_eq]; simp
    have h4 : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [h3] at a2
    calc dist (g x - g (t, x.2)) (g y - g (t, y.2))
        ≤ dist (g x) (g y) + dist (g (t, x.2)) (g (t, y.2)) := dist_sub_sub_le _ _ _ _
      _ ≤ K * dist x y + K * dist x.2 y.2 := add_le_add a1 a2
      _ ≤ 2 * K * dist x y := by nlinarith
  · have := half x y hx (not_lt.1 hy)
    nlinarith
  · have h := half y x hy (not_lt.1 hx)
    rw [dist_comm (cutTest g t x) (cutTest g t y), dist_comm x y]
    have := dist_nonneg (x := y) (y := x)
    nlinarith
  · simp [cutTest, hx, hy]
    positivity

theorem integrable_mul_cont_box (hm0 : Integrable m0 (boxMeasure a b)) {f : Point N → ℝ}
    (hf : Continuous f) : Integrable (fun x => f x * m0 x) (boxMeasure a b) := by
  obtain ⟨C, hC⟩ := (isCompact_boxClosed a b).exists_bound_of_continuousOn hf.continuousOn
  refine hm0.bdd_mul (c := C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_boxOpen a b] with x hx using hC x (boxOpen_subset a b hx)

theorem integrable_lateral_mul_cont (hab : ∀ i, a i ≤ b i) {t : ℝ}
    (hj : Integrable j (lateralMeasure a b t)) {f : SpaceTime N → ℝ} (hf : Continuous f) :
    Integrable (fun z => j z * f z) (lateralMeasure a b t) := by
  obtain ⟨C, hC⟩ := (isCompact_closedCylinder a b t).exists_bound_of_continuousOn hf.continuousOn
  refine hj.mul_bdd (c := C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_lateralSet a b t hab] with z hz using hC z (lateralSet_subset a b t hz)

theorem slicePairing_congr (hab : ∀ i, a i ≤ b i) {φ ψ : Point N → ℝ}
    (h : ∀ x ∈ boxClosed a b, φ x = ψ x) (t : ℝ) :
    slicePairing a b m0 j w t φ = slicePairing a b m0 j w t ψ := by
  unfold slicePairing
  have hg : ∀ x ∈ boxOpen a b, gradField φ x = gradField ψ x := by
    intro x hx
    have : φ =ᶠ[𝓝 x] ψ := Filter.eventuallyEq_of_mem ((isOpen_boxOpen a b).mem_nhds hx)
      (fun y hy => h y (boxOpen_subset a b hy))
    funext i
    simp only [gradField, this.fderiv_eq]
  have c1 : (∫ z, (w z ⬝ gradField φ z.2) ∂(cylMeasure a b t)) =
      ∫ z, (w z ⬝ gradField ψ z.2) ∂(cylMeasure a b t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b t)] with z hz
    rw [hg z.2 hz.2]
  have c2 : (∫ x, φ x * m0 x ∂(boxMeasure a b)) = ∫ x, ψ x * m0 x ∂(boxMeasure a b) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [h x (boxOpen_subset a b hx)]
  have c3 : (∫ z, j z * φ z.2 ∂(lateralMeasure a b t)) =
      ∫ z, j z * ψ z.2 ∂(lateralMeasure a b t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_lateralSet a b t hab] with z hz
    rw [h z.2 hz.2.1]
  rw [c1, c2, c3]

/-- **`generalformula`** for a globally Lipschitz function. -/
theorem generalformula_lip (hT : 0 < T) (hab : ∀ i, a i < b i)
    (hm0 : Integrable m0 (boxMeasure a b)) (hj : Integrable j (lateralMeasure a b T))
    (hadm : IsAdmissible a b T m0 j m w) {g : SpaceTime N → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ z, (m z * lipDt g z + w z ⬝ lipDx g z) ∂(cylMeasure a b t))
      + (∫ x, g (0, x) * m0 x ∂(boxMeasure a b)) + ∫ z, j z * g z ∂(lateralMeasure a b t)
      = slicePairing a b m0 j w t (fun x => g (t, x)) := by
  set ψ : Point N → ℝ := fun x => g (t, x) with hψ
  have hψL : LipschitzWith K ψ := by
    have := hg.comp (LipschitzWith.prodMk_left t)
    have h2 : LipschitzWith K (g ∘ Prod.mk t) := by simpa using this
    exact h2
  have hjt : Integrable j (lateralMeasure a b t) := hj.mono_measure (lateralMeasure_mono a b htT)
  have hmt : Integrable m (cylMeasure a b t) :=
    hadm.integrable_m.mono_measure (cylMeasure_mono a b htT)
  have hwt : ∀ i, Integrable (fun z => w z i) (cylMeasure a b t) := fun i =>
    (hadm.integrable_w i).mono_measure (cylMeasure_mono a b htT)
  -- the test
  let ξ' : TestLip N a b T :=
    ⟨cutTest g t, ⟨2 * K, (lipschitzWith_cutTest hg t).lipschitzOnWith⟩, fun x _ => by
      simp [cutTest, not_lt.2 htT]⟩
  have e := hadm.equation ξ'
  -- the bulk term
  have hI1 : Integrable (fun z => m z * lipDt g z + w z ⬝ lipDx g z) (cylMeasure a b t) :=
    (integrable_mul_lipDt hg hmt).add (integrable_dot_lipDx hwt hg)
  have hI2 : Integrable (fun z => w z ⬝ gradField ψ z.2) (cylMeasure a b t) :=
    integrable_dot_gradField hwt hψL
  have hnull : (volume : Measure (SpaceTime N)) {z | z.1 = t} = 0 := by
    rw [show {z : SpaceTime N | z.1 = t} = {t} ×ˢ (univ : Set (Point N)) from by ext; simp,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hbulk : (∫ z, (m z * ξ'.timeDeriv z + w z ⬝ ξ'.spaceGrad z) ∂(cylMeasure a b T)) =
      (∫ z, (m z * lipDt g z + w z ⬝ lipDx g z) ∂(cylMeasure a b t))
        - ∫ z, w z ⬝ gradField ψ z.2 ∂(cylMeasure a b t) := by
    have hae : ∀ᵐ z ∂(cylMeasure a b T), (m z * ξ'.timeDeriv z + w z ⬝ ξ'.spaceGrad z) =
        ({z : SpaceTime N | z.1 < t}).indicator (fun z =>
          (m z * lipDt g z + w z ⬝ lipDx g z) - w z ⬝ gradField ψ z.2) z := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_differentiableAt_lip hg, ae_differentiableAt_snd hψL,
        measure_eq_zero_iff_ae_notMem.1 hnull] with z h1 h2 h3
      have h3' : z.1 ≠ t := h3
      rcases lt_or_gt_of_ne h3' with hz | hz
      · have hev : cutTest g t =ᶠ[𝓝 z] fun y => g y - (ψ ∘ Prod.snd) y := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
          simp [cutTest, show y.1 < t from hy, hψ]
        have hD : HasFDerivAt (cutTest g t) (fderiv ℝ g z - (fderiv ℝ ψ z.2).comp
            (ContinuousLinearMap.snd ℝ ℝ (Point N))) z :=
          (h1.hasFDerivAt.sub (h2.hasFDerivAt.comp z hasFDerivAt_snd)).congr_of_eventuallyEq hev
        have hfd := hD.fderiv
        have ht1 : ξ'.timeDeriv z = lipDt g z := by
          change fderiv ℝ (cutTest g t) z (1, 0) = _
          rw [hfd]; simp [lipDt]
        have hsg : ξ'.spaceGrad z = lipDx g z - gradField ψ z.2 := by
          funext i
          change fderiv ℝ (cutTest g t) z (0, Pi.single i 1) = _
          rw [hfd]; simp [lipDx, gradField]
        rw [ht1, hsg, dotProduct_sub, Set.indicator_of_mem (show z ∈ {z : SpaceTime N | z.1 < t}
          from hz)]
        ring
      · have hev : cutTest g t =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
          simp [cutTest, not_lt.2 (le_of_lt (show t < y.1 from hy))]
        have hfd : fderiv ℝ (cutTest g t) z = 0 := by
          rw [hev.fderiv_eq]; simp
        have ht1 : ξ'.timeDeriv z = 0 := by
          change fderiv ℝ (cutTest g t) z (1, 0) = _
          rw [hfd]; simp
        have hsg : ξ'.spaceGrad z = 0 := by
          funext i
          change fderiv ℝ (cutTest g t) z (0, Pi.single i 1) = _
          rw [hfd]; simp
        rw [ht1, hsg, Set.indicator_of_notMem (show z ∉ {z : SpaceTime N | z.1 < t} from
          not_lt.2 hz.le)]
        simp
    rw [integral_congr_ae hae, integral_indicator (measurableSet_lt measurable_fst
      measurable_const), cylMeasure_restrict_lt a b htT, integral_sub hI1 hI2]
  -- the initial term
  have hinit1 : Integrable (fun x => g (0, x) * m0 x) (boxMeasure a b) :=
    integrable_mul_cont_box hm0 (hg.continuous.comp (continuous_const.prodMk continuous_id))
  have hinit2 : Integrable (fun x => ψ x * m0 x) (boxMeasure a b) :=
    integrable_mul_cont_box hm0 hψL.continuous
  have hinit : (∫ x, ξ'.toFun (0, x) * m0 x ∂(boxMeasure a b)) =
      (∫ x, g (0, x) * m0 x ∂(boxMeasure a b)) - ∫ x, ψ x * m0 x ∂(boxMeasure a b) := by
    rw [← integral_sub hinit1 hinit2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change cutTest g t (0, x) * m0 x = _
    by_cases h0 : 0 < t
    · simp [cutTest, h0, hψ, sub_mul]
    · have : t = 0 := le_antisymm (not_lt.1 h0) ht0
      subst this
      simp [cutTest, hψ]
  -- the lateral term
  have hlat1 : Integrable (fun z => j z * g z) (lateralMeasure a b t) :=
    integrable_lateral_mul_cont (fun i => (hab i).le) hjt hg.continuous
  have hlat2 : Integrable (fun z => j z * ψ z.2) (lateralMeasure a b t) :=
    integrable_lateral_mul_cont (fun i => (hab i).le) hjt (hψL.continuous.comp continuous_snd)
  have hlat : (∫ z, j z * ξ'.toFun z ∂(lateralMeasure a b T)) =
      (∫ z, j z * g z ∂(lateralMeasure a b t)) - ∫ z, j z * ψ z.2 ∂(lateralMeasure a b t) := by
    have : (fun z => j z * ξ'.toFun z) = ({z : SpaceTime N | z.1 < t}).indicator
        (fun z => j z * g z - j z * ψ z.2) := by
      funext z
      by_cases hz : z.1 < t
      · simp [ξ', cutTest, hz, hψ, mul_sub]
      · simp [ξ', cutTest, hz]
    rw [this, integral_indicator (measurableSet_lt measurable_fst measurable_const),
      lateralMeasure_restrict_lt a b htT, integral_sub hlat1 hlat2]
  rw [hbulk, hinit, hlat] at e
  unfold slicePairing
  linarith

/-- **`generalformula`** (1002–1064): for an admissible pair, every `t ∈ [0,T]` and every `ξ`
Lipschitz on `Q̄_T`,
`∬_{Q_t} (m ξ_s + w·∇ξ) + ∫ ξ(0)m₀ + ∫_{(0,t)×∂Ω} jξ = ⟨m(t), ξ(t,·)⟩`. -/
theorem generalformula (hT : 0 < T) (hab : ∀ i, a i < b i)
    (hm0 : Integrable m0 (boxMeasure a b)) (hj : Integrable j (lateralMeasure a b T))
    (hadm : IsAdmissible a b T m0 j m w) {ξ : SpaceTime N → ℝ}
    (hξ : ∃ K : ℝ≥0, LipschitzOnWith K ξ (closedCylinder a b T)) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) :
    (∫ z, (m z * fderiv ℝ ξ z (1, 0) + w z ⬝ (fun i => fderiv ℝ ξ z (0, Pi.single i 1)))
        ∂(cylMeasure a b t))
      + (∫ x, ξ (0, x) * m0 x ∂(boxMeasure a b)) + ∫ z, j z * ξ z ∂(lateralMeasure a b t)
      = slicePairing a b m0 j w t (fun x => ξ (t, x)) := by
  obtain ⟨K, hK⟩ := hξ
  obtain ⟨g, hg, hgeq⟩ := hK.extend_real
  have core := generalformula_lip hT hab hm0 hj hadm hg ht0 htT
  have hcyl : ∀ z ∈ cylinder a b t, z ∈ closedCylinder a b T := fun z hz =>
    cylinder_subset_closedCylinder a b T (cylinder_mono a b htT hz)
  have e1 : (∫ z, (m z * fderiv ℝ ξ z (1, 0) + w z ⬝ (fun i => fderiv ℝ ξ z (0, Pi.single i 1)))
        ∂(cylMeasure a b t)) =
      ∫ z, (m z * lipDt g z + w z ⬝ lipDx g z) ∂(cylMeasure a b t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b t)] with z hz
    have hn : closedCylinder a b T ∈ 𝓝 z :=
      mem_of_superset ((isOpen_cylinder a b T).mem_nhds
        (cylinder_mono a b htT hz)) (cylinder_subset_closedCylinder a b T)
    have hev : ξ =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem hn hgeq
    rw [hev.fderiv_eq]; rfl
  have e2 : (∫ x, ξ (0, x) * m0 x ∂(boxMeasure a b)) = ∫ x, g (0, x) * m0 x ∂(boxMeasure a b) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [hgeq (show ((0 : ℝ), x) ∈ closedCylinder a b T from
      ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩)]
  have e3 : (∫ z, j z * ξ z ∂(lateralMeasure a b t)) = ∫ z, j z * g z ∂(lateralMeasure a b t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_lateralSet a b t (fun i => (hab i).le)] with z hz
    rw [hgeq (closedCylinder_mono a b htT (lateralSet_subset a b t hz))]
  have e4 := slicePairing_congr (m0 := m0) (j := j) (w := w) (fun i => (hab i).le)
    (φ := fun x => ξ (t, x)) (ψ := fun x => g (t, x)) (fun x hx =>
      hgeq (show (t, x) ∈ closedCylinder a b T from ⟨⟨ht0, htT⟩, hx⟩)) t
  rw [e1, e2, e3, e4]
  exact core

end GomesRicciardiChallenge
end
