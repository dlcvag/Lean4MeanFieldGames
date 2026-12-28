/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions

/-!
# Properties of the reference potential `φ⁰`

This module proves the elementary properties of the reference potential `phi0 T m₀ mT` under
Assumption 2 (`assump:positivity`, `HypothesisData m₀ mT`) and `0 < T` for Almadeh, Bakaryan,
Gomes, and Üçer, *Ranking Mean-Field Planning Games* (`defining phi^0`, line 319; the remark
after Assumption 2, lines 468–489; and the boundary computations in Lemma 2.4, lines 553–570).

Specifically, we prove:
1. `phi0 T m₀ mT` is `C²` on the closed rectangle `Ω̄ = [0, T] × [0, 1]`.
2. Explicit formulas for `partialX T (phi0 T m₀ mT)` and `partialT T (phi0 T m₀ mT)` on `Ω̄`.
3. Strict positivity and uniform positive lower and upper bounds on `partialX T (phi0 T m₀ mT)`.
4. Boundary values of `phi0 T m₀ mT` on all four sides and vanishing of `partialT` at `x = 0, 1`.
5. `phi0 T m₀ mT` is an admissible test potential (`IsTestPotential`).
6. Characterization of `boundaryRect T` as the union of the four sides of `Ω̄`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace RankingMFPChallenge

/-! ## 1. Geometry of the rectangle and its boundary -/

/-- The closed rectangle `[0, T] × [0, 1]` has unique derivatives when `0 < T`. -/
theorem uniqueDiffOn_closedRect_of_pos {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (closedRect T) :=
  (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc zero_lt_one)

/-- A point `z = (t, x)` of `closedRect T` lies in `boundaryRect T` if and only if it lies on
one of the four sides `t = 0`, `t = T`, `x = 0`, or `x = 1`
(cf. `defining phi^0`, line 319, and lines 553–568). -/
theorem mem_boundaryRect_iff {T : ℝ} {z : SpaceTime} (hz : z ∈ closedRect T) :
    z ∈ boundaryRect T ↔ z.1 = 0 ∨ z.1 = T ∨ z.2 = 0 ∨ z.2 = 1 := by
  simp only [boundaryRect, openRect, closedRect, Set.mem_sdiff, mem_prod, mem_Icc, mem_Ioo] at hz ⊢
  constructor
  · rintro ⟨_, hnot⟩
    by_contra h
    push Not at h
    rcases h with ⟨ht0, htT, hx0, hx1⟩
    exact hnot ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm ht0), lt_of_le_of_ne hz.1.2 htT⟩,
      ⟨lt_of_le_of_ne hz.2.1 (Ne.symm hx0), lt_of_le_of_ne hz.2.2 hx1⟩⟩
  · intro hside
    refine ⟨hz, fun hopen => ?_⟩
    rcases hside with h | h | h | h <;> linarith [hopen.1.1, hopen.1.2, hopen.2.1, hopen.2.2]

/-- `boundaryRect T` is the union of the four sides of `[0, T] × [0, 1]` when `0 < T`
(cf. `defining phi^0`, line 319, and lines 553–568). -/
theorem boundaryRect_eq_union {T : ℝ} (hT : 0 < T) :
    boundaryRect T =
      ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) ∪ ({T} ×ˢ Icc (0 : ℝ) 1) ∪
      (Icc (0 : ℝ) T ×ˢ {(0 : ℝ)}) ∪ (Icc (0 : ℝ) T ×ˢ {(1 : ℝ)}) := by
  ext z
  constructor
  · intro hz
    have hz_cl : z ∈ closedRect T := hz.1
    rcases (mem_boundaryRect_iff hz_cl).mp hz with ht0 | htT | hx0 | hx1
    · left; left; left; exact ⟨ht0, hz_cl.2⟩
    · left; left; right; exact ⟨htT, hz_cl.2⟩
    · left; right; exact ⟨hz_cl.1, hx0⟩
    · right; exact ⟨hz_cl.1, hx1⟩
  · intro hz
    have hcl : z ∈ closedRect T := by
      rcases hz with ((⟨ht0, hx⟩ | ⟨htT, hx⟩) | ⟨ht, hx0⟩) | ⟨ht, hx1⟩
      · exact ⟨⟨le_of_eq ht0.symm, ht0.symm ▸ hT.le⟩, hx⟩
      · exact ⟨⟨htT.symm ▸ hT.le, le_of_eq htT⟩, hx⟩
      · exact ⟨ht, ⟨le_of_eq hx0.symm, hx0.symm ▸ zero_le_one⟩⟩
      · exact ⟨ht, ⟨hx1.symm ▸ zero_le_one, le_of_eq hx1⟩⟩
    refine (mem_boundaryRect_iff hcl).mpr ?_
    rcases hz with ((⟨ht0, _⟩ | ⟨htT, _⟩) | ⟨_, hx0⟩) | ⟨_, hx1⟩
    · exact Or.inl ht0
    · exact Or.inr (Or.inl htT)
    · exact Or.inr (Or.inr (Or.inl hx0))
    · exact Or.inr (Or.inr (Or.inr hx1))

/-! ## 2. Regularity of the 1D primitive and of `phi0` -/

/-- If `m` is `C¹` on `[0, 1]`, its primitive `x ↦ ∫₀ˣ m(y) dy` has derivative `m(x)` within
`[0, 1]` at every `x ∈ [0, 1]`. -/
private theorem hasDerivWithinAt_primitive_Icc {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y : ℝ => ∫ s in (0 : ℝ)..y, m s) (m x) (Icc (0 : ℝ) 1) x := by
  let clamp : ℝ → ℝ := fun y => max 0 (min 1 y)
  have hclamp_mem : ∀ y, clamp y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ y ∈ Icc (0 : ℝ) 1, clamp y = y := fun y hy => by
    simp only [clamp, min_eq_right hy.2, max_eq_right hy.1]
  let mExt : ℝ → ℝ := fun y => m (clamp y)
  have hmExt_cont : Continuous mExt :=
    hm.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hclamp_mem
  have hderiv_ext : HasDerivAt (fun y : ℝ => ∫ s in (0 : ℝ)..y, mExt s) (mExt x) x :=
    intervalIntegral.integral_hasDerivAt_right (hmExt_cont.intervalIntegrable 0 x)
      (hmExt_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hmExt_cont.continuousAt
  have hcongr : ∀ y ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..y, m s) = ∫ s in (0 : ℝ)..y, mExt s := by
    intro y hy
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hy.1] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hy.2⟩
    simp only [mExt, hclamp_eq s hs']
  have hmx : mExt x = m x := by simp only [mExt, hclamp_eq x hx]
  rw [hmx] at hderiv_ext
  exact hderiv_ext.hasDerivWithinAt.congr hcongr (hcongr x hx)

/-- If `m` is `C¹` on `[0, 1]`, its primitive `x ↦ ∫₀ˣ m(y) dy` is `C²` on `[0, 1]`. -/
private theorem contDiffOn_primitive_Icc {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (fun x : ℝ => ∫ y in (0 : ℝ)..x, m y) (Icc (0 : ℝ) 1) := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin huniq]
  refine ⟨fun x hx => (hasDerivWithinAt_primitive_Icc hm hx).differentiableWithinAt,
    fun h => absurd h (by simp), hm.congr fun x hx => ?_⟩
  exact (hasDerivWithinAt_primitive_Icc hm hx).derivWithin (huniq x hx)

/-- The reference potential `phi0 T m₀ mT` is `C²` on `closedRect T` under Assumption 2
and `0 < T` (`defining phi^0`, line 319; Assumption 2, line 465). -/
theorem contDiffOn_phi0 {T : ℝ} {m₀ mT : ℝ → ℝ} (hdata : HypothesisData m₀ mT) :
    ContDiffOn ℝ 2 (phi0 T m₀ mT) (closedRect T) := by
  have hM0 : ContDiffOn ℝ 2 (fun x : ℝ => ∫ y in (0 : ℝ)..x, m₀ y) (Icc (0 : ℝ) 1) :=
    contDiffOn_primitive_Icc hdata.contDiffOn_initial
  have hMT : ContDiffOn ℝ 2 (fun x : ℝ => ∫ y in (0 : ℝ)..x, mT y) (Icc (0 : ℝ) 1) :=
    contDiffOn_primitive_Icc hdata.contDiffOn_terminal
  have hfst : ContDiffOn ℝ 2 (fun z : SpaceTime => z.1) (closedRect T) :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ 2 (fun z : SpaceTime => z.2) (closedRect T) :=
    contDiff_snd.contDiffOn
  have hM0_comp : ContDiffOn ℝ 2 (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, m₀ y) (closedRect T) :=
    hM0.comp hsnd (fun _ hz => hz.2)
  have hMT_comp : ContDiffOn ℝ 2 (fun z : SpaceTime => ∫ y in (0 : ℝ)..z.2, mT y) (closedRect T) :=
    hMT.comp hsnd (fun _ hz => hz.2)
  have hcoef0 : ContDiffOn ℝ 2 (fun z : SpaceTime => (T - z.1) / T) (closedRect T) :=
    (contDiffOn_const.sub hfst).div_const T
  have hcoefT : ContDiffOn ℝ 2 (fun z : SpaceTime => z.1 / T) (closedRect T) :=
    hfst.div_const T
  unfold phi0
  exact (hcoef0.mul hM0_comp).add (hcoefT.mul hMT_comp)

/-! ## 3. Partial derivatives of `phi0` on `Ω̄` -/

/-- Fréchet derivative of `phi0 T m₀ mT` within `closedRect T`. -/
private theorem hasFDerivWithinAt_phi0 {T : ℝ} {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {z : SpaceTime} (hz : z ∈ closedRect T) :
    HasFDerivWithinAt (phi0 T m₀ mT)
      ((((∫ y in (0 : ℝ)..z.2, mT y) - ∫ y in (0 : ℝ)..z.2, m₀ y) / T) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((T - z.1) / T * m₀ z.2 + z.1 / T * mT z.2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (closedRect T) z := by
  have hfst : HasFDerivWithinAt (fun w : SpaceTime => w.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (closedRect T) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).hasFDerivWithinAt
  have hsnd : HasFDerivWithinAt (fun w : SpaceTime => w.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (closedRect T) z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).hasFDerivWithinAt
  have hM0_1d : HasDerivWithinAt (fun y : ℝ => ∫ s in (0 : ℝ)..y, m₀ s)
      (m₀ z.2) (Icc (0 : ℝ) 1) z.2 :=
    hasDerivWithinAt_primitive_Icc hdata.contDiffOn_initial hz.2
  have hMT_1d : HasDerivWithinAt (fun y : ℝ => ∫ s in (0 : ℝ)..y, mT s)
      (mT z.2) (Icc (0 : ℝ) 1) z.2 :=
    hasDerivWithinAt_primitive_Icc hdata.contDiffOn_terminal hz.2
  have hM0 : HasFDerivWithinAt (fun w : SpaceTime => ∫ s in (0 : ℝ)..w.2, m₀ s)
      (m₀ z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (closedRect T) z :=
    hM0_1d.comp_hasFDerivWithinAt z hsnd (fun _ hw => hw.2)
  have hMT : HasFDerivWithinAt (fun w : SpaceTime => ∫ s in (0 : ℝ)..w.2, mT s)
      (mT z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (closedRect T) z :=
    hMT_1d.comp_hasFDerivWithinAt z hsnd (fun _ hw => hw.2)
  have hcoef0_1d : HasDerivAt (fun t : ℝ => (T - t) / T) ((-1 : ℝ) / T) z.1 := by
    have h := ((hasDerivAt_const z.1 T).fun_sub (hasDerivAt_id' z.1)).div_const T
    convert h using 1
    ring
  have hcoefT_1d : HasDerivAt (fun t : ℝ => t / T) ((1 : ℝ) / T) z.1 :=
    (hasDerivAt_id' z.1).div_const T
  have hcoef0 : HasFDerivWithinAt (fun w : SpaceTime => (T - w.1) / T)
      (((-1 : ℝ) / T) • ContinuousLinearMap.fst ℝ ℝ ℝ) (closedRect T) z :=
    hcoef0_1d.hasDerivWithinAt.comp_hasFDerivWithinAt z hfst (mapsTo_univ _ _)
  have hcoefT : HasFDerivWithinAt (fun w : SpaceTime => w.1 / T)
      (((1 : ℝ) / T) • ContinuousLinearMap.fst ℝ ℝ ℝ) (closedRect T) z :=
    hcoefT_1d.hasDerivWithinAt.comp_hasFDerivWithinAt z hfst (mapsTo_univ _ _)
  have hsum := (hcoef0.fun_mul hM0).fun_add (hcoefT.fun_mul hMT)
  unfold phi0
  convert hsum using 1
  ext
  · simp; ring
  · simp

/-- Space derivative of `phi0` on `closedRect T`:
`φ⁰_x(t, x) = (T - t) / T * m₀(x) + t / T * m_T(x)`
(`defining phi^0`, line 319; remark after Assumption 2, lines 472–477). -/
theorem partialX_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialX T (phi0 T m₀ mT) z = (T - z.1) / T * m₀ z.2 + z.1 / T * mT z.2 := by
  unfold partialX
  rw [(hasFDerivWithinAt_phi0 hdata hz).fderivWithin (uniqueDiffOn_closedRect_of_pos hT z hz)]
  simp

/-- Time derivative of `phi0` on `closedRect T`:
`φ⁰_t(t, x) = (∫₀ˣ m_T(y) dy - ∫₀ˣ m₀(y) dy) / T`
(`defining phi^0`, line 319; lines 553–570). -/
theorem partialT_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {z : SpaceTime} (hz : z ∈ closedRect T) :
    partialT T (phi0 T m₀ mT) z =
      ((∫ y in (0 : ℝ)..z.2, mT y) - ∫ y in (0 : ℝ)..z.2, m₀ y) / T := by
  unfold partialT
  rw [(hasFDerivWithinAt_phi0 hdata hz).fderivWithin (uniqueDiffOn_closedRect_of_pos hT z hz)]
  simp

/-! ## 4. Positivity and uniform bounds on `partialX (phi0)` -/

/-- `partialX T (phi0 T m₀ mT)` is strictly positive everywhere on `closedRect T`
(remark after Assumption 2, lines 472–477). -/
theorem partialX_phi0_pos {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {z : SpaceTime} (hz : z ∈ closedRect T) :
    0 < partialX T (phi0 T m₀ mT) z := by
  rw [partialX_phi0 hT hdata hz]
  have hm0 : 0 < m₀ z.2 := hdata.initial_pos z.2 hz.2
  have hmT : 0 < mT z.2 := hdata.terminal_pos z.2 hz.2
  have h1 : 0 ≤ (T - z.1) / T := div_nonneg (sub_nonneg.mpr hz.1.2) hT.le
  have h2 : 0 ≤ z.1 / T := div_nonneg hz.1.1 hT.le
  have hsum : (T - z.1) / T + z.1 / T = 1 := by field_simp [hT.ne']; ring
  have hmin_pos : 0 < min (m₀ z.2) (mT z.2) := lt_min hm0 hmT
  calc 0 < min (m₀ z.2) (mT z.2) := hmin_pos
    _ = ((T - z.1) / T + z.1 / T) * min (m₀ z.2) (mT z.2) := by rw [hsum, one_mul]
    _ = (T - z.1) / T * min (m₀ z.2) (mT z.2) + z.1 / T * min (m₀ z.2) (mT z.2) := by ring
    _ ≤ (T - z.1) / T * m₀ z.2 + z.1 / T * mT z.2 :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) h2)

/-- `partialX T (phi0 T m₀ mT)` is uniformly bounded below by a positive constant `c > 0`
and above by a constant `C` on `closedRect T`
(remark after Assumption 2, lines 472–477). -/
theorem partialX_phi0_bounds {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) :
    ∃ c C : ℝ, 0 < c ∧
      ∀ z ∈ closedRect T,
        c ≤ partialX T (phi0 T m₀ mT) z ∧ partialX T (phi0 T m₀ mT) z ≤ C := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨x0_min, hx0_min, hmin0⟩ :=
    isCompact_Icc.exists_isMinOn hne hdata.contDiffOn_initial.continuousOn
  obtain ⟨xT_min, hxT_min, hminT⟩ :=
    isCompact_Icc.exists_isMinOn hne hdata.contDiffOn_terminal.continuousOn
  obtain ⟨x0_max, _, hmax0⟩ :=
    isCompact_Icc.exists_isMaxOn hne hdata.contDiffOn_initial.continuousOn
  obtain ⟨xT_max, _, hmaxT⟩ :=
    isCompact_Icc.exists_isMaxOn hne hdata.contDiffOn_terminal.continuousOn
  refine ⟨min (m₀ x0_min) (mT xT_min), max (m₀ x0_max) (mT xT_max),
    lt_min (hdata.initial_pos x0_min hx0_min) (hdata.terminal_pos xT_min hxT_min), ?_⟩
  intro z hz
  rw [partialX_phi0 hT hdata hz]
  have h1 : 0 ≤ (T - z.1) / T := div_nonneg (sub_nonneg.mpr hz.1.2) hT.le
  have h2 : 0 ≤ z.1 / T := div_nonneg hz.1.1 hT.le
  have hsum : (T - z.1) / T + z.1 / T = 1 := by field_simp [hT.ne']; ring
  constructor
  · calc min (m₀ x0_min) (mT xT_min)
        = (T - z.1) / T * min (m₀ x0_min) (mT xT_min) +
            z.1 / T * min (m₀ x0_min) (mT xT_min) := by
          rw [← add_mul, hsum, one_mul]
      _ ≤ (T - z.1) / T * m₀ z.2 + z.1 / T * mT z.2 :=
        add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hmin0 hz.2)) h1)
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hminT hz.2)) h2)
  · calc (T - z.1) / T * m₀ z.2 + z.1 / T * mT z.2
        ≤ (T - z.1) / T * max (m₀ x0_max) (mT xT_max) +
            z.1 / T * max (m₀ x0_max) (mT xT_max) :=
        add_le_add (mul_le_mul_of_nonneg_left ((hmax0 hz.2).trans (le_max_left _ _)) h1)
          (mul_le_mul_of_nonneg_left ((hmaxT hz.2).trans (le_max_right _ _)) h2)
      _ = max (m₀ x0_max) (mT xT_max) := by rw [← add_mul, hsum, one_mul]

/-! ## 5. Boundary values of `phi0` and vanishing of `partialT` on lateral sides -/

/-- `φ⁰(t, 0) = 0` for all `t` (`defining phi^0`, line 319; lines 564–568). -/
theorem phi0_at_zero_x (T : ℝ) (m₀ mT : ℝ → ℝ) (t : ℝ) :
    phi0 T m₀ mT (t, 0) = 0 := by
  simp [phi0]

/-- `φ⁰(t, 1) = 1` for all `t` under Assumption 2 and `0 < T`
(`defining phi^0`, line 319; lines 564–568). -/
theorem phi0_at_one_x {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) (t : ℝ) :
    phi0 T m₀ mT (t, 1) = 1 := by
  unfold phi0
  rw [hdata.initial_mass, hdata.terminal_mass]
  field_simp [hT.ne']
  ring

/-- `φ⁰(0, x) = ∫₀ˣ m₀(y) dy` for all `x` when `0 < T`
(`defining phi^0`, line 319; lines 555–558). -/
theorem phi0_at_zero_t {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) (x : ℝ) :
    phi0 T m₀ mT (0, x) = ∫ y in (0 : ℝ)..x, m₀ y := by
  unfold phi0
  simp [div_self hT.ne']

/-- `φ⁰(T, x) = ∫₀ˣ m_T(y) dy` for all `x` when `0 < T`
(`defining phi^0`, line 319; lines 555–558). -/
theorem phi0_at_T_t {T : ℝ} (hT : 0 < T) (m₀ mT : ℝ → ℝ) (x : ℝ) :
    phi0 T m₀ mT (T, x) = ∫ y in (0 : ℝ)..x, mT y := by
  unfold phi0
  simp [div_self hT.ne']

/-- `φ⁰_t(t, 0) = 0` for `t ∈ [0, T]` under Assumption 2 and `0 < T`
(lines 564–570). -/
theorem partialT_phi0_at_zero_x {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    partialT T (phi0 T m₀ mT) (t, 0) = 0 := by
  rw [partialT_phi0 hT hdata ⟨ht, left_mem_Icc.mpr zero_le_one⟩]
  simp

/-- `φ⁰_t(t, 1) = 0` for `t ∈ [0, T]` under Assumption 2 and `0 < T`
(lines 564–570). -/
theorem partialT_phi0_at_one_x {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    partialT T (phi0 T m₀ mT) (t, 1) = 0 := by
  rw [partialT_phi0 hT hdata ⟨ht, right_mem_Icc.mpr zero_le_one⟩,
    hdata.initial_mass, hdata.terminal_mass]
  simp

/-! ## 6. Admissibility of `phi0` as a test potential -/

/-- Under Assumption 2 and `0 < T`, the reference potential `phi0 T m₀ mT` is an admissible
test potential in the sense of Definition 1.4 (`def:weak_solution`, line 373). -/
theorem isTestPotential_phi0 {T : ℝ} (hT : 0 < T) {m₀ mT : ℝ → ℝ}
    (hdata : HypothesisData m₀ mT) :
    IsTestPotential T m₀ mT (phi0 T m₀ mT) where
  contDiffOn := (contDiffOn_phi0 hdata).of_le (by norm_num)
  partialX_pos := fun _ hz => partialX_phi0_pos hT hdata hz
  boundary := fun _ _ => rfl

end RankingMFPChallenge
end
