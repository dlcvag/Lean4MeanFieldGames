/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityCompetitorAction

/-!
# The finite-action competitor (`gap:properness`)

Record: `docs/proposals/GR-DUALITY-3.md`, section 2. Under `Hypothesis` and
`HypothesisPositive`, there is a pair `(m̄, w̄)` of bounded measurable functions, `m̄ ≥ m₀ ≥ 0`,
satisfying the continuity equation against every `C¹` pair vanishing at `T`, of finite action.
The paper gives no such construction (1115–1121, 1180–1188).

`m̄ = m₀ + Σ_i ∫₀ᵗ h_i`,
`w̄_i = J(t, x|_{x_i=a_i}) ψ_i(x_i - a_i) - J(t, x|_{x_i=b_i}) ψ_i(b_i - x_i)`
(`DualityLayer.lean`), `J` a continuous extension of `j` (Tietze).

Fields used: `box_nondeg`, `time_pos`, `dim_pos`, `m0_continuous`, `m0_nonneg`, `j_continuous`,
`j_nonneg`, the growth fields through `Fprim_growth` and `Hstar_growth_bddAbove`, `q_gt`, `r_gt`,
`C_pos`; of `HypothesisPositive`: `m0_bounds` (**both** sides, the lower bound for the action) and
the **upper** bound of `j_bounds`; **not** the lower bound `j ≥ 1/Cd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The finite-action competitor** (`gap:properness`): under `Hypothesis` and
`HypothesisPositive` there is a pair of finite action satisfying the continuity equation against
`C¹` tests vanishing at `T`. -/
theorem exists_competitor (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) :
    ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      Measurable m ∧ Measurable w ∧ Integrable m (cylMeasure a b T) ∧
      (∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) ∧
      (∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) ∧
      (∀ ξ ∈ topVanish a b T,
        (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0) ∧
      actionM a b T f H m0 j uT m w < ⊤ := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hp.dim_pos; omega⟩
  have hab := hp.box_nondeg
  have hCd := hpos.C_pos
  -- a continuous extension `J` of `j`
  have hclosed : IsClosed (lateralSet a b T) :=
    isClosed_Icc.prod ((isClosed_boxClosed a b).sdiff (isOpen_boxOpen a b))
  obtain ⟨Jc, hJ⟩ := ContinuousMap.exists_restrict_eq hclosed
    (⟨fun z => j z, continuousOn_iff_continuous_domRestrict.1 hp.j_continuous⟩ :
      C(lateralSet a b T, ℝ))
  have hJc : Continuous (Jc : SpaceTime (n + 1) → ℝ) := Jc.continuous
  have hJeq : ∀ z ∈ lateralSet a b T, (Jc : SpaceTime (n + 1) → ℝ) z = j z := fun z hz => by
    have := DFunLike.congr_fun hJ ⟨z, hz⟩
    exact this
  set J : SpaceTime (n + 1) → ℝ := ⇑Jc with hJdef
  -- the initial density, cut off outside the box
  set m0' : Point (n + 1) → ℝ := (boxOpen a b).piecewise m0 0 with hm0'
  have hm0m : Measurable m0' :=
    ContinuousOn.measurable_piecewise hp.m0_continuous continuousOn_const
      (measurableSet_boxOpen a b)
  have hm0e : ∀ x ∈ boxOpen a b, m0' x = m0 x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hm0b : ∀ x, |m0' x| ≤ Cd := by
    intro x
    by_cases hx : x ∈ boxOpen a b
    · rw [hm0e x hx, abs_of_nonneg (hp.m0_nonneg x hx)]; exact (hpos.m0_bounds x hx).2
    · have h0 : m0' x = 0 := Set.piecewise_eq_of_notMem _ _ _ hx
      rw [h0]; simp [hCd.le]
  obtain ⟨Mm, hMm⟩ := exists_massBulk_bound hp hpos hJeq
  have hMm0 : ∀ z ∈ closedCylinder a b T, 0 ≤ massBulk a b J z := fun z hz =>
    massBulk_nonneg hp hpos hJeq hz
  refine ⟨fun z => m0' z.2 + massBulk a b J z, fun z i => fluxComp a b J i z, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact (hm0m.comp measurable_snd).add (continuous_massBulk hJc).measurable
  · exact measurable_pi_iff.mpr fun i => (continuous_fluxComp hJc i).measurable
  · refine Integrable.of_bound (((hm0m.comp measurable_snd).add
      (continuous_massBulk hJc).measurable).aestronglyMeasurable) (Cd + |Mm|) ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    have hzc := cylinder_subset_closedCylinder a b T hz
    rw [Real.norm_eq_abs]
    calc |m0' z.2 + massBulk a b J z| ≤ |m0' z.2| + |massBulk a b J z| := abs_add_le _ _
      _ ≤ Cd + |Mm| := add_le_add (hm0b _) (by
          rw [abs_of_nonneg (hMm0 z hzc)]; exact (hMm z hzc).trans (le_abs_self _))
  · intro i
    refine Integrable.of_bound ((continuous_fluxComp hJc i).measurable.aestronglyMeasurable)
      (2 * Cd) ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    rw [Real.norm_eq_abs]
    exact fluxComp_abs_le hp hpos hJeq (cylinder_subset_closedCylinder a b T hz) i
  · filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    have hzc := cylinder_subset_closedCylinder a b T hz
    change 0 ≤ m0' z.2 + massBulk a b J z
    rw [hm0e _ hz.2]
    exact add_nonneg (hp.m0_nonneg _ hz.2) (hMm0 z hzc)
  · intro ξ hξ
    have e := layer_equation hp.time_pos hab hJc hm0m hm0b ξ hξ
    have hA : (∫ x, ξ.val (0, x) * m0' x ∂(boxMeasure a b)) =
        ∫ x, ξ.val (0, x) * m0 x ∂(boxMeasure a b) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_boxOpen a b] with x hx
      rw [hm0e x hx]
    have hL : (∫ z, J z * ξ.val z ∂(lateralMeasure a b T)) =
        ∫ z, j z * ξ.val z ∂(lateralMeasure a b T) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
      rw [hJeq z hz]
    unfold lamFun
    rw [← hA, ← hL]
    have : (fun z : SpaceTime (n + 1) => (m0' z.2 + massBulk a b J z) * ξ.dt z +
        (fun i => fluxComp a b J i z) ⬝ ξ.grad z) = fun z =>
        (m0' z.2 + massBulk a b J z) * ξ.dt z + ∑ i, fluxComp a b J i z * ξ.grad z i := rfl
    change (∫ z, ((m0' z.2 + massBulk a b J z) * ξ.dt z + (fun i => fluxComp a b J i z) ⬝
      ξ.grad z) ∂(cylMeasure a b T)) + _ = 0
    rw [this, e]
    ring
  · -- finiteness of the action
    obtain ⟨K, hK⟩ := actionDens_upper hp (M := Cd + |Mm|) (W := 2 * Cd) hCd (by positivity)
    have hle : (fun z => actionDens f H z (m0' z.2 + massBulk a b J z)
          (fun i => fluxComp a b J i z))
        ≤ᵐ[cylMeasure a b T] (fun _ => (K : EReal)) := by
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      have hzc := cylinder_subset_closedCylinder a b T hz
      refine hK z hz _ _ ?_ ?_ (fun i => fluxComp_abs_le hp hpos hJeq hzc i)
      · rw [hm0e _ hz.2]
        have := (hpos.m0_bounds z.2 hz.2).1
        linarith [hMm0 z hzc]
      · exact add_le_add ((le_abs_self _).trans (hm0b _)) ((hMm z hzc).trans (le_abs_self _))
    have hfin := lt_of_le_of_lt (erealIntegral_mono_ae hle)
      (by rw [erealIntegral_coe_eq (fun _ => K) (integrable_const K)]; exact EReal.coe_lt_top _ :
        erealIntegral (cylMeasure a b T) (fun _ => (K : EReal)) < ⊤)
    exact EReal.add_lt_top (ne_of_lt hfin) (EReal.coe_ne_top _)

end GomesRicciardiChallenge
end
