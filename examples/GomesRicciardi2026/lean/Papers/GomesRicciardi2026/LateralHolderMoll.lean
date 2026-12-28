/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.BoundaryHolderSmooth

/-!
# `LateralHolder`, step 4: the pointwise limits of the mollified reflected function

Record: `docs/proposals/GR-LATERAL-HOLDER.md`.

The lateral boundary has measure zero in `Q_T`, so the `L¹` convergence of `tendsto_mollU` is
useless there. Pointwise limits at points of `Ω̄` are needed instead, for a function `v` continuous
on `[0,T] × Ω̄`:

* `moll_sub_le_of_ball`: if `|v̄ - c| ≤ η` on the ball of the kernel, then `|v̄ ⋆ ρ - c| ≤ η`;
* `ball_subset_extension_T`: `ball_subset_extension_V` for `z.1 ∈ (0,T]`;
* `mollU_tendsto_interior`: `ũ_ε(s,x) → v(s,x)` for `s ∈ (0,T)`, `x ∈ Ω̄`;
* `mollU_terminal_le`: `ũ_ε(T,x) ≤ u_T(x) + (3|λ| + L) ε` for `x ∈ Ω̄`
  (`terminal_average_estimate`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff
open AnalysisBase.Domains (boxFold boxFoldSign boxInterfaces expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ}

/-- **A mollifier does not move a function which is `η`-close to a constant on the ball**: if
`|v - c| ≤ η` on the closed ball `B(z, ε)` of the kernel, contained in the domain, then
`|(v 1_D) ⋆ ρ (z) - c| ≤ η`. -/
theorem moll_sub_le_of_ball {lo hi : Point N} {T' : ℝ} {vb : SpaceTime N → ℝ}
    (hvi : Integrable vb (cylMeasure lo hi T')) {ρ : SpaceTime N → ℝ} {ε : ℝ}
    (hρ : IsKernel ρ ε) {z : SpaceTime N}
    (hz : Metric.closedBall z ε ⊆ cylinder lo hi T') {c η : ℝ}
    (h : ∀ w ∈ Metric.closedBall z ε, |vb w - c| ≤ η) :
    |moll ρ ((cylinder lo hi T').indicator vb) z - c| ≤ η := by
  set μ := cylMeasure lo hi T' with hμ
  have hDm : MeasurableSet (cylinder lo hi T') := measurableSet_cylinder _ _ _
  have hξ := contDiff_shiftKernel hρ.smooth z
  have hξc := hasCompactSupport_shiftKernel hρ.tsupport_sub z
  have hk1 : ∫ w, ρ (z - w) ∂μ = 1 := integral_shiftKernel_restrict hρ (fun w hw => hz hw)
  have hki : Integrable (fun w => ρ (z - w)) μ :=
    (hξ.continuous.integrable_of_hasCompactSupport hξc).integrableOn
  rw [moll_indicator_apply hDm]
  have hvk : Integrable (fun w => vb w * ρ (z - w)) μ :=
    integrable_mul_continuous hvi hξ.continuous
  have e1 : (∫ w, vb w * ρ (z - w) ∂μ) - c = ∫ w, (vb w - c) * ρ (z - w) ∂μ := by
    have hk : (∫ w, c * ρ (z - w) ∂μ) = c := by rw [integral_const_mul, hk1, mul_one]
    calc (∫ w, vb w * ρ (z - w) ∂μ) - c = (∫ w, vb w * ρ (z - w) ∂μ) - ∫ w, c * ρ (z - w) ∂μ := by
          rw [hk]
      _ = ∫ w, (vb w * ρ (z - w) - c * ρ (z - w)) ∂μ := (integral_sub hvk (hki.const_mul c)).symm
      _ = ∫ w, (vb w - c) * ρ (z - w) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun w => by ring)
  rw [e1]
  have hint : Integrable (fun w => η * ρ (z - w)) μ := hki.const_mul _
  have hae : ∀ᵐ w ∂μ, ‖(vb w - c) * ρ (z - w)‖ ≤ η * ρ (z - w) := by
    refine Eventually.of_forall fun w => ?_
    by_cases hball : w ∈ Metric.closedBall z ε
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg _)]
      exact mul_le_mul_of_nonneg_right (h w hball) (hρ.nonneg _)
    · rw [kernel_vanishes_outside hρ.tsupport_sub z w hball]
      simp
  have h5 := norm_integral_le_of_norm_le hint hae
  rw [Real.norm_eq_abs] at h5
  refine h5.trans (le_of_eq ?_)
  rw [integral_const_mul, hk1, mul_one]

section Pointwise

variable {a b : Point N} {T ε : ℝ} {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

/-- **The ranges on the enlarged box up to the terminal time**: `ball_subset_extension_V` for
`z.1 ∈ (0, T]`. -/
theorem ball_subset_extension_T (hε : 0 < ε) (hεab : ∀ i, 2 * ε ≤ b i - a i) {z : SpaceTime N}
    (ht : z.1 ∈ Ioc 0 T) (hx : z.2 ∈ enlargedBox a b) :
    Metric.closedBall (z + ((2 * ε, 0) : SpaceTime N)) ε ⊆
      cylinder (expLo a b) (expHi a b) (T + 4 * ε) := by
  intro w hw
  rw [Metric.mem_closedBall, Prod.dist_eq] at hw
  have h1 : |w.1 - (z.1 + 2 * ε)| ≤ ε := by
    have := (le_max_left _ _).trans hw
    rwa [Real.dist_eq] at this
  have h2 : ‖w.2 - z.2‖ ≤ ε := by
    have := (le_max_right _ _).trans hw
    simpa [dist_eq_norm] using this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_le.1 h1).1, ht.1]
  · linarith [(abs_le.1 h1).2, ht.2]
  · intro i _
    have h3 : |w.2 i - z.2 i| ≤ ε := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (w.2 - z.2) i).trans h2
    have h4 := hx i (mem_univ i)
    have h5 := hεab i
    constructor
    · change 2 * a i - b i < w.2 i
      linarith [(abs_le.1 h3).1, h4.1]
    · change w.2 i < 2 * b i - a i
      linarith [(abs_le.1 h3).2, h4.2]

/-- **`ũ_ε(s,x) → v(s,x)`** for `s ∈ (0,T)`, `x ∈ Ω̄`, when the witness `d.v` is continuous on
`[0,T] × Ω̄`: the extension `v̄ = v(t, fold x)` is within `ω(3ε)` of `v(s,x)` on the ball. -/
theorem mollU_tendsto_interior (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {lam : ℝ} (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    {m : ℝ} (hm : 0 < m) (hmab : ∀ i, m ≤ b i - a i)
    (hc : ContinuousOn d.v (Icc 0 T ×ˢ Icc a b)) {s : ℝ} (hs : s ∈ Ioo 0 T)
    {x : Point N} (hx : x ∈ Icc a b) :
    Tendsto (fun n => mollU a b T (ε n) lam (hε n) uT d (s, x)) atTop (𝓝 (d.v (s, x))) := by
  have hab := hp.box_nondeg
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hucont := hK.uniformContinuousOn_of_continuous hc
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hucont (η / 2) (by positivity)
  have hev : ∀ᶠ n in atTop, ε n < δ / 3 ∧ ε n < m / 2 ∧ ε n < (T - s) / 3 :=
    (hε0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))).and
      ((hε0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < m / 2))).and
        (hε0.eventually (gt_mem_nhds (by linarith [hs.2] : (0 : ℝ) < (T - s) / 3))))
  filter_upwards [hev] with n ⟨h1, h2, h3⟩
  have hεn := hε n
  have hext := (recovery_step_one hp hHe hd (δ := 4 * ε n) (by positivity) hlam).toExtPair
    hp.q_gt hp.r_gt
  have hεab : ∀ i, 2 * ε n ≤ b i - a i := fun i => by linarith [hmab i]
  have hball := ball_subset_extension_T hεn hεab (z := (s, x)) ⟨hs.1, hs.2.le⟩
    (Icc_subset_enlargedBox hab hx)
  have hK' := isKernel_bumpKernel (N := N) (ε n) hεn
  have key := moll_sub_le_of_ball hext.integrable_v hK' hball (c := d.v (s, x)) (η := η / 2) ?_
  · have key' : |mollU a b T (ε n) lam hεn uT d (s, x) - d.v (s, x)| ≤ η / 2 := key
    rw [Real.dist_eq]
    linarith
  intro w hw
  have hwc := hball hw
  rw [Metric.mem_closedBall, Prod.dist_eq] at hw
  have e1 : |w.1 - (s + 2 * ε n)| ≤ ε n := by
    have := (le_max_left _ _).trans hw
    rwa [Real.dist_eq] at this
  have e2 : ‖w.2 - x‖ ≤ ε n := by
    have := (le_max_right _ _).trans hw
    simpa [dist_eq_norm] using this
  have hw1 := abs_le.1 e1
  have hlt : w.1 < T := by linarith [hw1.2]
  have hpos : 0 < w.1 := by linarith [hw1.1, hs.1]
  have hwI : w.2 ∈ Icc (expLo a b) (expHi a b) :=
    AnalysisBase.Domains.boxOpen_subset_Icc _ _ hwc.2
  have hfI : boxFold a b w.2 ∈ Icc a b :=
    AnalysisBase.Domains.mapsTo_boxFold (fun i => (hab i).le) hwI
  have hv : foldFun a b (glueFun T lam uT d.v) w = d.v (w.1, boxFold a b w.2) := by
    simp [foldFun, glueFun, hlt]
  rw [hv]
  have hlip := (AnalysisBase.Domains.lipschitzWith_one_boxFold (a := a) (b := b)
    (fun i => (hab i).le)).dist_le_mul w.2 x
  rw [AnalysisBase.Domains.boxFold_of_mem_Icc hx] at hlip
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  have hd1 : dist (w.1, boxFold a b w.2) (s, x) < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq]
      have : |w.1 - s| ≤ 3 * ε n := by
        rw [abs_le]; constructor <;> linarith [hw1.1, hw1.2]
      linarith
    · change dist (boxFold a b w.2) x < δ
      rw [dist_eq_norm]
      linarith [hlip.trans e2]
  have := hδ' (w.1, boxFold a b w.2) ⟨⟨hpos.le, hlt.le⟩, hfI⟩ (s, x)
    ⟨⟨hs.1.le, hs.2.le⟩, hx⟩ hd1
  rw [Real.dist_eq] at this
  exact this.le

/-- **`ũ_ε(T,x) ≤ u_T(x) + (3|λ| + L) ε`** for `x ∈ Ω̄` (`eq:stima` at `t = T`). -/
theorem mollU_terminal_le (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {lam : ℝ} (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {L : NNReal}
    (hL : LipschitzOnWith L uT (Icc a b)) (hε : 0 < ε) (hεab : ∀ i, 2 * ε ≤ b i - a i)
    {x : Point N} (hx : x ∈ Icc a b) :
    mollU a b T ε lam hε uT d (T, x) ≤ uT x + (3 * |lam| + L) * ε := by
  have hab := hp.box_nondeg
  have hext := (recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam).toExtPair
    hp.q_gt hp.r_gt
  have hball := ball_subset_extension_T hε hεab (z := (T, x)) ⟨hp.time_pos, le_rfl⟩
    (Icc_subset_enlargedBox hab hx)
  have hK := isKernel_bumpKernel (N := N) ε hε
  have := terminal_average_estimate hab (T := T) (lam := lam) hL hext.integrable_v
    (fun w hw => by simp [foldFun, glueFun, not_lt.2 hw]) hK hball
    (by simp; linarith) (by simpa using hx)
  have h2 := (abs_le.1 this).2
  have h3 : uT ((T, x) + ((2 * ε, 0) : SpaceTime N)).2 = uT x := by simp
  have h4 : T - (((T, x) + ((2 * ε, 0) : SpaceTime N)).1 - 2 * ε) = 0 := by simp
  rw [h3, h4, mul_zero, add_zero] at h2
  have key : mollU a b T ε lam hε uT d (T, x) - uT x ≤ (3 * |lam| + L) * ε := h2
  linarith

end Pointwise

end GomesRicciardiChallenge

end
