/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.PointwiseFlux

/-!
# Finiteness of the relaxed functional and the clipped source
(`gap:measure-order`, 2141–2159; 1295–1322; `GR-RELAX-1`)

Record: `docs/proposals/GR-POINTWISE.md`.

* `Fstar_integrable`: for `α ∈ L^{q'}`, `F^*(t,x,α)` is integrable (growth of `F^*`), so the first
  term of `𝒦(v,α)` is a genuine integral on the whole class;
* `H_integrable`: for `∇v ∈ L^r` (componentwise), `H(x,∇v)` is integrable (growth of `H`), which
  `measure_form_of_hj` and `ae_form_of_hj` (`RelaxedForms.lean`) currently take as a hypothesis;
* `f_zero_abs_le`, `f_zero_aemeasurable`: the vacuum value `f(t,x,0)` is bounded by `C` and
  measurable along the cylinder;
* `clip_memLp`: the clipped source `α̃ = (a ∨ f(t,x,0))`, `a ≤ α`, `f(t,x,0) ≤ α`, `α ∈ L^{q'}`,
  is in `L^{q'}` although `a = -u_t^{ac} + H(x,∇u)` need not be;
* `clip_eq_of_Fstar_eq`, `eq_of_clip_eq`: the use of strict increase of `F^*` above the flat
  threshold only (2155–2159).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- `|v| ≤ N ‖v‖` (Euclidean norm against the supremum norm). -/
theorem vnorm_le_card_mul_norm (v : Point N) : vnorm v ≤ N * ‖v‖ := by
  unfold vnorm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (v i), sq_abs (v i)]
  have h2 : v ⬝ v ≤ N * ‖v‖ ^ 2 := by
    unfold dotProduct
    calc ∑ i, v i * v i ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = N * ‖v‖ ^ 2 := by simp
  have h3 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith
  calc v ⬝ v ≤ N * ‖v‖ ^ 2 := h2
    _ ≤ (N : ℝ) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = _ := by ring

section Finite

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
include hp

/-- `z ↦ F^*(z, α z)` is a.e. strongly measurable on the cylinder when `α` is. -/
theorem Fstar_comp_aestronglyMeasurable {α : SpaceTime N → ℝ}
    (hα : AEStronglyMeasurable α (cylMeasure a b T)) :
    AEStronglyMeasurable (fun z : SpaceTime N => Fstar f z.1 z.2 (α z)) (cylMeasure a b T) := by
  classical
  set S : Set (ℝ × Point N × ℝ) := Icc 0 T ×ˢ boxOpen a b ×ˢ univ with hS
  have hSm : MeasurableSet S :=
    measurableSet_Icc.prod ((measurableSet_boxOpen a b).prod MeasurableSet.univ)
  have hFc : Measurable (S.piecewise (fun w : ℝ × Point N × ℝ => Fstar f w.1 w.2.1 w.2.2)
      (fun _ => 0)) :=
    (Fstar_continuousOn hp).measurable_piecewise continuousOn_const hSm
  have hm := hFc.comp_aemeasurable
    ((measurable_fst.aemeasurable (μ := cylMeasure a b T)).prodMk
      ((measurable_snd.aemeasurable (μ := cylMeasure a b T)).prodMk hα.aemeasurable))
  refine hm.aestronglyMeasurable.congr ?_
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  filter_upwards [hcyl] with z hz
  have : (z.1, z.2, α z) ∈ S := ⟨Ioo_subset_Icc_self hz.1, hz.2, mem_univ _⟩
  simp [Function.comp, Set.piecewise, this]

/-- **`F^*(α)` is integrable for `α ∈ L^{q'}`**: the first term of `𝒦(v,α)` is a genuine
integral on the whole class `𝒦` (`GR-RELAX-1`). -/
theorem Fstar_integrable {α : SpaceTime N → ℝ}
    (hα : MemLp α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) :
    Integrable (fun z : SpaceTime N => Fstar f z.1 z.2 (α z)) (cylMeasure a b T) := by
  have hq := hp.q_gt
  have hq' := one_lt_conjExp hq
  obtain ⟨K, hK, hKb⟩ := Fstar_bounds hp
  have hI := hα.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at hI
  have hG : Integrable (fun z => K * (‖α z‖ ^ conjExp q + 1)) (cylMeasure a b T) :=
    (hI.add (integrable_const 1)).const_mul K
  refine hG.mono' (Fstar_comp_aestronglyMeasurable hp hα.aestronglyMeasurable) ?_
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  filter_upwards [hcyl] with z hz
  have ht : z.1 ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hz.1
  have h0 := Fstar_nonneg hp ht hz.2 (α z)
  rw [Real.norm_of_nonneg h0]
  refine ((hKb z.1 ht z.2 hz.2 (α z)).2.2.2).trans ?_
  have hh : max (α z) 0 ^ conjExp q ≤ ‖α z‖ ^ conjExp q := by
    refine Real.rpow_le_rpow (le_max_right _ _) ?_ (by linarith)
    rw [Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) hK.le

/-- `z ↦ H(x, g z)` is a.e. strongly measurable on the cylinder when `g` is. -/
theorem H_comp_aestronglyMeasurable {g : SpaceTime N → Point N}
    (hg : AEStronglyMeasurable g (cylMeasure a b T)) :
    AEStronglyMeasurable (fun z : SpaceTime N => H z.2 (g z)) (cylMeasure a b T) := by
  classical
  have hm := (Hcut_measurable hp).comp_aemeasurable
    (measurable_snd.aemeasurable.prodMk hg.aemeasurable (μ := cylMeasure a b T))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_cylMeasure_mem_box a b T] with z hz
  simp [hz]

/-- **`H(x,∇v)` is integrable for `∇v ∈ L^r`** (componentwise; growth of `H`). This is the
integrability hypothesis `hH` of `measure_form_of_hj` and `ae_form_of_hj`. -/
theorem H_integrable {g : SpaceTime N → Point N}
    (hg : ∀ i, MemLp (fun z => g z i) (ENNReal.ofReal r) (cylMeasure a b T)) :
    Integrable (fun z : SpaceTime N => H z.2 (g z)) (cylMeasure a b T) := by
  have hr := hp.r_gt
  have hgm : MemLp g (ENNReal.ofReal r) (cylMeasure a b T) := memLp_pi_iff.mpr hg
  have hI := hgm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at hI
  have hC := hp.C_pos
  have hG : Integrable (fun z => C * ((N : ℝ) ^ r * ‖g z‖ ^ r + 1) + C) (cylMeasure a b T) :=
    (((hI.const_mul ((N : ℝ) ^ r)).add (integrable_const 1)).const_mul C).add (integrable_const C)
  refine hG.mono' (H_comp_aestronglyMeasurable hp hgm.aestronglyMeasurable) ?_
  filter_upwards [ae_cylMeasure_mem_box a b T] with z hz
  have hn : vnorm (g z) ^ r ≤ (N : ℝ) ^ r * ‖g z‖ ^ r := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (vnorm_nonneg _) (vnorm_le_card_mul_norm _) (by linarith)
  have h1 := hp.H_growth z.2 hz (g z)
  have h2 : 0 ≤ C⁻¹ * vnorm (g z) ^ r :=
    mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg (vnorm_nonneg _) r)
  have h3 : 0 ≤ C * ((N : ℝ) ^ r * ‖g z‖ ^ r + 1) := by positivity
  have h4 : C * (vnorm (g z) ^ r + 1) ≤ C * ((N : ℝ) ^ r * ‖g z‖ ^ r + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2]

end Finite

/-! ### The vacuum value of `f` and the clipped source -/

section Clip

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
include hp

/-- `|f(t,x,0)| ≤ C`: the right limit of `f` at `0` is bounded by the growth bound. -/
theorem f_zero_abs_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : Point N} (hx : x ∈ boxOpen a b) :
    |f t x 0| ≤ C := by
  have hq := hp.q_gt
  have hC := hp.C_pos
  have hlim := hp.f_vacuum t ht x hx
  have hq1 : q - 1 ≠ 0 := by linarith
  have hc0 : ContinuousAt (fun s : ℝ => s ^ (q - 1)) 0 :=
    Real.continuousAt_rpow_const 0 (q - 1) (Or.inr (by linarith))
  have h0 : Tendsto (fun s : ℝ => s ^ (q - 1)) (𝓝[>] 0) (𝓝 0) := by
    have := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hq1] using this
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  rw [abs_le]
  constructor
  · have h2 : Tendsto (fun s : ℝ => C⁻¹ * s ^ (q - 1) - C) (𝓝[>] 0) (𝓝 (C⁻¹ * 0 - C)) :=
      (h0.const_mul _).sub_const _
    have := le_of_tendsto_of_tendsto h2 hlim
      (hev.mono fun s hs => (hp.f_growth t ht x hx s hs).1)
    simpa using this
  · have h2 : Tendsto (fun s : ℝ => C * (s ^ (q - 1) + 1)) (𝓝[>] 0) (𝓝 (C * (0 + 1))) :=
      ((h0.add_const 1).const_mul _)
    have := le_of_tendsto_of_tendsto hlim h2
      (hev.mono fun s hs => (hp.f_growth t ht x hx s hs).2)
    simpa using this

/-- The vacuum value `z ↦ f(z.1, z.2, 0)` is a.e. measurable on the cylinder (a pointwise limit
of the measurable functions `f(·,·,1/(n+1))`). -/
theorem f_zero_aemeasurable :
    AEMeasurable (fun z : SpaceTime N => f z.1 z.2 0) (cylMeasure a b T) := by
  classical
  set S : Set (ℝ × Point N × ℝ) := Icc 0 T ×ˢ boxOpen a b ×ˢ Ioi 0 with hS
  have hSm : MeasurableSet S :=
    measurableSet_Icc.prod ((measurableSet_boxOpen a b).prod measurableSet_Ioi)
  have hFc : Measurable (S.piecewise (fun w : ℝ × Point N × ℝ => f w.1 w.2.1 w.2.2)
      (fun _ => 0)) := hp.f_continuous.measurable_piecewise continuousOn_const hSm
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hcpos : ∀ n : ℕ, 0 < c n := fun n => by simp only [hc]; positivity
  have hmeas : ∀ n : ℕ, AEMeasurable (fun z : SpaceTime N =>
      S.piecewise (fun w : ℝ × Point N × ℝ => f w.1 w.2.1 w.2.2) (fun _ => 0) (z.1, z.2, c n))
      (cylMeasure a b T) := fun n =>
    (hFc.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae atTop hmeas ?_
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  filter_upwards [hcyl] with z hz
  have ht : z.1 ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hz.1
  have hseq : Tendsto c atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => hcpos n⟩
  refine ((hp.f_vacuum z.1 ht z.2 hz.2).comp hseq).congr fun n => ?_
  have : (z.1, z.2, c n) ∈ S := ⟨ht, hz.2, hcpos n⟩
  simp [Function.comp, Set.piecewise, this]

/-- **The clipped source is in `L^{q'}`** (`gap:measure-order`, 2148–2152). If `a ≤ α` and
`f(t,x,0) ≤ α` a.e., `α ∈ L^{q'}` and `a` is a.e. strongly measurable, then
`a ∨ f(t,x,0) ∈ L^{q'}`, although `a = -u_t^{ac} + H(x,∇u)` need not be (it is bounded above
only). -/
theorem clip_memLp {a' α : SpaceTime N → ℝ} (ha : AEStronglyMeasurable a' (cylMeasure a b T))
    (hα : MemLp α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hle : ∀ᵐ z ∂(cylMeasure a b T), a' z ≤ α z)
    (hge : ∀ᵐ z ∂(cylMeasure a b T), f z.1 z.2 0 ≤ α z) :
    MemLp (fun z => max (a' z) (f z.1 z.2 0)) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T) := by
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  have hmeas : AEStronglyMeasurable (fun z => max (a' z) (f z.1 z.2 0)) (cylMeasure a b T) :=
    (ha.aemeasurable.max (f_zero_aemeasurable hp)).aestronglyMeasurable
  refine MemLp.mono' (hα.norm.add (memLp_const C)) hmeas ?_
  filter_upwards [hle, hge, hcyl] with z h1 h2 hz
  have h3 := f_zero_abs_le hp (Ioo_subset_Icc_self hz.1) hz.2
  rw [abs_le] at h3
  rw [Real.norm_eq_abs, abs_le]
  have h4 := le_max_right (a' z) (f z.1 z.2 0)
  have h5 : max (a' z) (f z.1 z.2 0) ≤ α z := max_le h1 h2
  have := le_abs_self (α z)
  have := neg_abs_le (α z)
  have := abs_nonneg (α z)
  have := hp.C_pos
  constructor <;> simp only [Real.norm_eq_abs, Pi.add_apply] <;> linarith

variable {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : Point N} (hx : x ∈ boxOpen a b)
include ht hx

/-- Strict increase of `F^*` only above the flat threshold (2155–2159): if `f(0) ≤ s̃ ≤ s` and
`F^*(s̃) = F^*(s)`, then `s̃ = s`. -/
theorem clip_eq_of_Fstar_eq {s s' : ℝ} (h0 : f t x 0 ≤ s') (hle : s' ≤ s)
    (h : Fstar f t x s' = Fstar f t x s) : s' = s := by
  by_contra hne
  have hlt : s' < s := lt_of_le_of_ne hle hne
  have := Fstar_strictMonoOn hp ht hx (show s' ∈ Ici (f t x 0) from h0)
    (show s ∈ Ici (f t x 0) from h0.trans hle) hlt
  linarith

/-- On `{m > 0}`: `(a ∨ f(0)) = f(m)` forces `a = f(m)` (2159, `f(m) > f(0)`). -/
theorem eq_of_clip_eq {a' : ℝ} {m : ℝ} (hm : 0 < m) (h : max a' (f t x 0) = f t x m) :
    a' = f t x m := by
  have := f_zero_lt hp ht hx hm
  rcases le_total a' (f t x 0) with h1 | h1
  · rw [max_eq_right h1] at h; linarith
  · rw [max_eq_left h1] at h; exact h

end Clip

end GomesRicciardiChallenge
end
