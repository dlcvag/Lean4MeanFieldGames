/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceWeak
import Papers.GomesRicciardi2026.PointwiseFinite
import Papers.GomesRicciardi2026.PointwiseFlux
import Papers.GomesRicciardi2026.NormalizationSolutions
import AnalysisBase.Convex.IntegralFunctional

/-!
# Weak lower semicontinuity of the two convex integrals (packet P9, paper 1943–1962, E11, E12)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

* `liminf_le_real`: bookkeeping for `EReal` lower limits of real sequences;
* `H_lsc_limit`: `∫ H(x,∇v̄) φ ≤ c` if `∫ H(x,∇v_k) φ ≤ c_k → c` and `∇v_k ⇀ G` weakly in
  `L^r`, with `G` the class of `∇v̄` (1944–1952: the Hamiltonian is convex and continuous);
* `Fstar_lsc_limit`: `∫ F*(x,ᾱ) ≤ c` if `∫ F*(x,α_k) ≤ c_k → c` and `α_k ⇀ ᾱ` weakly in `L^{q'}`
  (1958–1962).

Both are instances of `weighted_integral_le_liminf_of_weakly_tendsto` (GR-CONVEX-1), the integrand
being cut off outside the open box (resp. the cylinder), where the hypotheses fail.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026 AnalysisBase.Convex
open AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

/-- If the `EReal` lower limit of real numbers `I_m` dominates `I` and `I_m ≤ c_m → c`, then
`I ≤ c`. -/
theorem liminf_le_real {I c : ℝ} {Ik ck : ℕ → ℝ}
    (hI : ((I : ℝ) : EReal) ≤ liminf (fun m => ((Ik m : ℝ) : EReal)) atTop)
    (hle : ∀ᶠ m in atTop, Ik m ≤ ck m) (hc : Tendsto ck atTop (𝓝 c)) : I ≤ c := by
  have h1 : liminf (fun m => ((Ik m : ℝ) : EReal)) atTop ≤
      liminf (fun m => ((ck m : ℝ) : EReal)) atTop :=
    liminf_le_liminf (hle.mono fun m hm => EReal.coe_le_coe_iff.2 hm)
  have h2 : liminf (fun m => ((ck m : ℝ) : EReal)) atTop = ((c : ℝ) : EReal) :=
    (EReal.tendsto_coe.2 hc).liminf_eq
  exact EReal.coe_le_coe_iff.1 (hI.trans (h1.trans h2.le))

section Lsc

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C : ℝ}

/-- **Weak lower semicontinuity of `∫ H(x,∇v) φ`** (1944–1952). -/
theorem H_lsc_limit [Fact (1 ≤ ENNReal.ofReal r)] (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (φ : TestTimeC1 (n + 1)) (hφ0 : ∀ z, 0 ≤ φ.toFun z) {w : ℕ → C1Cyl a b T}
    {g : SpaceTime (n + 1) → Point (n + 1)}
    {G : Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r) (cylMeasure a b T)}
    (hGg : ∀ᵐ z ∂(cylMeasure a b T), G z = WithLp.toLp 2 (g z))
    (hgm : ∀ i, MemLp (fun z => g z i) (ENNReal.ofReal r) (cylMeasure a b T))
    (hw : ∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r)
          (cylMeasure a b T)),
        Tendsto (fun m => ℓ ((memLp_grad_toLp (w m) r).toLp _)) atTop (𝓝 (ℓ G)))
    (hI : ∀ m, Integrable (fun z => H z.2 ((w m).grad z) * φ.toFun z) (cylMeasure a b T))
    {c : ℕ → ℝ} {c0 : ℝ}
    (hle : ∀ᶠ m in atTop,
      ∫ z, H z.2 ((w m).grad z) * φ.toFun z ∂(cylMeasure a b T) ≤ c m)
    (hc : Tendsto c atTop (𝓝 c0)) :
    ∫ z, H z.2 (g z) * φ.toFun z ∂(cylMeasure a b T) ≤ c0 := by
  classical
  have hr := hp.r_gt
  have hC := hp.C_pos
  -- the integrand, cut off outside the open box
  set jj : SpaceTime (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z e => if z.2 ∈ boxOpen a b then H z.2 (WithLp.ofLp e) else 0 with hjj
  have hjj_pos : ∀ (z : SpaceTime (n + 1)) (e : EuclideanSpace ℝ (Fin (n + 1))),
      z.2 ∈ boxOpen a b → jj z e = H z.2 (WithLp.ofLp e) := fun z e hz => by
    simp only [hjj]; rw [ite_eq_left hz]
  have hjm : Measurable (Function.uncurry jj) := by
    have h := (Hcut_measurable hp (T := T)).comp
      (show Measurable (fun w : SpaceTime (n + 1) × EuclideanSpace ℝ (Fin (n + 1)) =>
          (w.1.2, WithLp.ofLp w.2)) from
        (measurable_snd.comp measurable_fst).prodMk
          ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd))
    convert h using 1
    funext w
    simp [Function.uncurry, hjj]
  have hconv : ∀ᵐ z ∂(cylMeasure a b T), ConvexOn ℝ univ (jj z) := by
    filter_upwards [ae_cylMeasure_mem_box a b T] with z hz
    have hc1 := (hp.H_strictConvex z.2 hz).convexOn
    have hconvE : ConvexOn ℝ univ (fun e : EuclideanSpace ℝ (Fin (n + 1)) =>
        H z.2 (WithLp.ofLp e)) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab => by
        have := hc1.2 (mem_univ (WithLp.ofLp x)) (mem_univ (WithLp.ofLp y)) ha hb hab
        simpa using this⟩
    have : jj z = fun e => H z.2 (WithLp.ofLp e) := funext fun e => hjj_pos z e hz
    rw [this]; exact hconvE
  have hbound : ∀ᵐ z ∂(cylMeasure a b T), ∀ e, -C ≤ jj z e := by
    filter_upwards with z e
    by_cases hz : z.2 ∈ boxOpen a b
    · rw [hjj_pos z e hz]
      have := (hp.H_growth z.2 hz (WithLp.ofLp e)).1
      have h3 : 0 ≤ C⁻¹ * vnorm (WithLp.ofLp e) ^ r :=
        mul_nonneg (inv_nonneg.2 hC.le) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      linarith
    · simp only [hjj]; rw [ite_eq_right hz]; linarith
  have hθm : Measurable φ.toFun := φ.continuous.measurable
  have hb : Integrable (fun z => φ.toFun z * (-C)) (cylMeasure a b T) :=
    (φ.integrable a b T).mul_const _
  have hlsc := weighted_integral_le_liminf_of_weakly_tendsto (cylMeasure a b T)
    (ENNReal.ofReal r) jj hjm hconv φ.toFun
    (fun _ => -C) hθm (Eventually.of_forall hφ0) hb hbound
    (fun m => (memLp_grad_toLp (w m) r).toLp _) G (tendsto_toWeakSpace_of_dual hw)
  -- identification of the integrals
  obtain ⟨M, hM⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) φ.continuous
  have hHg : Integrable (fun z => H z.2 (g z)) (cylMeasure a b T) := H_integrable hp hgm
  have hLHS : ∫ z, H z.2 (g z) * φ.toFun z ∂(cylMeasure a b T) =
      ∫ z, φ.toFun z * jj z (G z) ∂(cylMeasure a b T) := by
    refine integral_congr_ae ?_
    filter_upwards [hGg, ae_cylMeasure_mem_box a b T] with z hz hzb
    rw [hjj_pos _ _ hzb, hz]
    simp [mul_comm]
  have hLHSi : Integrable (fun z => φ.toFun z * jj z (G z)) (cylMeasure a b T) := by
    have : Integrable (fun z => H z.2 (g z) * φ.toFun z) (cylMeasure a b T) :=
      hHg.mul_bdd φ.continuous.aestronglyMeasurable hM
    refine this.congr ?_
    filter_upwards [hGg, ae_cylMeasure_mem_box a b T] with z hz hzb
    rw [hjj_pos _ _ hzb, hz]
    simp [mul_comm]
  have hRHS : ∀ m, ∫ z, φ.toFun z * jj z (((memLp_grad_toLp (w m) r).toLp _ :
        Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r) (cylMeasure a b T)) z)
        ∂(cylMeasure a b T) =
      ∫ z, H z.2 ((w m).grad z) * φ.toFun z ∂(cylMeasure a b T) := fun m => by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_grad_toLp (w m) r).coeFn_toLp, ae_cylMeasure_mem_box a b T] with z hz hzb
    rw [hjj_pos _ _ hzb, hz]
    simp [mul_comm]
  have hRHSi : ∀ m, Integrable (fun z => φ.toFun z * jj z (((memLp_grad_toLp (w m) r).toLp _ :
        Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r) (cylMeasure a b T)) z))
        (cylMeasure a b T) := fun m => by
    refine (hI m).congr ?_
    filter_upwards [(memLp_grad_toLp (w m) r).coeFn_toLp, ae_cylMeasure_mem_box a b T] with z hz hzb
    rw [hjj_pos _ _ hzb, hz]
    simp [mul_comm]
  rw [erealIntegral_coe_eq _ hLHSi] at hlsc
  simp only [fun m => erealIntegral_coe_eq _ (hRHSi m)] at hlsc
  rw [hLHS]
  refine liminf_le_real (Ik := fun m => ∫ z, φ.toFun z * jj z (((memLp_grad_toLp (w m) r).toLp _ :
        Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r) (cylMeasure a b T)) z)
        ∂(cylMeasure a b T)) hlsc (hle.mono fun m hm => ?_) hc
  rw [hRHS m]
  exact hm

/-- **Weak lower semicontinuity of `∫ F*(x,α)`** (1958–1962). -/
theorem Fstar_lsc_limit [Fact (1 ≤ ENNReal.ofReal (conjExp q))]
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) {S : ℕ → SpaceTime (n + 1) → ℝ}
    (hS : ∀ m, MemLp (S m) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    {A : Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)}
    (hw : ∀ ℓ : StrongDual ℝ (Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)),
        Tendsto (fun m => ℓ ((hS m).toLp _)) atTop (𝓝 (ℓ A)))
    {c : ℕ → ℝ} {c0 : ℝ}
    (hle : ∀ᶠ m in atTop, ∫ z, Fstar f z.1 z.2 (S m z) ∂(cylMeasure a b T) ≤ c m)
    (hc : Tendsto c atTop (𝓝 c0)) :
    ∫ z, Fstar f z.1 z.2 (A z) ∂(cylMeasure a b T) ≤ c0 := by
  classical
  set SS : Set (ℝ × Point (n + 1) × ℝ) := Icc 0 T ×ˢ boxOpen a b ×ˢ univ with hSS
  have hSSm : MeasurableSet SS :=
    measurableSet_Icc.prod ((measurableSet_boxOpen a b).prod MeasurableSet.univ)
  set jj : SpaceTime (n + 1) → ℝ → ℝ := fun z s =>
    if z.1 ∈ Icc (0 : ℝ) T ∧ z.2 ∈ boxOpen a b then Fstar f z.1 z.2 s else 0 with hjj
  have hjj_pos : ∀ (z : SpaceTime (n + 1)) (s : ℝ), z.1 ∈ Icc (0 : ℝ) T → z.2 ∈ boxOpen a b →
      jj z s = Fstar f z.1 z.2 s := fun z s h1 h2 => by
    simp only [hjj]; rw [ite_eq_left ⟨h1, h2⟩]
  have hjm : Measurable (Function.uncurry jj) := by
    set Fc : ℝ × Point (n + 1) × ℝ → ℝ := SS.piecewise
      (fun w : ℝ × Point (n + 1) × ℝ => Fstar f w.1 w.2.1 w.2.2) (fun _ => 0) with hFcdef
    have hFc : Measurable Fc :=
      (Fstar_continuousOn hp).measurable_piecewise continuousOn_const hSSm
    have hk : Measurable (fun w : SpaceTime (n + 1) × ℝ => (w.1.1, w.1.2, w.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hfun : Function.uncurry jj = Fc ∘ (fun w : SpaceTime (n + 1) × ℝ =>
        (w.1.1, w.1.2, w.2)) := by
      funext w
      by_cases hw : w.1.1 ∈ Icc (0 : ℝ) T ∧ w.1.2 ∈ boxOpen a b
      · have hm : (w.1.1, w.1.2, w.2) ∈ SS := ⟨hw.1, hw.2, mem_univ _⟩
        simp only [Function.comp, hFcdef, Set.piecewise_eq_of_mem _ _ _ hm]
        exact hjj_pos w.1 w.2 hw.1 hw.2
      · have hm : (w.1.1, w.1.2, w.2) ∉ SS := fun h => hw ⟨h.1, h.2.1⟩
        simp only [Function.comp, hFcdef, Set.piecewise_eq_of_notMem _ _ _ hm]
        change jj w.1 w.2 = 0
        simp only [hjj]; rw [ite_eq_right hw]
    rw [hfun]; exact hFc.comp hk
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z.1 ∈ Icc (0 : ℝ) T ∧ z.2 ∈ boxOpen a b := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hconv : ∀ᵐ z ∂(cylMeasure a b T), ConvexOn ℝ univ (jj z) := by
    filter_upwards [hcyl] with z hz
    have : jj z = Fstar f z.1 z.2 := funext fun s => hjj_pos z s hz.1 hz.2
    rw [this]; exact Fstar_convexOn hp hz.1 hz.2
  have hbound : ∀ᵐ z ∂(cylMeasure a b T), ∀ s, (0 : ℝ) ≤ jj z s := by
    filter_upwards [hcyl] with z hz s
    rw [hjj_pos z s hz.1 hz.2]; exact Fstar_nonneg hp hz.1 hz.2 s
  have hb : Integrable (fun z : SpaceTime (n + 1) => (fun _ => (1 : ℝ)) z * (fun _ => (0 : ℝ)) z)
      (cylMeasure a b T) := by simp
  have hlsc := weighted_integral_le_liminf_of_weakly_tendsto (cylMeasure a b T)
    (ENNReal.ofReal (conjExp q)) jj hjm hconv (fun _ => (1 : ℝ))
    (fun _ => 0) measurable_const (Eventually.of_forall fun _ => zero_le_one) hb hbound
    (fun m => (hS m).toLp _) A (tendsto_toWeakSpace_of_dual hw)
  have hAi : Integrable (fun z => Fstar f z.1 z.2 (A z)) (cylMeasure a b T) :=
    Fstar_integrable hp (Lp.memLp A)
  have hLHSi : Integrable (fun z => (1 : ℝ) * jj z (A z)) (cylMeasure a b T) := by
    refine hAi.congr ?_
    filter_upwards [hcyl] with z hz
    rw [hjj_pos _ _ hz.1 hz.2, one_mul]
  have hRHSi : ∀ m, Integrable (fun z => (1 : ℝ) * jj z (((hS m).toLp _ :
      Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) z)) (cylMeasure a b T) := fun m => by
    refine (Fstar_integrable hp (hS m)).congr ?_
    filter_upwards [(hS m).coeFn_toLp, hcyl] with z hz hzc
    rw [hjj_pos _ _ hzc.1 hzc.2, one_mul, hz]
  have hRHS : ∀ m, ∫ z, (1 : ℝ) * jj z (((hS m).toLp _ :
      Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) z) ∂(cylMeasure a b T) =
      ∫ z, Fstar f z.1 z.2 (S m z) ∂(cylMeasure a b T) := fun m => by
    refine integral_congr_ae ?_
    filter_upwards [(hS m).coeFn_toLp, hcyl] with z hz hzc
    rw [hjj_pos _ _ hzc.1 hzc.2, one_mul, hz]
  have hLHS : ∫ z, Fstar f z.1 z.2 (A z) ∂(cylMeasure a b T) =
      ∫ z, (1 : ℝ) * jj z (A z) ∂(cylMeasure a b T) := by
    refine integral_congr_ae ?_
    filter_upwards [hcyl] with z hz
    rw [hjj_pos _ _ hz.1 hz.2, one_mul]
  rw [erealIntegral_coe_eq _ hLHSi] at hlsc
  simp only [fun m => erealIntegral_coe_eq _ (hRHSi m)] at hlsc
  rw [hLHS]
  refine liminf_le_real (Ik := fun m => ∫ z, (1 : ℝ) * jj z (((hS m).toLp _ :
      Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) z) ∂(cylMeasure a b T))
    hlsc (hle.mono fun m hm => ?_) hc
  rw [hRHS m]
  exact hm

end Lsc

end GomesRicciardiChallenge
end
