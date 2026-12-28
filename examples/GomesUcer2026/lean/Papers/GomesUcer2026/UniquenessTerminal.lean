/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Trace
import Papers.GomesUcer2026.StrongStep2Time

/-!
# Uniqueness of the density: the terminal-inequality mollification

Gomes and Üçer, `main.tex` 3369-3425: Proposition `prop:terminal-ineq-approx`, for the sequence
`υ_n = υ_{ξ_n,τ_n} - δ_n` of `upsilon_n.redefined`, `δ_n = sup_x |u_T - ζ̄_{ξ_n} * u_T|`.

* `termErr`, `deltaSeq`: `u_T - ζ̄_ξ * u_T` and `δ_n`; `tendsto_deltaSeq : δ_n → 0`;
* `constTest`: `υ_n` as a periodic `C¹` test; `constTest_terminal_le : υ_n(T,·) ≤ u_T`;
* `spaceDeriv_constTest`: `Dυ_n = ` the half mollification of `Dυ*` (formula
  `Dupsilon_n.formula-new`, with no correction term);
* `timeDeriv_constTest`: `∂_t υ_n` is that of the corrected test `upsilonTest` of Step 2 (they
  differ by a function of `x` alone), so `neg_timeDeriv_upsilonTest_le` applies unchanged;
* `tendsto_grad_constTest`, `tendsto_trace_constTest`: Proposition `prop:terminal-ineq-approx`
  (`Dupsilon.limit-aux:repeated`, `upsilon-trace-limit-aux:repeated`).

The hypotheses are those of the proposition: `υ ∈ BV` with `Dυ ∈ L^α`, with time traces. No shift
condition and no `hjb_upper` is used, in contrast with the Step 2 versions
(`tendsto_grad_upsilonTest`, `tendsto_trace_upsilonTest`), which take `AdmissibleBV`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Bound

variable {d : ℕ}

/-- A torus mollification of a bounded function is bounded by the same constant. -/
theorem abs_torusMollify_le {a : UnitAddTorus (Fin d) → ℝ} {B : ℝ} (hB : ∀ x, |a x| ≤ B)
    {ζx : EuclideanSpace ℝ (Fin d) → ℝ} (hζc : Continuous ζx)
    (hζs : Function.support ζx ⊆ Metric.closedBall 0 1) (hζ0 : ∀ y, 0 ≤ ζx y)
    (hζ1 : ∫ y, ζx y = 1) {ξ : ℝ} (hξ : 0 < ξ) (x : EuclideanSpace ℝ (Fin d)) :
    |torusMollify ζx ξ a x| ≤ B := by
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (ξ ^ d)⁻¹ * ζx (ξ⁻¹ • y) with hk
  have hkc : Continuous k := continuous_const.mul (hζc.comp (continuous_const_smul ξ⁻¹))
  have hk0 : ∀ y, 0 ≤ k y := fun y => mul_nonneg (inv_nonneg.2 (pow_nonneg hξ.le _)) (hζ0 _)
  have hk1 : ∫ y, k y = 1 := integral_spatialKernel hζ1 hξ
  have hksupp : ∀ y, k y ≠ 0 → ‖y‖ ≤ ξ := by
    intro y hy
    have h2 : ζx (ξ⁻¹ • y) ≠ 0 := right_ne_zero_of_mul hy
    have hn := mem_closedBall_zero_iff.1 (hζs h2)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hξ.le] at hn
    rwa [inv_mul_le_iff₀ hξ, mul_one] at hn
  have hkcs : HasCompactSupport k :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ξ) fun y hy =>
        mem_closedBall_zero_iff.2 (hksupp y hy)
  have hkint : Integrable k := hkc.integrable_of_hasCompactSupport hkcs
  have hBk : ∫ y, B * k y = B := by rw [integral_const_mul, hk1, mul_one]
  unfold torusMollify
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := fun y => a (torusQuotient d (x + y)) * k y)
    (hkint.const_mul B) (Eventually.of_forall fun y => ?_)).trans hBk.le
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hk0 y)]
  exact mul_le_mul_of_nonneg_right (hB _) (hk0 y)

end Bound

section Terminal

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {τυ : SignedMeasure (Q d)}

/-- `u_T - ζ̄_{ξ_n} * u_T` on `ℝᵈ`. -/
def termErr (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  D.uT (T, y) - torusMollify M.ζx (P.ξ n) (terminalValue D) y

theorem abs_termErr_le (M : Mollifiers d) (P : Step2Params d T τυ) :
    ∃ B : ℝ, ∀ n y, |termErr D M P n y| ≤ B := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_uT D
  refine ⟨K + K, fun n y => ?_⟩
  have h1 : |D.uT (T, y)| ≤ K := by
    have := hK (torusQuotient d y)
    rwa [terminalValue_lift D y] at this
  have h2 := abs_torusMollify_le hK M.smooth_x.continuous M.supp_x M.nonneg_x M.int_x
    (P.ξ_pos n) y
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **`δ_n = sup_x |u_T - ζ̄_{ξ_n} * u_T|`** (`main.tex` 3375-3379). -/
def deltaSeq (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) : ℝ :=
  ⨆ y : EuclideanSpace ℝ (Fin d), |termErr D M P n y|

theorem abs_termErr_le_deltaSeq (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) : |termErr D M P n y| ≤ deltaSeq D M P n := by
  obtain ⟨B, hB⟩ := abs_termErr_le D M P
  exact le_ciSup (f := fun y => |termErr D M P n y|) ⟨B, by rintro _ ⟨y, rfl⟩; exact hB n y⟩ y

theorem deltaSeq_nonneg (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) :
    0 ≤ deltaSeq D M P n :=
  (abs_nonneg _).trans (abs_termErr_le_deltaSeq D M P n 0)

/-- `δ_n → 0` (`main.tex` 3380, since `u_T ∈ C¹`). -/
theorem tendsto_deltaSeq (M : Mollifiers d) (P : Step2Params d T τυ) :
    Tendsto (deltaSeq D M P) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (deltaSeq_nonneg D M P n),
    fun a ha => ?_⟩
  filter_upwards [uniform_terminal_sub D M P (a / 2) (by linarith)] with n hn
  have : deltaSeq D M P n ≤ a / 2 := ciSup_le fun y => hn y
  linarith

variable {υ : Q d → ℝ}

/-- **`υ_n = υ_{ξ_n,τ_n} - δ_n`** (`main.tex` 3369-3372, `upsilon_n.redefined`), as a periodic `C¹`
test. In contrast with `upsilonTest`, the terminal value is corrected by a constant only. -/
def constTest (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) : C1PeriodicTest d where
  toFun z := halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
    (extendTerminal T υ (terminalValue D)) z - deltaSeq D M P n
  contDiff := by
    have hH : ContDiff ℝ 1 (halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
        (extendTerminal T υ (terminalValue D))) :=
      (contDiff_halfMollify (contDiff_halfKernel (τ := P.τ n) (ξ := P.ξ n) M.smooth_t M.smooth_x)
        (hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n))
        (locallyIntegrable_extendTerminal hT hυ (integrable_terminalValue D))).of_le
          (by exact_mod_cast le_top)
    exact hH.sub contDiff_const
  periodic := by
    intro t k x
    have h1 := halfMollify_periodic (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
      (extendTerminal T υ (terminalValue D)) t k x
    simp only at h1 ⊢
    rw [h1]

theorem constTest_apply (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    constTest D M P hT hυ n z = halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
      (extendTerminal T υ (terminalValue D)) z - deltaSeq D M P n := rfl

/-- **The terminal inequality `υ_n(T,·) ≤ u_T`** (`main.tex` 3381-3385). -/
theorem constTest_terminal_le (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) (x : UnitAddTorus (Fin d)) :
    (constTest D M P hT hυ n).toCylinder (T, x) ≤ terminalValue D x := by
  have hterm := halfMollify_halfKernel_terminal (ζx := M.ζx) (ξ := P.ξ n)
    (f := extendTerminal T υ (terminalValue D)) M.supp_t M.int_t (P.τ_pos n) (terminalValue D)
    (fun q hq => extendTerminal_of_ge hT hq.le) (torusSection d x)
  simp only [C1PeriodicTest.toCylinder, Function.comp, cylinderSection, constTest_apply]
  rw [hterm]
  have h1 := abs_termErr_le_deltaSeq D M P n (torusSection d x)
  have h2 := (abs_le.1 h1).1
  have e : terminalValue D x = D.uT (T, torusSection d x) := rfl
  rw [e]
  unfold termErr at h2
  linarith

/-- The value of `υ_n` at time `0`. -/
theorem constTest_zero (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) (x : UnitAddTorus (Fin d)) :
    (constTest D M P hT hυ n).toCylinder (0, x) =
      halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (extendTerminal T υ (terminalValue D))
        (0, torusSection d x) - deltaSeq D M P n := rfl

/-- The time derivative of `υ_n` is that of the half mollification of `υ*`. -/
theorem timeDeriv_constTest (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) (q : Q d) :
    (constTest D M P hT hυ n).timeDeriv q =
      fderiv ℝ (halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
        (extendTerminal T υ (terminalValue D))) (cylinderSection d q) (1, 0) := by
  unfold C1PeriodicTest.timeDeriv
  change fderiv ℝ (fun z => halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
    (extendTerminal T υ (terminalValue D)) z - deltaSeq D M P n) _ _ = _
  rw [fderiv_sub_const]

/-- `∂_t υ_n` equals `∂_t` of the corrected test `upsilonTest` of Step 2, so that
`neg_timeDeriv_upsilonTest_le` (`eq:upsilon_t.singular.removed`) applies to `υ_n`. -/
theorem timeDeriv_constTest_eq (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) (q : Q d) :
    (constTest D M P hT hυ n).timeDeriv q = (upsilonTest D M P hT hυ n).timeDeriv q := by
  rw [timeDeriv_constTest, timeDeriv_upsilonTest]

/-- **`eq:upsilon_t.singular.removed:repeated`** (`main.tex` 3440-3447): for `t > 0`,
`-(υ_n)_t ≤ K_n * (-υ*)_t^{ac}`. -/
theorem neg_timeDeriv_constTest_le {m : Q d → ℝ} {gυ : Q d → E d}
    {aυ bυ : UnitAddTorus (Fin d) → ℝ}
    (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (n : ℕ) (q : Q d) (hq : 0 < q.1) :
    -(constTest D M P hT hυ.bv.2.1 n).timeDeriv q ≤
      halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
        (extendTerminal T (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0))
        (cylinderSection d q) := by
  rw [timeDeriv_constTest_eq]
  exact neg_timeDeriv_upsilonTest_le D M P hT hυ n q hq

end Terminal

section Approx

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {τυ : SignedMeasure (Q d)} {υ : Q d → ℝ} {gυ : Q d → E d}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- **`Dυ_n = K_n * Dυ*`** (`main.tex` 3405-3408, `Dupsilon_n.formula-new`), for `t > 0`. -/
theorem testGradient_constTest_apply (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (n : ℕ) (i : Fin d) (q : Q d) (hq : 0 < q.1) :
    testGradient (constTest D M P hT hbv.2.1 n) q i =
      halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (gradExt D gυ i)
        (cylinderSection d q) := by
  have hτ := P.τ_pos n
  set K := halfKernel M.ζt M.ζx (P.τ n) (P.ξ n) with hKdef
  have hK : ContDiff ℝ ∞ K := contDiff_halfKernel M.smooth_t M.smooth_x
  have hKc : HasCompactSupport K := hasCompactSupport_halfKernel M.supp_t M.supp_x hτ (P.ξ_pos n)
  have hKt : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), v.1 ≤ 0 → K v = 0 := fun v hv =>
    halfKernel_eq_zero_of_not_mem M.supp_t hτ (Or.inl hv)
  have hKτ : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), P.τ n < v.1 → K v = 0 := fun v hv =>
    halfKernel_eq_zero_of_not_mem M.supp_t hτ (Or.inr hv.le)
  have hF := locallyIntegrable_extendTerminal hT hbv.2.1 (integrable_terminalValue D)
  have hb : ∀ v : ℝ × EuclideanSpace ℝ (Fin d),
      ((cylinderSection d q).1 + P.τ n + 1) - (cylinderSection d q).1 - 1 < v.1 → K v = 0 :=
    fun v hv => hKτ v (by linarith)
  have g1 := fderiv_halfMollify_space hK hKc hKt (z := cylinderSection d q) hq hb hF i
    (hasWeakSpaceDerivHalf_gradExt D hT hbv i)
  have e1 : testGradient (constTest D M P hT hbv.2.1 n) q i =
      fderiv ℝ (constTest D M P hT hbv.2.1 n).toFun (cylinderSection d q)
        (0, EuclideanSpace.single i 1) := rfl
  rw [e1]
  change fderiv ℝ (fun z => halfMollify K (extendTerminal T υ (terminalValue D)) z -
    deltaSeq D M P n) _ _ = _
  rw [fderiv_sub_const]
  exact g1

/-- **`Dυ_n → Dυ` in `L^α(Q; ℝᵈ)`** (Proposition `prop:terminal-ineq-approx`,
`Dupsilon.limit-aux:repeated`, `main.tex` 3395-3422). -/
theorem tendsto_grad_constTest (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) :
    Tendsto (fun n => eLpNorm (fun z => testGradient (constTest D M P hT hbv.2.1 n) z - gυ z)
      (ENNReal.ofReal α) (cylinderMeasure d T)) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.2 D.hα.le
  set A : ℕ → Fin d → Q d → ℝ := fun n i q =>
    halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (gradExt D gυ i) (cylinderSection d q) -
      gradExt D gυ i q with hA
  have ht : ∀ᵐ q ∂cylinderMeasure d T, q.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hae : ∀ n i, (fun z => (testGradient (constTest D M P hT hbv.2.1 n) z - gυ z) i) =ᵐ[
      cylinderMeasure d T] A n i := by
    intro n i
    filter_upwards [ht] with q hq
    simp only [PiLp.sub_apply]
    rw [testGradient_constTest_apply D M P hT hbv n i q hq.1]
    simp only [hA, gradExt, extendTerminal_of_mem hq.1 hq.2]
  have hcomp : ∀ n i, eLpNorm (fun z => (testGradient (constTest D M P hT hbv.2.1 n) z -
      gυ z) i) (ENNReal.ofReal α) (cylinderMeasure d T) =
      eLpNorm (A n i) (ENNReal.ofReal α) (cylinderMeasure d T) := fun n i =>
    eLpNorm_congr_ae (hae n i)
  have hAlim : ∀ i, Tendsto (fun n => eLpNorm (A n i) (ENNReal.ofReal α) (cylinderMeasure d T))
      atTop (𝓝 0) := fun i => tendsto_halfMollify_gradExt D M P hT hg i
  have hsum : Tendsto (fun n => ∑ i, eLpNorm (A n i) (ENNReal.ofReal α) (cylinderMeasure d T))
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hAlim i)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    fun n => ?_
  have hfm : AEStronglyMeasurable (fun z => testGradient (constTest D M P hT hbv.2.1 n) z -
      gυ z) (cylinderMeasure d T) :=
    (aesm_testGradient (d := d) (T := T) _).sub hg.aestronglyMeasurable
  exact (eLpNorm_euclid_le hp1 hfm).trans (Finset.sum_le_sum fun i _ => (hcomp n i).le)

/-- The first term of the initial trace: `|υ_{ξ_n,τ_n}(0,y) - ζ̄_{ξ_n} * υ(0,·)(y)| ≤ ‖ζ̄‖_∞ ξ_n`
(`main.tex` 3430-3438), for `υ ∈ BV` with traces (the hypotheses of
`abs_halfMollify_zero_sub_le` without the rest of `AdmissibleBV`). -/
theorem abs_halfMollify_zero_sub_le' (M : Mollifiers d) (P : Step2Params d T τυ)
    (hbv : HasAnisotropicBV T υ gυ τυ) (htr : HasTimeTraces T υ aυ bυ) {Mx : ℝ}
    (hMx : ∀ y, M.ζx y ≤ Mx) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    |halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (extendTerminal T υ (terminalValue D))
        (0, y) - torusMollify M.ζx (P.ξ n) aυ y| ≤ Mx * P.ξ n := by
  have hξ := P.ξ_pos n
  have hMx0 : 0 ≤ Mx := (M.nonneg_x 0).trans (hMx 0)
  have h1 := halfMollify_halfKernel_trace_bound hbv htr M.smooth_t M.smooth_x M.supp_t
    M.supp_x M.nonneg_t M.nonneg_x M.cs_t M.int_t hMx (P.τ_pos n) (P.τ_le n) hξ (P.ξ_lt n) y
    (f := extendTerminal T υ (terminalValue D)) (fun q hq0 hqT => extendTerminal_of_mem hq0 hqT)
  rw [integral_trace_comparison htr.2.2.1 M.smooth_t M.smooth_x M.supp_t M.supp_x M.int_t
    M.nonneg_x hMx hξ y] at h1
  refine h1.trans ?_
  have hpow : 0 < P.ξ n ^ d := pow_pos hξ d
  have hs := (P.strip n).le
  calc ((P.ξ n ^ d)⁻¹ * Mx) * (τυ.variation (Prod.fst ⁻¹' Ioo 0 (P.τ n))).toReal
      ≤ ((P.ξ n ^ d)⁻¹ * Mx) * P.ξ n ^ (d + 1) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (inv_nonneg.2 hpow.le) hMx0)
    _ = Mx * P.ξ n := by
        rw [pow_succ]
        field_simp

/-- **`υ_n(0,·) → υ(0,·)` in `L¹(𝕋ᵈ)`** (Proposition `prop:terminal-ineq-approx`,
`upsilon-trace-limit-aux:repeated`, `main.tex` 3424-3438). -/
theorem tendsto_trace_constTest (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (htr : HasTimeTraces T υ aυ bυ) :
    Tendsto (fun n => ∫ x, |(constTest D M P hT hbv.2.1 n).toCylinder (0, x) - aυ x|
      ∂torusMeasure d) atTop (𝓝 0) := by
  obtain ⟨Mx, hMx⟩ := M.bdd_x
  have hMx0 : 0 ≤ Mx := (M.nonneg_x 0).trans (hMx 0)
  have haυ : Integrable aυ (torusMeasure d) := htr.2.2.1
  set L : ℕ → ℝ := fun n => ∫ x, |torusMollify M.ζx (P.ξ n) aυ (torusSection d x) - aυ x|
    ∂torusMeasure d with hL
  have hLlim : Tendsto L atTop (𝓝 0) :=
    tendsto_torusMollify_L1 haυ M.smooth_t M.smooth_x M.supp_t M.supp_x M.nonneg_t M.nonneg_x
      M.int_t M.int_x P.ξ_pos P.ξ_tendsto
  have hLint : ∀ n, Integrable (fun x => |torusMollify M.ζx (P.ξ n) aυ (torusSection d x) -
      aυ x|) (torusMeasure d) := by
    intro n
    have hc := continuous_torusMollify haυ M.smooth_t M.smooth_x M.supp_t M.supp_x M.int_t
      (P.ξ_pos n)
    have h1 : Integrable (fun x => torusMollify M.ζx (P.ξ n) aυ (torusSection d x))
        (torusMeasure d) :=
      (continuous_comp_torusSection_memLp_top hc).integrable le_top
    exact (h1.sub haυ).abs
  have hbound : ∀ n, ∫ x, |(constTest D M P hT hbv.2.1 n).toCylinder (0, x) - aυ x|
      ∂torusMeasure d ≤ (Mx * P.ξ n + deltaSeq D M P n) + L n := by
    intro n
    have hpt : ∀ x, |(constTest D M P hT hbv.2.1 n).toCylinder (0, x) - aυ x| ≤
        (Mx * P.ξ n + deltaSeq D M P n) +
          |torusMollify M.ζx (P.ξ n) aυ (torusSection d x) - aυ x| := by
      intro x
      rw [constTest_zero D M P hT hbv.2.1 n x]
      have e1 := abs_halfMollify_zero_sub_le' D M P hbv htr hMx n (torusSection d x)
      have e3 := deltaSeq_nonneg D M P n
      set h0 := halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
        (extendTerminal T υ (terminalValue D)) (0, torusSection d x)
      set tm := torusMollify M.ζx (P.ξ n) aυ (torusSection d x)
      set δ := deltaSeq D M P n
      have : h0 - δ - aυ x = (h0 - tm) + (tm - aυ x) - δ := by ring
      calc |h0 - δ - aυ x| = |(h0 - tm) + (tm - aυ x) - δ| := by rw [this]
        _ ≤ |h0 - tm| + |tm - aυ x| + |δ| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_add_le _ _
        _ ≤ (Mx * P.ξ n + δ) + |tm - aυ x| := by rw [abs_of_nonneg e3]; linarith
    have hrhs : Integrable (fun x => (Mx * P.ξ n + deltaSeq D M P n) +
        |torusMollify M.ζx (P.ξ n) aυ (torusSection d x) - aυ x|) (torusMeasure d) :=
      (integrable_const _).add (hLint n)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hrhs
      (Eventually.of_forall hpt)).trans ?_
    rw [integral_add (integrable_const _) (hLint n), integral_const]
    simp [hL]
  have hξ0 : Tendsto (fun n => Mx * P.ξ n) atTop (𝓝 0) := by
    simpa using P.ξ_tendsto.const_mul Mx
  have hup : Tendsto (fun n => (Mx * P.ξ n + deltaSeq D M P n) + L n) atTop (𝓝 0) := by
    simpa using (hξ0.add (tendsto_deltaSeq D M P)).add hLlim
  exact squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) hbound hup

end Approx

end

end Papers.GomesUcer2026
