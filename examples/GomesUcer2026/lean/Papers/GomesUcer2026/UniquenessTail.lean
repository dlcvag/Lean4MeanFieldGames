/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessLq2

/-!
# The tail `Ĩ_n` of `I_n` (`hc2-leftover-converges-Lbeta'`, `main.tex` 3641-3690), part A

`I_n = I_n^A + Ĩ_n`, with `I_n^A = K_n * h^{c,A}` (the branch `t' < T`) and
`Ĩ_n = K_n * h^{c,B}` (the branch `t' ≥ T`, `h^{c,B} = H(z, Du_T(x'), m(z)) + f(m(z))`).

* `hcBF`, `IconvAF`, `IconvBF`, `hcFunF_eq_add`;
* `integrable_Kn_hcFunF`, `integrable_Kn_hcBF`: integrability for a.e. `z`;
* `IconvF_eq_add`: `I_n = I_n^A + Ĩ_n` a.e.;
* `abs_IconvBF_le`: `|Ĩ_n| ≤ 1_{t > T - τ_n} W`, with `W ∈ L^{β'}`
  (`m^{β-1} + V + 1` of the paper).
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

section Tail

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) (f : ℝ≥0 → ℝ) (m : Q d → ℝ) (gυ : Q d → E d)

/-- The branch `t' ≥ T` of `h^c`: `H(z, Du_T(x'), m(z)) + f(m(z))`. -/
def hcBF (z z' : Q d) : ℝ :=
  if z'.1 < T then 0 else D.H z (duTV D z'.2) (Real.toNNReal (m z)) + f (Real.toNNReal (m z))

/-- `I_n^A(z) = ∫ K_n(v) h^{c,A}(z + v; z) dv`. -/
def IconvAF {τυ : SignedMeasure (Q d)} (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ)
    (z : Q d) : ℝ := ∫ v, Kn M P n v * hcAF D f m gυ z (shiftPt d z v)

/-- `Ĩ_n(z) = ∫ K_n(v) h^{c,B}(z + v; z) dv`. -/
def IconvBF {τυ : SignedMeasure (Q d)} (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ)
    (z : Q d) : ℝ := ∫ v, Kn M P n v * hcBF D f m z (shiftPt d z v)

theorem hcFunF_eq_add (z z' : Q d) :
    hcFunF D f m gυ z z' = hcAF D f m gυ z z' + hcBF D f m z z' := by
  by_cases h : z'.1 < T
  · simp [hcAF, hcBF, h]
  · have g1 : gradExtV D gυ z' = duTV D z'.2 := by
      ext i
      simp [gradExtV, gradExt, duTV, extendTerminal_of_ge D.hT (not_lt.1 h)]
    simp [hcAF, hcBF, h, hcFunF, EFun, g1, extendTerminal_of_ge D.hT (not_lt.1 h)]

/-- The bound of `h^{c,B}`: `W(z) = C'(B^α + |m|^{β-1} + V) + c (|m|^{β-1} + 1)`. -/
def tailW (C' B c : ℝ) (z : Q d) : ℝ :=
  C' * (B ^ α + |m z| ^ (β - 1) + D.V z) + c * (|m z| ^ (β - 1) + 1)

variable {D f m gυ}

theorem abs_hcBF_le {C' B c : ℝ} (hB0 : 0 ≤ B) (hc : 0 ≤ c) (hC' : 0 ≤ C')
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1))
    (hBd : ∀ x, ‖duTV D x‖ ≤ B) (z : Q d)
    (hz : ∀ (p : E d) (n : ℝ≥0), |D.H z p n| ≤ C' * (‖p‖ ^ α + (n : ℝ) ^ (β - 1) + D.V z))
    (hV : 0 ≤ D.V z) (z' : Q d) : |hcBF D f m z z'| ≤ tailW D m C' B c z := by
  have hα := D.hα
  have hβ := D.hβ
  have hn : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ (β - 1) ≤ |m z| ^ (β - 1) := by
    refine Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ (by linarith)
    rw [Real.coe_toNNReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hn0 : 0 ≤ |m z| ^ (β - 1) := Real.rpow_nonneg (abs_nonneg _) _
  have hBα : 0 ≤ B ^ α := Real.rpow_nonneg hB0 _
  have hW0 : 0 ≤ tailW D m C' B c z := by
    unfold tailW
    exact add_nonneg (mul_nonneg hC' (by linarith)) (mul_nonneg hc (by linarith))
  by_cases h : z'.1 < T
  · simp [hcBF, h, hW0]
  · simp only [hcBF, h, ite_false]
    have h1 := hz (duTV D z'.2) (Real.toNNReal (m z))
    have h2 := hfc (Real.toNNReal (m z))
    have h3 : ‖duTV D z'.2‖ ^ α ≤ B ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) (hBd _) (by linarith)
    refine (abs_add_le _ _).trans ?_
    unfold tailW
    have h4 : C' * (‖duTV D z'.2‖ ^ α + ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ (β - 1) + D.V z) ≤
        C' * (B ^ α + |m z| ^ (β - 1) + D.V z) :=
      mul_le_mul_of_nonneg_left (by linarith) hC'
    have h5 : c * (((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ (β - 1) + 1) ≤ c * (|m z| ^ (β - 1) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith

theorem memLp_tailW (C' B c : ℝ) (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    MemLp (tailW D m C' B c) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have hmp : MemLp (fun z => ‖m z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    memLp_pow_of_memLp D.hβ hm
  have e : tailW D m C' B c = fun z => C' * (B ^ α + ‖m z‖ ^ (β - 1) + D.V z) +
      c * (‖m z‖ ^ (β - 1) + 1) := by
    funext z; simp [tailW, Real.norm_eq_abs]
  rw [e]
  exact (((memLp_const _).add hmp |>.add D.potential).const_mul C').add
    ((hmp.add (memLp_const 1)).const_mul c)

end Tail

section Tail2

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {f : ℝ≥0 → ℝ} {m : Q d → ℝ} {gυ : Q d → E d}
  {τυ : SignedMeasure (Q d)} {υ : Q d → ℝ}

/-- `K_n h^c(·; z)` is integrable for a.e. `z`. -/
theorem integrable_Kn_hcFunF (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T))
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) (n : ℕ) :
    ∀ᵐ z ∂cylinderMeasure d T, Integrable
      (fun v => Kn M P n v * hcFunF D f m gυ z (shiftPt d z v)) (volume : Measure (ℝ × E d)) := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  have hKi : Integrable (Kn M P n) volume := hK.integrable
  filter_upwards [hamiltonian_jensen_const D M P hT hbv hg n m] with z hz
  obtain ⟨hJi, -⟩ := hz
  have hlocE : LocallyIntegrable (periodicLift (EFun D f m gυ)) volume :=
    locallyIntegrable_extendTerminal hT hA (integrable_zero _ _ _)
  have hE := integrable_halfMollify_integrand hK.continuous hK.compact hlocE (cylinderSection d z)
  have hid : ∀ v : ℝ × E d, Kn M P n v * hcFunF D f m gυ z (shiftPt d z v) =
      (Kn M P n v * D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (m z)) +
        f (Real.toNNReal (m z)) * Kn M P n v) -
      periodicLift (EFun D f m gυ) (cylinderSection d z + v) * Kn M P n v := by
    intro v
    have e1 : periodicLift (EFun D f m gυ) (cylinderSection d z + v) =
        EFun D f m gυ (shiftPt d z v) := rfl
    rw [e1]; unfold hcFunF; ring
  have hAJ : Integrable (fun v => Kn M P n v *
      D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (m z)) +
        f (Real.toNNReal (m z)) * Kn M P n v) (volume : Measure (ℝ × E d)) :=
    hJi.add (hKi.const_mul (f (Real.toNNReal (m z))))
  exact (hAJ.sub hE).congr (Eventually.of_forall fun v => (hid v).symm)

/-- `K_n h^{c,B}(·; z)` is integrable for a.e. `z`. -/
theorem integrable_Kn_hcBF {c : ℝ} (hc : 0 ≤ c) (hf : Continuous f)
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1)) {k : ℝ × E d → ℝ}
    (hk : IsHalfKernel T k) :
    ∀ᵐ z ∂cylinderMeasure d T, Integrable
      (fun v => k v * hcBF D f m z (shiftPt d z v)) (volume : Measure (ℝ × E d)) := by
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  filter_upwards [hC', D.potential_one, D.continuous_HG] with z hz hV hcont
  have hG : Measurable (hcBF D f m z) := by
    have h1 : Measurable (fun z' : Q d => D.H z (duTV D z'.2) (Real.toNNReal (m z)) +
        f (Real.toNNReal (m z))) :=
      ((hcont.1.comp (continuous_id.prodMk continuous_const)).measurable.comp
        ((measurable_duTV D).comp measurable_snd)).add_const _
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const h1
  have hAE : AEStronglyMeasurable (fun v => hcBF D f m z (shiftPt d z v)) volume :=
    (aemeasurable_comp_shiftPt hG.aemeasurable z).aestronglyMeasurable
  refine (hk.integrable.mul_const (tailW D m C' B c z)).mono'
    (hk.continuous.aestronglyMeasurable.mul hAE) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk.nonneg v)]
  exact mul_le_mul_of_nonneg_left (abs_hcBF_le hB0 hc hC'0.le hfc hB z hz (by linarith) _)
    (hk.nonneg v)

/-- `I_n = I_n^A + Ĩ_n` a.e. -/
theorem IconvF_eq_add {c : ℝ} (hc : 0 ≤ c) (hf : Continuous f)
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1))
    (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hbv : HasAnisotropicBV T υ gυ τυ) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T))
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) (n : ℕ) :
    ∀ᵐ z ∂cylinderMeasure d T, IconvF D f m M P n gυ z =
      IconvAF D f m gυ M P n z + IconvBF D f m M P n z := by
  filter_upwards [integrable_Kn_hcFunF D M P hT hbv hg hA n,
    integrable_Kn_hcBF (D := D) (f := f) (m := m) hc hf hfc (isHalfKernel_Kn (T := T)
      (τυ := τυ) M P n)] with z h1 h2
  have e : ∀ v, Kn M P n v * hcAF D f m gυ z (shiftPt d z v) =
      Kn M P n v * hcFunF D f m gυ z (shiftPt d z v) -
        Kn M P n v * hcBF D f m z (shiftPt d z v) := by
    intro v
    rw [hcFunF_eq_add D f m gυ]; ring
  unfold IconvF IconvAF IconvBF
  simp_rw [e]
  rw [integral_sub h1 h2]; ring

/-- `Ĩ_n` is supported where `t > T - τ_n`, and bounded by `W` there. -/
theorem abs_IconvBF_le {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ n : ℝ≥0, |f n| ≤ c * ((n : ℝ) ^ (β - 1) + 1)) :
    ∃ C' B : ℝ, 0 ≤ C' ∧ 0 ≤ B ∧ ∀ (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ),
      ∀ᵐ z ∂cylinderMeasure d T, |IconvBF D f m M P n z| ≤
        {z : Q d | T - P.τ n ≤ z.1}.indicator (tailW D m C' B c) z := by
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  refine ⟨C', B, hC'0.le, hB0, fun M P n => ?_⟩
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  filter_upwards [hC', D.potential_one] with z hz hV
  by_cases hzS : z ∈ {z : Q d | T - P.τ n ≤ z.1}
  · rw [indicator_of_mem hzS]
    have hw0 : 0 ≤ tailW D m C' B c z := (abs_nonneg _).trans
      (abs_hcBF_le hB0 hc hC'0.le hfc hB z hz (by linarith) (z.1, z.2))
    unfold IconvBF
    calc |∫ v, Kn M P n v * hcBF D f m z (shiftPt d z v)| =
        ‖∫ v, Kn M P n v * hcBF D f m z (shiftPt d z v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ v, Kn M P n v * tailW D m C' B c z := by
        refine norm_integral_le_of_norm_le (hK.integrable.mul_const _) ?_
        refine Eventually.of_forall fun v => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg v)]
        exact mul_le_mul_of_nonneg_left
          (abs_hcBF_le hB0 hc hC'0.le hfc hB z hz (by linarith) _) (hK.nonneg v)
      _ = tailW D m C' B c z := by rw [integral_mul_const, hK.integral_one, one_mul]
  · rw [indicator_of_notMem hzS]
    have : IconvBF D f m M P n z = 0 := by
      unfold IconvBF
      refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
      by_cases hkv : Kn M P n v = 0
      · simp [hkv]
      · obtain ⟨⟨hv0, hvτ⟩, -⟩ := halfKernel_eq_zero M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n) hkv
        have hlt : (shiftPt d z v).1 < T := by
          simp only [shiftPt]
          have : z.1 < T - P.τ n := not_le.1 hzS
          linarith
        simp [hcBF, hlt]
    rw [this, abs_zero]

end Tail2

end

end Papers.GomesUcer2026
