/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Jensen

/-!
# Step 2: the pointwise bound `eq:upsilon_n.hjb.bounded.by.two-terms`

Gomes and Üçer, proof of `lem:hjb-limsup` (`main.tex` 2420-2430). With
`h = -υ_t^{ac} + H(·, Dυ + ℓ, μ)` on `(0,T)` (extended by `0`) and

`h^c(z'; z) = H(z, Dυ(z') + Du_T(x) - Du_T(x'), μ(z)) - H(z', Dυ(z') + ℓ(z'), μ(z'))` for `t' < T`,
`h^c(z'; z) = H(z, Du_T(x), μ(z))` for `t' ≥ T`,

we have for a.e. `z ∈ Q`
`-(υ_n)_t(z) + H(z, Dυ_n(z), μ(z)) ≤ (K_n * h)(z) + I_n(z)`, `I_n(z) = ∫ h^c(z + v; z) K_n(v) dv`.

* `hExt`, `hcFun`, `Iconv`: the functions `h` (extended), `h^c` and `I_n`;
* `ext_add_jensen_eq`: the algebra (adding and subtracting `H(z', Dυ + ℓ, μ)`);
* `pointwise_hjb_bound`: the inequality, with the integrability of `K_n h^c(·; z)`.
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

section Pointwise

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- `h` of `main.tex` 2405-2412, extended by `0` for `t > T` (and `t ≤ 0`). -/
def hExt (τυ : SignedMeasure (Q d)) (ℓ gυ : Q d → E d) (μt : Q d → ℝ) : Q d → ℝ :=
  extendTerminal T (hjbH D τυ ℓ gυ μt) (fun _ => 0)

/-- `h^c(z'; z)` of `main.tex` 2418. -/
def hcFun (ℓ gυ : Q d → E d) (μt : Q d → ℝ) (z z' : Q d) : ℝ :=
  if z'.1 < T then
    D.H z (gυ z' + duTV D z.2 - duTV D z'.2) (Real.toNNReal (μt z)) -
      D.H z' (gυ z' + ℓ z') (Real.toNNReal (μt z'))
  else D.H z (duTV D z.2) (Real.toNNReal (μt z))

/-- `I_n(z) = ∫ h^c(z + v; z) K_n(v) dv` (`main.tex` 2468). -/
def Iconv {τυ : SignedMeasure (Q d)} (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ)
    (ℓ gυ : Q d → E d) (μt : Q d → ℝ) (z : Q d) : ℝ :=
  ∫ v, Kn M P n v * hcFun D ℓ gυ μt z (shiftPt d z v)

variable {m : Q d → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- Adding and subtracting `H(z', Dυ + ℓ, μ)` (`main.tex` 2420-2424): at a point `z' = z + v`
with `t' > 0`. -/
theorem ext_add_jensen_eq (hT : 0 < T) (ℓ : Q d → E d) (μt : Q d → ℝ) (z w : Q d)
    (hw : 0 < w.1) :
    extendTerminal T (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0) w +
      D.H z (gradExtV D gυ w + duTV D z.2 - duTV D w.2) (Real.toNNReal (μt z)) =
    hExt D τυ ℓ gυ μt w + hcFun D ℓ gυ μt z w := by
  by_cases h3 : w.1 < T
  · have e1 : gradExtV D gυ w = gυ w := by
      ext i
      simp [gradExtV, gradExt, extendTerminal_of_mem hw h3]
    rw [e1, hExt, extendTerminal_of_mem hw h3, extendTerminal_of_mem hw h3]
    simp only [hcFun, h3, if_true, hjbH]
    ring
  · have e1 : gradExtV D gυ w = duTV D w.2 := by
      ext i
      simp [gradExtV, gradExt, duTV, extendTerminal_of_ge hT (not_lt.1 h3)]
    rw [e1, hExt, extendTerminal_of_ge hT (not_lt.1 h3), extendTerminal_of_ge hT (not_lt.1 h3)]
    simp only [hcFun, h3, if_false]
    have : duTV D w.2 + duTV D z.2 - duTV D w.2 = duTV D z.2 := by abel
    rw [this]

/-- **`eq:upsilon_n.hjb.bounded.by.two-terms`** (`main.tex` 2420-2430): for a.e. `z`, the function
`v ↦ K_n(v) h^c(z + v; z)` is integrable and
`-(υ_n)_t(z) + H(z, Dυ_n(z), μ(z)) ≤ (K_n * h)(z) + I_n(z)`. -/
theorem pointwise_hjb_bound (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (n : ℕ) (ℓ : Q d → E d) (μt : Q d → ℝ)
    (hh : Integrable (hjbH D τυ ℓ gυ μt) (cylinderMeasure d T)) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Integrable (fun v => Kn M P n v * hcFun D ℓ gυ μt z (shiftPt d z v))
        (volume : Measure (ℝ × E d)) ∧
      -(upsilonTest D M P hT hυ.bv.2.1 n).timeDeriv z +
          D.H z (testGradient (upsilonTest D M P hT hυ.bv.2.1 n) z) (Real.toNNReal (μt z)) ≤
        halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z) +
          Iconv D M P n ℓ gυ μt z := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht, hamiltonian_jensen D M P hT hυ n μt] with z hz ⟨hJi, hJ⟩
  have hTd := neg_timeDeriv_upsilonTest_le D M P hT hυ n z hz.1
  have hlocA : LocallyIntegrable (periodicLift (extendTerminal T
      (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0))) volume :=
    locallyIntegrable_extendTerminal hT (τυ.integrable_rnDeriv _).neg (integrable_zero _ _ _)
  have hlocB : LocallyIntegrable (periodicLift (hExt D τυ ℓ gυ μt)) volume :=
    locallyIntegrable_extendTerminal hT hh (integrable_zero _ _ _)
  have hA := integrable_halfMollify_integrand hK.continuous hK.compact hlocA (cylinderSection d z)
  have hB := integrable_halfMollify_integrand hK.continuous hK.compact hlocB (cylinderSection d z)
  have hid : ∀ v : ℝ × E d,
      Kn M P n v * hcFun D ℓ gυ μt z (shiftPt d z v) =
        (periodicLift (extendTerminal T (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z))
          (fun _ => 0)) (cylinderSection d z + v) * Kn M P n v +
          Kn M P n v * D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z))) -
        periodicLift (hExt D τυ ℓ gυ μt) (cylinderSection d z + v) * Kn M P n v := by
    intro v
    by_cases hv : Kn M P n v = 0
    · simp [hv]
    · have hv1 := (hK.supp_time v hv).1
      have hw : 0 < (shiftPt d z v).1 := by
        simp only [shiftPt]
        linarith [hz.1]
      have key := ext_add_jensen_eq D hT (τυ := τυ) (gυ := gυ) ℓ μt z (shiftPt d z v) hw
      have e1 : ∀ f : Q d → ℝ, periodicLift f (cylinderSection d z + v) = f (shiftPt d z v) :=
        fun f => rfl
      rw [e1, e1]
      have e2 : jensenPt D gυ z v = gradExtV D gυ (shiftPt d z v) + duTV D z.2 -
          duTV D (shiftPt d z v).2 := rfl
      rw [e2]
      linear_combination (-(Kn M P n v)) * key
  have hAJ : Integrable (fun v => periodicLift (extendTerminal T
      (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0)) (cylinderSection d z + v) *
        Kn M P n v + Kn M P n v * D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z)))
      (volume : Measure (ℝ × E d)) := hA.add hJi
  have hcInt : Integrable (fun v => Kn M P n v * hcFun D ℓ gυ μt z (shiftPt d z v))
      (volume : Measure (ℝ × E d)) := by
    have := hAJ.sub hB
    exact this.congr (Eventually.of_forall fun v => (hid v).symm)
  refine ⟨hcInt, ?_⟩
  have hI : Iconv D M P n ℓ gυ μt z = (∫ v, periodicLift (extendTerminal T
      (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0)) (cylinderSection d z + v) *
        Kn M P n v) + (∫ v, Kn M P n v * D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z))) -
      ∫ v, periodicLift (hExt D τυ ℓ gυ μt) (cylinderSection d z + v) * Kn M P n v := by
    unfold Iconv
    simp_rw [hid]
    rw [integral_sub hAJ hB, integral_add hA hJi]
  rw [hI]
  have e : halfMollify (Kn M P n) (hExt D τυ ℓ gυ μt) (cylinderSection d z) =
      ∫ v, periodicLift (hExt D τυ ℓ gυ μt) (cylinderSection d z + v) * Kn M P n v := rfl
  have e2 : halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (extendTerminal T
      (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0)) (cylinderSection d z) =
      ∫ v, periodicLift (extendTerminal T
      (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0)) (cylinderSection d z + v) *
        Kn M P n v := rfl
  rw [e2] at hTd
  rw [e]
  linarith

end Pointwise

end

end Papers.GomesUcer2026
