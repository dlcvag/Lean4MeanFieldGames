/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessJensen
import Papers.GomesUcer2026.StrongStep2Pointwise

/-!
# The pointwise bound for the no-shift case

Gomes and Üçer, proof of `prop:hjb-limsup-no-shift` (`main.tex` 3478-3527): with a fixed `f`
(Lemma `lem:highest-order-m.separated`), `h = -υ_t^{ac} + H(·, Dυ, m) + f(m)` on `(0,T)`,
extended by `0`, and `h^c(z'; z) = H(z, Dυ*(z'), m(z)) + f(m(z)) - [H(z', Dυ(z'), m(z')) +
f(m(z'))]_{t'<T}`, we have for a.e. `z`
`-(υ_n)_t(z) + H(z, Dυ_n(z), m(z)) ≤ (K_n * h)(z) + I_n(z) - f(m(z))`, `I_n = K_n * h^c`
(`upsilon_n.hjb.bounded.by.two-terms-new`), where `υ_n = constTest` (constant terminal correction).

* `StrictTest`: the hypotheses on `υ` of the proposition (new definition), and
  `StrictTest.toAdmissible`: it is `AdmissibleBV` with `m = 0` (the shift condition is trivial);
* `hFun`, `hcFunF`, `IconvF`: `h`, `h^c`, `I_n`;
* `pointwise_hjb_bound_F`: the inequality, with the integrability of `K_n h^c(·; z)`.

Difference from `StrongStep2Pointwise.pointwise_hjb_bound`: no `ℓ`, no `Du_T(x) - Du_T(x')`
correction in the momentum (`Dυ_n = K_n * Dυ*` exactly), the term `f`, and `μt = m` unbounded.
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

/-- The hypotheses on the test value `υ` in `prop:hjb-limsup-no-shift`
(`Dupsilon.Lalpha`, `upsilon.jumps.forward`, `upsilon-HJB-upper:stricter`), with the derivative
data `gυ = Dυ`, `τυ = υ_t`, `aυ = υ(0)`, `bυ = υ(T)` and `bυ ≤ u_T`. -/
structure StrictTest (υ : Q d → ℝ) (gυ : Q d → E d) (τυ : SignedMeasure (Q d))
    (aυ bυ : UnitAddTorus (Fin d) → ℝ) : Prop where
  bv : HasAnisotropicBV T υ gυ τυ
  traces : HasTimeTraces T υ aυ bυ
  grad_memLp : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)
  sing_nonneg : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τυ.singularPart (cylinderMeasure d T) A
  terminal_le : ∀ᵐ x ∂torusMeasure d, bυ x ≤ terminalValue D x
  hjb_upper0 : MemLp (fun z => max (-(τυ.rnDeriv (cylinderMeasure d T) z) + D.H z (gυ z) 0) 0)
    (ENNReal.ofReal (bp β)) (cylinderMeasure d T)

variable {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- A `StrictTest` is an `AdmissibleBV` value for the density `0` (the shift condition is trivial)
with the slack `ℓ = 0`. -/
theorem StrictTest.toAdmissible (h : StrictTest D υ gυ τυ aυ bυ) :
    AdmissibleBV D (fun _ => (0 : ℝ)) υ gυ τυ aυ bυ where
  bv := h.bv
  traces := h.traces
  grad_memLp := h.grad_memLp
  sing_nonneg := h.sing_nonneg
  terminal_le := h.terminal_le
  hjb_upper := ⟨fun _ => 0, memLp_const _, by simpa using h.hjb_upper0⟩
  shift := ⟨0, le_rfl, fun s _ y => ⟨by simp, by simp⟩⟩

variable (f : ℝ≥0 → ℝ) (m : Q d → ℝ)

/-- `-υ_t^{ac}` extended by `0` outside `(0,T)`. -/
def eFun (_ : Data d T α β b g) (τυ : SignedMeasure (Q d)) : Q d → ℝ :=
  extendTerminal T (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z)) (fun _ => 0)

/-- `H(·, Dυ, m) + f(m)` extended by `0` outside `(0,T)`. -/
def EFun (gυ : Q d → E d) : Q d → ℝ :=
  extendTerminal T (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
    (fun _ => 0)

/-- `h` of `main.tex` 3530-3534, extended by `0` for `t > T`. -/
def hFun (τυ : SignedMeasure (Q d)) (gυ : Q d → E d) : Q d → ℝ :=
  extendTerminal T (fun z => -(τυ.rnDeriv (cylinderMeasure d T) z) +
    D.H z (gυ z) (Real.toNNReal (m z)) + f (Real.toNNReal (m z))) (fun _ => 0)

/-- `h^c(z'; z)` of `main.tex` 3536-3545, written with the extended gradient `Dυ*`
(`Du_T(x')` for `t' ≥ T`) and the extension `E` of `H(·, Dυ, m) + f(m)` by `0`. -/
def hcFunF (gυ : Q d → E d) (z z' : Q d) : ℝ :=
  D.H z (gradExtV D gυ z') (Real.toNNReal (m z)) + f (Real.toNNReal (m z)) - EFun D f m gυ z'

/-- `I_n(z) = ∫ K_n(v) h^c(z + v; z) dv`. -/
def IconvF (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) (gυ : Q d → E d) (z : Q d) : ℝ :=
  ∫ v, Kn M P n v * hcFunF D f m gυ z (shiftPt d z v)

theorem hFun_eq (τυ : SignedMeasure (Q d)) (gυ : Q d → E d) (w : Q d) :
    hFun D f m τυ gυ w = eFun D τυ w + EFun D f m gυ w := by
  unfold hFun eFun EFun extendTerminal
  split_ifs <;> simp [add_assoc]

/-- **`eq:upsilon_n.hjb.bounded.by.two-terms-new`** (`main.tex` 3548-3560): for a.e. `z`, the
function `v ↦ K_n(v) h^c(z + v; z)` is integrable and
`-(υ_n)_t(z) + H(z, Dυ_n(z), m(z)) ≤ (K_n * h)(z) + I_n(z) - f(m(z))`. Here
`hA` says `H(·, Dυ, m) + f(m) ∈ L¹`, equivalent to `h ∈ L¹`. -/
theorem pointwise_hjb_bound_F (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : StrictTest D υ gυ τυ aυ bυ) (n : ℕ)
    (hA : Integrable (fun w => D.H w (gυ w) (Real.toNNReal (m w)) + f (Real.toNNReal (m w)))
      (cylinderMeasure d T)) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Integrable (fun v => Kn M P n v * hcFunF D f m gυ z (shiftPt d z v))
        (volume : Measure (ℝ × E d)) ∧
      -(constTest D M P hT hυ.bv.2.1 n).timeDeriv z +
          D.H z (testGradient (constTest D M P hT hυ.bv.2.1 n) z) (Real.toNNReal (m z)) ≤
        halfMollify (Kn M P n) (hFun D f m τυ gυ) (cylinderSection d z) +
          IconvF D f m M P n gυ z - f (Real.toNNReal (m z)) := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht, hamiltonian_jensen_const D M P hT hυ.bv hυ.grad_memLp n m] with z hz ⟨hJi, hJ⟩
  have hTd := neg_timeDeriv_constTest_le D M P hT hυ.toAdmissible n z hz.1
  have hrn : Integrable (fun w => -(τυ.rnDeriv (cylinderMeasure d T) w)) (cylinderMeasure d T) :=
    (τυ.integrable_rnDeriv _).neg
  have hlocE : LocallyIntegrable (periodicLift (EFun D f m gυ)) volume :=
    locallyIntegrable_extendTerminal hT hA (integrable_zero _ _ _)
  have hloce : LocallyIntegrable (periodicLift (eFun D τυ)) volume :=
    locallyIntegrable_extendTerminal hT hrn (integrable_zero _ _ _)
  have hlocF : LocallyIntegrable (periodicLift (hFun D f m τυ gυ)) volume :=
    locallyIntegrable_extendTerminal hT (hrn.add hA |>.congr (Eventually.of_forall fun w => by
      simp [add_assoc])) (integrable_zero _ _ _)
  have hE := integrable_halfMollify_integrand hK.continuous hK.compact hlocE (cylinderSection d z)
  have he := integrable_halfMollify_integrand hK.continuous hK.compact hloce (cylinderSection d z)
  have hF := integrable_halfMollify_integrand hK.continuous hK.compact hlocF (cylinderSection d z)
  have hKi : Integrable (Kn M P n) volume := hK.integrable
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
  have hint : Integrable (fun v => Kn M P n v * hcFunF D f m gυ z (shiftPt d z v))
      (volume : Measure (ℝ × E d)) := by
    have := hAJ.sub hE
    exact this.congr (Eventually.of_forall fun v => (hid v).symm)
  refine ⟨hint, ?_⟩
  have hI : IconvF D f m M P n gυ z = (∫ v, Kn M P n v *
      D.H z (gradExtV D gυ (shiftPt d z v)) (Real.toNNReal (m z))) + f (Real.toNNReal (m z)) -
      ∫ v, periodicLift (EFun D f m gυ) (cylinderSection d z + v) * Kn M P n v := by
    unfold IconvF
    simp_rw [hid]
    rw [integral_sub hAJ hE, integral_add hJi (hKi.const_mul _),
      integral_const_mul, hK.integral_one, mul_one]
  have hsum : halfMollify (Kn M P n) (hFun D f m τυ gυ) (cylinderSection d z) =
      halfMollify (Kn M P n) (eFun D τυ) (cylinderSection d z) +
      halfMollify (Kn M P n) (EFun D f m gυ) (cylinderSection d z) := by
    unfold halfMollify
    rw [← integral_add he hE]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [periodicLift, hFun_eq]
    ring
  have hTd' : -(constTest D M P hT hυ.bv.2.1 n).timeDeriv z ≤
      halfMollify (Kn M P n) (eFun D τυ) (cylinderSection d z) := hTd
  have hEe : halfMollify (Kn M P n) (EFun D f m gυ) (cylinderSection d z) =
      ∫ v, periodicLift (EFun D f m gυ) (cylinderSection d z + v) * Kn M P n v := rfl
  rw [hI, hsum, hEe] at *
  linarith

end Pointwise

end

end Papers.GomesUcer2026
