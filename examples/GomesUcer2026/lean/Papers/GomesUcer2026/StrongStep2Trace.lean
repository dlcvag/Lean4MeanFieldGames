/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Grad

/-!
# Step 2: `υ_n(0,·) → υ(0,·)` in `L¹(𝕋ᵈ)`

Gomes and Üçer, Proposition `lem:trace-approx`, second half (`main.tex` 2314-2337,
`upsilon-trace-limit-aux`). With `K = K_{ξ_n,τ_n}` and `y = [x]`,

`υ_n(0,x) - υ(0,x) = (υ_{ξ_n,τ_n}(0,x) - ζ̄_{ξ_n} * υ(0,·))`
`  + (ζ̄_{ξ_n} * υ(0,·) - υ(0,x)) + (u_T(x) - ζ̄_{ξ_n} * u_T(x))`;

the first term is at most `‖ζ̄‖_∞ ξ_n` (`halfMollify_halfKernel_trace_bound` and
`integral_trace_comparison`, with `|υ_t|((0,τ_n)×𝕋) < ξ_n^{d+1}`), the second tends to `0` in `L¹`
(`tendsto_torusMollify_L1`), the third uniformly (`abs_torusMollify_sub_le`).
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

section Trace

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d}
  {τυ : SignedMeasure (Q d)} {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- The value of `υ_n` at time `0`, as `υ_{ξ,τ}(0,y) + u_T(y) - ζ̄_ξ * u_T(y)`. -/
theorem upsilonTest_zero (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) (x : UnitAddTorus (Fin d)) :
    (upsilonTest D M P hT hυ n).toCylinder (0, x) =
      halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (extendTerminal T υ (terminalValue D))
          (0, torusSection d x) +
        (D.uT (T, torusSection d x) -
          torusMollify M.ζx (P.ξ n) (terminalValue D) (torusSection d x)) := by
  have hterm := halfMollify_halfKernel_terminal (ζx := M.ζx) (ξ := P.ξ n)
    (f := extendTerminal T υ (terminalValue D)) M.supp_t M.int_t (P.τ_pos n) (terminalValue D)
    (fun q hq => extendTerminal_of_ge hT hq.le) (torusSection d x)
  simp only [C1PeriodicTest.toCylinder, Function.comp, cylinderSection, upsilonTest,
    correctedTest_apply]
  rw [hterm]
  ring

/-- **The first term** `|υ_{ξ_n,τ_n}(0,x) - ζ̄_{ξ_n} * υ(0,·)(x)| ≤ ‖ζ̄‖_∞ ξ_n` (`main.tex`
2336-2371
with `xi-tau-choice`). -/
theorem abs_halfMollify_zero_sub_le (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) {Mx : ℝ} (hMx : ∀ y, M.ζx y ≤ Mx) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    |halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (extendTerminal T υ (terminalValue D))
        (0, y) - torusMollify M.ζx (P.ξ n) aυ y| ≤ Mx * P.ξ n := by
  have hξ := P.ξ_pos n
  have hMx0 : 0 ≤ Mx := (M.nonneg_x 0).trans (hMx 0)
  have h1 := halfMollify_halfKernel_trace_bound hυ.bv hυ.traces M.smooth_t M.smooth_x M.supp_t
    M.supp_x M.nonneg_t M.nonneg_x M.cs_t M.int_t hMx (P.τ_pos n) (P.τ_le n) hξ (P.ξ_lt n) y
    (f := extendTerminal T υ (terminalValue D)) (fun q hq0 hqT => extendTerminal_of_mem hq0 hqT)
  rw [integral_trace_comparison hυ.traces.2.2.1 M.smooth_t M.smooth_x M.supp_t M.supp_x M.int_t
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

/-- **The third term** `u_T - ζ̄_ξ * u_T → 0` uniformly. -/
theorem uniform_terminal_sub (M : Mollifiers d) (P : Step2Params d T τυ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : EuclideanSpace ℝ (Fin d),
      |D.uT (T, y) - torusMollify M.ζx (P.ξ n) (terminalValue D) y| ≤ ε := by
  have hper : ∀ (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
      D.uT.toFun (T, x + PeriodicYoung.shift n) = D.uT.toFun (T, x) := fun n x => by
    simpa [PeriodicYoung.shift] using D.uT.periodic T n x
  have huc : UniformContinuous (fun y : EuclideanSpace ℝ (Fin d) => D.uT (T, y)) :=
    uniformContinuous_of_periodic
      (D.uT.contDiff.continuous.comp (continuous_const.prodMk continuous_id)) hper
  obtain ⟨δ, hδ, h⟩ := abs_torusMollify_sub_le (a := terminalValue D)
    (g := fun y => D.uT (T, y)) huc (terminalValue_lift D) M.smooth_x.continuous M.supp_x
    M.nonneg_x M.int_x hε
  filter_upwards [P.ξ_tendsto.eventually (gt_mem_nhds hδ)] with n hn y
  rw [abs_sub_comm]
  exact h (P.ξ n) (P.ξ_pos n) hn y

/-- **`υ_n(0,·) → υ(0,·)` in `L¹(𝕋ᵈ)`** (Proposition `lem:trace-approx`,
`upsilon-trace-limit-aux`, `main.tex` 2314-2337). -/
theorem tendsto_trace_upsilonTest (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Tendsto (fun n => ∫ x, |(upsilonTest D M P hT hυ.bv.2.1 n).toCylinder (0, x) - aυ x|
      ∂torusMeasure d) atTop (𝓝 0) := by
  obtain ⟨Mx, hMx⟩ := M.bdd_x
  have hMx0 : 0 ≤ Mx := (M.nonneg_x 0).trans (hMx 0)
  have haυ : Integrable aυ (torusMeasure d) := hυ.traces.2.2.1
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
  -- the bound for fixed `n` and `ε`
  have hbound : ∀ n (ε : ℝ), (∀ y : EuclideanSpace ℝ (Fin d),
      |D.uT (T, y) - torusMollify M.ζx (P.ξ n) (terminalValue D) y| ≤ ε) →
      ∫ x, |(upsilonTest D M P hT hυ.bv.2.1 n).toCylinder (0, x) - aυ x| ∂torusMeasure d ≤
        (Mx * P.ξ n + ε) + L n := by
    intro n ε hε
    have hpt : ∀ x, |(upsilonTest D M P hT hυ.bv.2.1 n).toCylinder (0, x) - aυ x| ≤
        (Mx * P.ξ n + ε) + |torusMollify M.ζx (P.ξ n) aυ (torusSection d x) - aυ x| := by
      intro x
      rw [upsilonTest_zero D M P hT hυ.bv.2.1 n x]
      have e1 := abs_halfMollify_zero_sub_le D M P hT hυ hMx n (torusSection d x)
      have e3 := hε (torusSection d x)
      set h0 := halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
        (extendTerminal T υ (terminalValue D)) (0, torusSection d x)
      set tm := torusMollify M.ζx (P.ξ n) aυ (torusSection d x)
      set r3 := D.uT (T, torusSection d x) -
        torusMollify M.ζx (P.ξ n) (terminalValue D) (torusSection d x)
      have : h0 + r3 - aυ x = (h0 - tm) + (tm - aυ x) + r3 := by ring
      calc |h0 + r3 - aυ x| = |(h0 - tm) + (tm - aυ x) + r3| := by rw [this]
        _ ≤ |h0 - tm| + |tm - aυ x| + |r3| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_add_le _ _
        _ ≤ (Mx * P.ξ n + ε) + |tm - aυ x| := by linarith
    have hrhs : Integrable (fun x => (Mx * P.ξ n + ε) +
        |torusMollify M.ζx (P.ξ n) aυ (torusSection d x) - aυ x|) (torusMeasure d) :=
      (integrable_const _).add (hLint n)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hrhs
      (Eventually.of_forall hpt)).trans ?_
    rw [integral_add (integrable_const _) (hLint n), integral_const]
    simp [hL]
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (integral_nonneg fun x => abs_nonneg _), fun a ha => ?_⟩
  have h3 : 0 < a / 3 := by linarith
  have hξ0 : Tendsto (fun n => Mx * P.ξ n) atTop (𝓝 0) := by
    simpa using P.ξ_tendsto.const_mul Mx
  filter_upwards [uniform_terminal_sub D M P (a / 3) h3,
    hξ0.eventually (gt_mem_nhds h3), hLlim.eventually (gt_mem_nhds h3)] with n h1 h2 h4
  have := hbound n (a / 3) h1
  linarith

end Trace

end

end Papers.GomesUcer2026
