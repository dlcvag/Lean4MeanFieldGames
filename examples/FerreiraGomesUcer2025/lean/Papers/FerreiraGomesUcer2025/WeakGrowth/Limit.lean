/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Monotone.EventuallyConstantRegularization
import MFG.Weak.PowerGrowthAprioriSplit
import Papers.FerreiraGomesUcer2025.SimplePower.Apriori
import Papers.FerreiraGomesUcer2025.WeakGrowth.Monotone
import Papers.FerreiraGomesUcer2025.WeakGrowth.Bounds
import Papers.FerreiraGomesUcer2025.WeakGrowth.Tests

/-! # The limit passage and the weak power-growth theorem

This file proves `thm:main-weak.power.growth` of Ferreira, Gomes and Üçer (paper, lines 327–336),
following the paper's proof (lines 1838–1854 and 1945–1986).

1. **Regularized solutions** (`thm:strongAepsi.delta`, lines 1838–1854). For
   `ε_n = 1/(n+1)` (`regParam`), the regularized Hamiltonian `H^{ε_n}` satisfies the hypotheses
   of the simple-power theorem (`regMon`, `regPow`), so the package's simple-power layer gives
   `w_n ∈ K` solving the variational inequality for `A_{ε_n} + ε_n J`, where `J` is the
   value-function regularizer (`exists_regularized_solutions`). One `ε` drives both
   regularizations, as in the paper (the owner's decision 3 of `docs/FGU_T3_ROADMAP.md`).
2. **Uniform bound** (`thm:apriori-weak.power.growth`, lines 1881–1899). Only the zero-momentum
   and lower bounds of `H^ε` enter the estimate, and their constant does not depend on
   `0 < ε ≤ 1`, so `‖w_n‖ ≤ C₀` for every `n` (`exists_uniform_bound`), by the library's
   `MFG.Weak.PowerGrowth.uniform_estimates_split`.
3. **Minty form** (line 1951): by monotonicity, `0 ≤ (A_{ε_n} + ε_n J) v (v − w_n)` for every
   `v ∈ K` (`minty_regularized`).
4. **Extraction** (line 1955): `X` is reflexive, so a subsequence converges weakly to some
   `w ∈ K`.
5. **Eventual equality at a test** (lines 1963–1967). A weak test pair `(μ, υ)` is an element
   `v ∈ K` along which `D_pH` is essentially bounded, so `H^{ε_n} = H` and `D_pH^{ε_n} = D_pH`
   at `(Dυ, μ)` for all large `n` (`WeakGrowth.Tests`). Hence the dual elements
   `A_{ε_n} v` are equal for all large `n` (`regOp_eq_of_stable`), and the library's
   `AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq` passes to the limit:
   `0 ≤ A_{ε_{n₀}} v (v − w)`, the regularizer term vanishing.
6. **The weak integrand** (lines 1968–1986). By the integral formula of `A` and the
   stabilization, `A_{ε_{n₀}} v (v − w)` is the integral of the challenge's weak integrand at
   `m = densityRep w`, `u = valueRep w`, `Du = gradientRep w`, which is therefore integrable
   (from the integrability of `A`'s integrand for `H^{ε_{n₀}}`, since `D_pH` itself is not
   assumed measurable) and has a nonnegative integral (`isWeakSolution_of_limit`).
7. `solutionRegularity_representatives` gives the regularity conjunct.

The spaces `X (regPow n)` are the same type for every `n`, since `regPow n` has the exponents
`α`, `β` of (A4); the file works in `X (regPow 0)` throughout.

## Main declarations

* `exists_weakSolution_representatives`: the limit pair and its representatives.
* `StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper`: the
  challenge target.
-/

open MeasureTheory Filter Set Topology

open scoped ENNReal

open StationaryMFGChallenge StationaryMFGChallenge.Periodic StationaryMFGChallenge.Hamiltonian
  StationaryMFGChallenge.Solutions.Weak AnalysisBase.Domains

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-! ## The regularization parameters -/

/-- The paper's sequence of regularization parameters, `ε_n = 1/(n+1)`. -/
noncomputable def regParam (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem regParam_pos (n : ℕ) : 0 < regParam n := by
  unfold regParam
  positivity

theorem regParam_le_one (n : ℕ) : regParam n ≤ 1 := by
  unfold regParam
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_regParam : Tendsto regParam atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

section Regularized

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- `HypothesisMonotone` for the regularized pair `(H^{ε_n}, D_pH^{ε_n})`. -/
theorem regMon (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH)
    (n : ℕ) :
    HypothesisMonotone (regHamiltonian H hweak.α (regParam n))
      (regFlux H DpH hweak.α (regParam n)) :=
  hypothesisMonotone_regHamiltonian hmon hweak (regParam_pos n)

/-- `HypothesisPowerGrowth` for the regularized pair `(H^{ε_n}, D_pH^{ε_n})`, with the exponents of
(A4) and the constant `C_{ε_n}`. -/
noncomputable def regPow (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH)
    (n : ℕ) :
    HypothesisPowerGrowth (regHamiltonian H hweak.α (regParam n))
      (regFlux H DpH hweak.α (regParam n)) :=
  hypothesisPowerGrowth_regHamiltonian hmon hweak (regParam_pos n) (regParam_le_one n)

/-- The operator `A_{ε_n}` of the regularized Hamiltonian, on the fixed space `X (regPow 0)`. -/
noncomputable def regOp (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH)
    {V : Field d} (hV : MemLpPer (ENNReal.ofReal (betaBar' hweak.β)) V) (n : ℕ) :
    SimplePower.X (regPow hmon hweak 0) → StrongDual ℝ (SimplePower.X (regPow hmon hweak 0)) :=
  SimplePower.A (regMon hmon hweak n) (regPow hmon hweak n) hV

/-- The value-function regularizer on the fixed space `X (regPow 0)`. -/
noncomputable def regJ (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH) :
    SimplePower.X (regPow hmon hweak 0) → StrongDual ℝ (SimplePower.X (regPow hmon hweak 0)) :=
  SimplePower.valueRegularizer (regPow hmon hweak 0)

variable (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH)
  {V : Field d} (hV : MemLpPer (ENNReal.ofReal (betaBar' hweak.β)) V)

/-- The regularized operator of `H^{ε_n}` is `A_{ε_n} + ε_n J` on the fixed space. -/
theorem regularizedOperator_eq (n : ℕ) :
    (SimplePower.regularizedOperator (regMon hmon hweak n) (regPow hmon hweak n) hV
      (regParam n) :
      SimplePower.X (regPow hmon hweak 0) → StrongDual ℝ (SimplePower.X (regPow hmon hweak 0))) =
      regOp hmon hweak hV n + regParam n • regJ hmon hweak :=
  rfl

/-- Step 1, `thm:strongAepsi.delta` (paper, lines 1838–1854): for every `n` a solution
`w_n ∈ K` of the variational inequality for `A_{ε_n} + ε_n J`. -/
theorem exists_regularized_solutions :
    ∃ w : ℕ → SimplePower.X (regPow hmon hweak 0), ∀ n,
      w n ∈ SimplePower.K (regPow hmon hweak 0) ∧
        ∀ v ∈ SimplePower.K (regPow hmon hweak 0),
          0 ≤ (regOp hmon hweak hV n + regParam n • regJ hmon hweak) (w n) (v - w n) := by
  have h : ∀ n, ∃ w : SimplePower.X (regPow hmon hweak 0),
      w ∈ SimplePower.K (regPow hmon hweak 0) ∧
        ∀ v ∈ SimplePower.K (regPow hmon hweak 0),
          0 ≤ (regOp hmon hweak hV n + regParam n • regJ hmon hweak) w (v - w) := fun n =>
    SimplePower.exists_regularized_vi (regMon hmon hweak n) (regPow hmon hweak n) hV
      (regParam_pos n)
  choose w hw using h
  exact ⟨w, hw⟩

/-- Step 2, `thm:apriori-weak.power.growth` (paper, lines 1881–1899): solutions of the regularized
variational inequalities are bounded uniformly in `n`. The zero-momentum and lower bounds of
`H^{ε_n}` hold with the constant `uniformConst`, independent of `n`, which is all the estimate
reads. -/
theorem exists_uniform_bound :
    ∃ C₀ : ℝ, ∀ (n : ℕ) (w : SimplePower.X (regPow hmon hweak 0)),
      w ∈ SimplePower.K (regPow hmon hweak 0) →
      (∀ v ∈ SimplePower.K (regPow hmon hweak 0),
        0 ≤ (regOp hmon hweak hV n + regParam n • regJ hmon hweak) w (v - w)) →
      ‖w‖ ≤ C₀ := by
  obtain ⟨C₀, -, hC₀⟩ := MFG.Weak.PowerGrowth.uniform_estimates_split d
    (uniformConst_pos hweak.hC) hweak.hα hweak.hβ
    (lpNorm_nonneg : 0 ≤ lpNorm V (ENNReal.ofReal (betaBar' hweak.β)) (cubeMeasure d))
  refine ⟨C₀, fun n w hw hvi => ?_⟩
  have hb : MFG.Weak.PowerGrowth.CoercivityBounds (regHamiltonian H hweak.α (regParam n))
      (uniformConst hweak.C hweak.α) hweak.α hweak.β :=
    ⟨regHamiltonian_zero_momentum_upper hmon hweak (regParam_pos n),
      regHamiltonian_lower hmon hweak (regParam_pos n) (regParam_le_one n),
      uniformConst_pos hweak.hC, hweak.hα, hweak.hβ⟩
  exact (hC₀ _ _ (regMon hmon hweak n).toLib (regPow hmon hweak n).toLib rfl rfl hb V hV
    le_rfl (regParam n) (regParam_pos n).le w hw hvi).2

/-- Step 3, the Minty form (paper, line 1951): by monotonicity of `A_{ε_n} + ε_n J` on `K`, a
solution of the variational inequality satisfies it with the operator at the test. -/
theorem minty_regularized {n : ℕ} {w : SimplePower.X (regPow hmon hweak 0)}
    (hw : w ∈ SimplePower.K (regPow hmon hweak 0))
    (hvi : ∀ v ∈ SimplePower.K (regPow hmon hweak 0),
      0 ≤ (regOp hmon hweak hV n + regParam n • regJ hmon hweak) w (v - w)) :
    ∀ v ∈ SimplePower.K (regPow hmon hweak 0),
      0 ≤ (regOp hmon hweak hV n + regParam n • regJ hmon hweak) v (v - w) :=
  AnalysisBase.Monotone.weak_vi_of_strong_vi
    (SimplePower.isMonotoneOperator_regularized (regMon hmon hweak n) (regPow hmon hweak n) hV
      (regParam_pos n).le) hw hvi

/-- The integral formula of `A_{ε_n}` on the admissible set, written with the representatives of
the fixed space `X (regPow 0)`. -/
theorem regOp_apply (n : ℕ) {v : SimplePower.X (regPow hmon hweak 0)}
    (hv : v ∈ SimplePower.K (regPow hmon hweak 0)) (z : SimplePower.X (regPow hmon hweak 0)) :
    regOp hmon hweak hV n v z = ∫ x,
      (-SimplePower.valueRep (regPow hmon hweak 0) v x -
        SimplePower.Hfin (regHamiltonian H hweak.α (regParam n)) x
          (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x) + V x) *
        SimplePower.densityRep (regPow hmon hweak 0) z x +
      dotProduct (JsimpleExt (regFlux H DpH hweak.α (regParam n)) x
          (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x))
        (SimplePower.gradientRep (regPow hmon hweak 0) z x) +
      (SimplePower.densityRep (regPow hmon hweak 0) v x - 1) *
        SimplePower.valueRep (regPow hmon hweak 0) z x ∂cubeMeasure d :=
  SimplePower.A_apply (regMon hmon hweak n) (regPow hmon hweak n) hV hv z

include hV in
/-- The integrand of `A_{ε_n}` is integrable on the admissible set. -/
theorem integrable_regOp_integrand (n : ℕ) {v : SimplePower.X (regPow hmon hweak 0)}
    (hv : v ∈ SimplePower.K (regPow hmon hweak 0)) (z : SimplePower.X (regPow hmon hweak 0)) :
    Integrable (fun x =>
      (-SimplePower.valueRep (regPow hmon hweak 0) v x -
        SimplePower.Hfin (regHamiltonian H hweak.α (regParam n)) x
          (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x) + V x) *
        SimplePower.densityRep (regPow hmon hweak 0) z x +
      dotProduct (JsimpleExt (regFlux H DpH hweak.α (regParam n)) x
          (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x))
        (SimplePower.gradientRep (regPow hmon hweak 0) z x) +
      (SimplePower.densityRep (regPow hmon hweak 0) v x - 1) *
        SimplePower.valueRep (regPow hmon hweak 0) z x) (cubeMeasure d) :=
  SimplePower.integrable_operator_integrand (regMon hmon hweak n) (regPow hmon hweak n) hV hv z

end Regularized

/-! ## Stabilization of the operator at a test -/

section Stable

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- At a point where the minimizer is inactive, `H^ε = H` and `D_pH^ε = D_pH`, the finite
extension and the flux of `H^ε` are those of `H`. -/
theorem Hfin_JsimpleExt_eq_of_stable {α ε : ℝ} {x p : Point d} {m : ℝ} (hm : 0 < m)
    (hH : regHamiltonian H α ε x p m = H x p m)
    (hD : DpH x (p - regMinimizer H α ε x p m) m = DpH x p m) :
    SimplePower.Hfin (regHamiltonian H α ε) x p m = H x p m ∧
      JsimpleExt (regFlux H DpH α ε) x p m = m • DpH x p m := by
  refine ⟨by rw [SimplePower.Hfin_of_pos _ _ _ hm, hH], ?_⟩
  simp only [JsimpleExt, hm, ite_true, regFlux, hD]

variable (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH)
  {V : Field d} (hV : MemLpPer (ENNReal.ofReal (betaBar' hweak.β)) V)

/-- The stabilization hypothesis at an admissible `v`: for almost every `x` the density of `v` is
positive and, for `0 < ε < ε₀`, `H^ε = H` and `D_pH^ε = D_pH` at `(gradientRep v, densityRep v)`. -/
def IsStableAt (v : SimplePower.X (regPow hmon hweak 0)) (ε₀ : ℝ) : Prop :=
  ∀ᵐ x ∂cubeMeasure d,
    0 < SimplePower.densityRep (regPow hmon hweak 0) v x ∧
    ∀ ε, 0 < ε → ε < ε₀ →
      regHamiltonian H hweak.α ε x (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x) =
        H x (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x) ∧
      DpH x (SimplePower.gradientRep (regPow hmon hweak 0) v x -
          regMinimizer H hweak.α ε x (SimplePower.gradientRep (regPow hmon hweak 0) v x)
            (SimplePower.densityRep (regPow hmon hweak 0) v x))
          (SimplePower.densityRep (regPow hmon hweak 0) v x) =
        DpH x (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x)

/-- Step 5 (paper, lines 1963–1967): at a stable admissible `v`, the dual elements
`A_{ε_n} v` agree for every two `n` with `ε_n < ε₀`, since their integrands agree almost
everywhere. -/
theorem regOp_eq_of_stable {v : SimplePower.X (regPow hmon hweak 0)}
    (hv : v ∈ SimplePower.K (regPow hmon hweak 0)) {ε₀ : ℝ} (hs : IsStableAt hmon hweak v ε₀)
    {n k : ℕ} (hn : regParam n < ε₀) (hk : regParam k < ε₀) :
    regOp hmon hweak hV n v = regOp hmon hweak hV k v := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [regOp_apply hmon hweak hV n hv, regOp_apply hmon hweak hV k hv]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  obtain ⟨hpos, hst⟩ := hx
  obtain ⟨hHn, hDn⟩ := hst _ (regParam_pos n) hn
  obtain ⟨hHk, hDk⟩ := hst _ (regParam_pos k) hk
  rw [(Hfin_JsimpleExt_eq_of_stable hpos hHn hDn).1, (Hfin_JsimpleExt_eq_of_stable hpos hHn hDn).2,
    (Hfin_JsimpleExt_eq_of_stable hpos hHk hDk).1, (Hfin_JsimpleExt_eq_of_stable hpos hHk hDk).2]

/-- A weak test pair is a stable admissible element: it gives `v ∈ K` with representatives
`μ`, `υ`, `Dυ` almost everywhere and a threshold `ε₀ > 0` (`testPair_exists_mem_K_stable`). -/
theorem testPair_exists_stable {Dυ : Gradient d} {μ υ : Field d}
    (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∃ v ∈ SimplePower.K (regPow hmon hweak 0),
      SimplePower.densityRep (regPow hmon hweak 0) v =ᵐ[cubeMeasure d] μ ∧
      SimplePower.valueRep (regPow hmon hweak 0) v =ᵐ[cubeMeasure d] υ ∧
      SimplePower.gradientRep (regPow hmon hweak 0) v =ᵐ[cubeMeasure d] Dυ ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ IsStableAt hmon hweak v ε₀ := by
  obtain ⟨v, hv, hμ, hυ, hD, ε₀, B, hε₀, _, hs⟩ :=
    testPair_exists_mem_K_stable hmon hweak (regPow hmon hweak 0) ht
  refine ⟨v, hv, hμ, hυ, hD, ε₀, hε₀, ?_⟩
  filter_upwards [hs] with x hx
  exact ⟨hx.1, fun ε hε hεε₀ => ⟨(hx.2.2.2 ε hε hεε₀).2.1, (hx.2.2.2 ε hε hεε₀).2.2⟩⟩

end Stable

/-! ## The limit -/

section Limit

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
  (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH)
  {V : Field d} (hV : MemLpPer (ENNReal.ofReal (betaBar' hweak.β)) V)

/-- Steps 1–5 (paper, lines 1945–1967): there is `w ∈ K` such that at every stable admissible
`v`, `0 ≤ A_{ε_n} v (v − w)` for every `n` with `ε_n < ε₀`. -/
theorem exists_limit :
    ∃ w ∈ SimplePower.K (regPow hmon hweak 0),
      ∀ v ∈ SimplePower.K (regPow hmon hweak 0), ∀ ε₀ : ℝ, IsStableAt hmon hweak v ε₀ →
        ∀ n : ℕ, regParam n < ε₀ → 0 ≤ regOp hmon hweak hV n v (v - w) := by
  obtain ⟨w, hw⟩ := exists_regularized_solutions hmon hweak hV
  obtain ⟨C₀, hC₀⟩ := exists_uniform_bound hmon hweak hV
  have hbdd : Bornology.IsBounded (Set.range w) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C₀, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC₀ n (w n) (hw n).1 (hw n).2
  obtain ⟨w₀, φ, hφ, hweakconv⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive
      (SimplePower.reflexive_X (regPow hmon hweak 0)) hbdd
  have hminty : ∀ n, ∀ v ∈ SimplePower.K (regPow hmon hweak 0),
      0 ≤ (regOp hmon hweak hV (φ n) + regParam (φ n) • regJ hmon hweak) v (v - w (φ n)) :=
    fun n => minty_regularized hmon hweak hV (hw (φ n)).1 (hw (φ n)).2
  obtain ⟨hw₀, hlim⟩ := AnalysisBase.Monotone.weak_vi_on_testSet_of_eventually_eq
    (SimplePower.convex_K (regPow hmon hweak 0)) (SimplePower.isClosed_K (regPow hmon hweak 0))
    (A := fun n => regOp hmon hweak hV (φ n)) (B := regJ hmon hweak)
    (tendsto_regParam.comp hφ.tendsto_atTop) (fun n => (hw (φ n)).1) hweakconv hminty
  refine ⟨w₀, hw₀, fun v hv ε₀ hs n hn => hlim v hv _ ?_⟩
  have hev : ∀ᶠ k in atTop, regParam k < ε₀ :=
    (tendsto_regParam.eventually (gt_mem_nhds ((regParam_pos n).trans hn)))
  filter_upwards [hφ.tendsto_atTop.eventually hev] with k hk
  exact regOp_eq_of_stable hmon hweak hV hv hs hk hn

/-- Step 6 (paper, lines 1968–1986): the limit pair's representatives solve the weak problem.
At a test pair, `A_{ε_n} v (v − w)` for `n` large is the integral of the challenge's weak
integrand, which is therefore integrable and has a nonnegative integral. -/
theorem isWeakSolution_of_limit {w : SimplePower.X (regPow hmon hweak 0)}
    (hlim : ∀ v ∈ SimplePower.K (regPow hmon hweak 0), ∀ ε₀ : ℝ, IsStableAt hmon hweak v ε₀ →
      ∀ n : ℕ, regParam n < ε₀ → 0 ≤ regOp hmon hweak hV n v (v - w)) :
    IsWeakSolution V H DpH (SimplePower.gradientRep (regPow hmon hweak 0) w)
      (SimplePower.densityRep (regPow hmon hweak 0) w)
      (SimplePower.valueRep (regPow hmon hweak 0) w) := by
  intro Dυ μ υ ht integrand
  obtain ⟨v, hv, hμ, hυ, hD, ε₀, hε₀, hs⟩ := testPair_exists_stable hmon hweak ht
  obtain ⟨n, hn⟩ := (tendsto_regParam.eventually (gt_mem_nhds hε₀)).exists
  have hae : (fun x =>
      (-SimplePower.valueRep (regPow hmon hweak 0) v x -
        SimplePower.Hfin (regHamiltonian H hweak.α (regParam n)) x
          (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x) + V x) *
        SimplePower.densityRep (regPow hmon hweak 0) (v - w) x +
      dotProduct (JsimpleExt (regFlux H DpH hweak.α (regParam n)) x
          (SimplePower.gradientRep (regPow hmon hweak 0) v x)
          (SimplePower.densityRep (regPow hmon hweak 0) v x))
        (SimplePower.gradientRep (regPow hmon hweak 0) (v - w) x) +
      (SimplePower.densityRep (regPow hmon hweak 0) v x - 1) *
        SimplePower.valueRep (regPow hmon hweak 0) (v - w) x) =ᵐ[cubeMeasure d] integrand := by
    filter_upwards [hs, hμ, hυ, hD, SimplePower.densityRep_sub (regPow hmon hweak 0) v w,
      SimplePower.valueRep_sub (regPow hmon hweak 0) v w,
      SimplePower.gradientRep_sub (regPow hmon hweak 0) v w] with x hx hxμ hxυ hxD hm hu hp
    obtain ⟨hpos, hst⟩ := hx
    obtain ⟨hH, hDp⟩ := hst _ (regParam_pos n) hn
    obtain ⟨hHfin, hJ⟩ := Hfin_JsimpleExt_eq_of_stable hpos hH hDp
    rw [hHfin, hJ, hm, hu, hp]
    simp only [integrand]
    rw [hxμ, hxυ, hxD, smul_dotProduct, smul_eq_mul]
  refine ⟨(integrable_regOp_integrand hmon hweak hV n hv (v - w)).congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← regOp_apply hmon hweak hV n hv (v - w)]
  exact hlim v hv ε₀ hs n hn

include hV in
/-- The weak power-growth theorem with its witnesses: there is an admissible `w` whose density,
value and gradient representatives are a weak solution with the regularity of the challenge. -/
theorem exists_weakSolution_representatives :
    ∃ w ∈ SimplePower.K (regPow hmon hweak 0),
      IsWeakSolution V H DpH (SimplePower.gradientRep (regPow hmon hweak 0) w)
        (SimplePower.densityRep (regPow hmon hweak 0) w)
        (SimplePower.valueRep (regPow hmon hweak 0) w) ∧
      SolutionRegularity hweak.α hweak.β (SimplePower.densityRep (regPow hmon hweak 0) w)
        (SimplePower.valueRep (regPow hmon hweak 0) w)
        (SimplePower.gradientRep (regPow hmon hweak 0) w) := by
  obtain ⟨w, hw, hlim⟩ := exists_limit hmon hweak hV
  exact ⟨w, hw, isWeakSolution_of_limit hmon hweak hV hlim,
    SimplePower.solutionRegularity_representatives (regPow hmon hweak 0) hw⟩

end Limit

end Papers.FerreiraGomesUcer2025.WeakGrowth

namespace StationaryMFGChallenge

open Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-- Paper `thm:main-weak.power.growth`: weak existence under weak power growth. -/
theorem Theorems.InfimalConvolution.thm_main_weak_power_growth_paper [Fact (0 < d)]
    {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (V : Field d) (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hweak.β)) V) (hVPer : IsPeriodic V) :
    ∃ (m u : Field d) (Du : Gradient d),
      IsWeakSolution V H DpH Du m u ∧
      SolutionRegularity hweak.α hweak.β m u Du := by
  obtain ⟨w, -, hsol, hreg⟩ := exists_weakSolution_representatives hmon hweak hV
  exact ⟨_, _, _, hsol, hreg⟩

end StationaryMFGChallenge
