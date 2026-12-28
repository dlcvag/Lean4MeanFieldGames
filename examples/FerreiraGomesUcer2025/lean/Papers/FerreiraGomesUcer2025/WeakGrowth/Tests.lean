/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.WeakGrowth.Stabilization
import Papers.FerreiraGomesUcer2025.SimplePower.Space

/-! # Weak test pairs as admissible elements

Definition `def:weak` of Ferreira, Gomes and Üçer (paper, lines 286–312) tests a weak solution
against pairs `(μ, υ) ∈ L^∞(𝕋^d) × W^{1,∞}(𝕋^d)` with `essinf μ > 0`; the challenge encodes
them as `IsWeakSolutionTestPair Dυ μ υ`. In the proof of the weak-growth theorem (paper,
lines 1963–1967) such a pair is used in three ways, and this file supplies each.

1. **As an element of the admissible cone.** The regularized problems are posed on
   `X = L^{β̄} × W^{1,γ̄}` of the simple-power layer, with the cone `K` of nonnegative densities.
   A test pair gives an element `v ∈ K` whose fixed representatives `densityRep`, `valueRep` and
   `gradientRep` are `μ`, `υ` and `Dυ` almost everywhere (`testPair_exists_mem_K`): the density
   class is `μ` read on the torus, in `L^{β̄}` because `L^∞ ⊂ L^{β̄}` on the cube, and the
   Sobolev class comes from `AnalysisBase.Sobolev.Torus.exists_w1p_of_cube` at exponent `γ̄`,
   which takes exactly the challenge's periodic integration-by-parts identity.
2. **Essential bounds along the pair.** The paper: "By (eq:assH.DpH.upper.weak), we get
   `D_pH(x, Dυ(x), μ(x)) ∈ L^∞`" (line 1963). The weak-growth majorant `f` is one continuous
   function of `(p, m)`, independent of `x`, so it is bounded on the compact set
   `{‖p‖ ≤ R, c ≤ m ≤ M}` (`exists_ae_DpH_bound_on_compact`). `H` along the pair is bounded
   above by convexity, `H(x,p,m) ≤ H(x,0,m) + D_pH(x,p,m) · p` (`rmk:cxty`), with the
   zero-momentum bound, and below by the lower bound (`exists_ae_H_bound_on_compact`).
   With `R = ‖Dυ‖_∞`, `c = inf μ` and `M = ‖μ‖_∞`: `testPair_exists_ae_bound`.
3. **One threshold for almost every `x`.** By remark `observation` (`Stabilization.lean`), one
   `ε₀ = ε₀(‖D_pH(·, Dυ, μ)‖_∞, d)` gives, for every `0 < ε < ε₀` and almost every `x`,
   `q^ε(x, Dυ, μ) = 0`, `H^ε(x, Dυ, μ) = H(x, Dυ, μ)` and `D_pH(x, Dυ − q^ε, μ) = D_pH(x, Dυ, μ)`
   (`testPair_exists_stabilization`, paper, lines 1964–1967). The last identity is the paper's
   `D_pH^ε = D_pH` for the flux `D_pH^ε(x,p,m) = D_pH(x, p − q^ε(x,p,m), m)` of the packet
   `FGU-WG-REGULARITY`, which this file does not import. `testPair_exists_mem_K_stable` states
   the same at the representatives of the element `v` of item 1, which is the form the limit
   passage evaluates, and `testPair_eventually_stable` the eventual form along `ε_n = 1/(n+1)`.

## Main declarations

* `testPair_exists_mem_K`: a test pair is an element of `K` with the right representatives.
* `exists_ae_DpH_bound_on_compact`, `exists_ae_H_bound_on_compact`: bounds on compact sets of
  momenta and positive densities, for almost every `x`.
* `testPair_exists_ae_bound`: `H` and `D_pH` are essentially bounded along a test pair, and
  `aestronglyMeasurable_H_testPair`, `memLp_top_H_testPair`: `H` along it is in `L^∞`.
* `testPair_exists_stabilization`, `testPair_exists_mem_K_stable`,
  `testPair_eventually_stable`: one `ε₀` for almost every `x`.
-/

open MeasureTheory Filter Set Topology

open scoped ENNReal ContDiff

open StationaryMFGChallenge StationaryMFGChallenge.Periodic StationaryMFGChallenge.Hamiltonian
  StationaryMFGChallenge.Solutions.Weak AnalysisBase.Domains

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-! ## Preliminaries -/

/-- The unit cube has finite measure. -/
private instance cubeMeasure_finite_tests (d : ℕ) : IsFiniteMeasure (cubeMeasure d) :=
  ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- An essentially bounded function has an almost-everywhere bound on its norm. -/
theorem exists_ae_norm_le_of_memLp_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (by
    rw [eLpNorm_exponent_top] <;> first | exact hx | exact hf.aestronglyMeasurable)

/-- The dot product in the supremum norm: `g · q ≤ d ‖g‖ ‖q‖`, through the Euclidean norm and
`|g| ≤ √d ‖g‖`. -/
theorem dotProduct_le_card_mul_norm (g q : Point d) : g ⬝ᵥ q ≤ d * (‖g‖ * ‖q‖) := by
  calc g ⬝ᵥ q ≤ euclNorm g * euclNorm q := dotProduct_le_euclNorm_mul g q
    _ ≤ (√(d : ℝ) * ‖g‖) * (√(d : ℝ) * ‖q‖) :=
        mul_le_mul (euclNorm_le_sqrt_mul_norm g) (euclNorm_le_sqrt_mul_norm q)
          (euclNorm_nonneg q) (by positivity)
    _ = (√(d : ℝ) * √(d : ℝ)) * (‖g‖ * ‖q‖) := by ring
    _ = d * (‖g‖ * ‖q‖) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-! ## Bounds of a test pair -/

section TestPair

variable {Dυ : Gradient d} {μ υ : Field d}

/-- The density of a test pair lies between two positive constants: `c ≤ μ` everywhere, by the
challenge's pointwise lower bound, and `μ ≤ M` almost everywhere, since `μ ∈ L^∞`. -/
theorem testPair_exists_density_bounds (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧ (∀ x, c ≤ μ x) ∧ ∀ᵐ x ∂cubeMeasure d, μ x ≤ M := by
  obtain ⟨c, hc, hcμ⟩ := ht.density_pos_lower_bound
  obtain ⟨C, -, hC⟩ := exists_ae_norm_le_of_memLp_top ht.density_memLp
  refine ⟨c, max c C, hc, le_max_left _ _, hcμ, ?_⟩
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs] at hx
  exact (le_abs_self _).trans (hx.trans (le_max_right _ _))

/-- The gradient of a test pair is essentially bounded in the supremum norm, since each of its
components is in `L^∞`. -/
theorem testPair_exists_gradient_bound (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂cubeMeasure d, ‖Dυ x‖ ≤ R := by
  have h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂cubeMeasure d, ‖Dυ x i‖ ≤ C := fun i =>
    exists_ae_norm_le_of_memLp_top (ht.sobolev_gradient.gradient_memLp i)
  choose C hC0 hC using h
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨∑ i, C i, hsum, ?_⟩
  filter_upwards [ae_all_iff.2 hC] with x hx
  refine (pi_norm_le_iff_of_nonneg hsum).2 fun i => ?_
  exact (hx i).trans (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i))

/-- The gradient of a test pair is almost-everywhere measurable on the cube. -/
theorem testPair_aemeasurable_gradient (ht : IsWeakSolutionTestPair Dυ μ υ) :
    AEMeasurable Dυ (cubeMeasure d) :=
  aemeasurable_pi_iff.2 fun i =>
    (ht.sobolev_gradient.gradient_memLp i).aestronglyMeasurable.aemeasurable

end TestPair

/-! ## Bounds on compact sets of momenta and densities -/

section Compact

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- The momentum derivative is bounded on `{‖p‖ ≤ R, c ≤ m ≤ M}`, uniformly for almost every
`x`: the weak-growth majorant `f` is continuous on `m > 0` and independent of `x`, so it is
bounded on that compact set (paper, line 1963, from (eq:assH.DpH.upper.weak)). -/
theorem exists_ae_DpH_bound_on_compact (hweak : HypothesisWeakGrowth H DpH)
    (R : ℝ) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, ‖p‖ ≤ R → c ≤ m → m ≤ M →
      ‖DpH x p m‖ ≤ B := by
  set s : Set (Point d × ℝ) := Metric.closedBall 0 R ×ˢ Icc c M
  have hs : IsCompact s := (isCompact_closedBall 0 R).prod isCompact_Icc
  have hsub : s ⊆ {pm | 0 < pm.2} := fun pm hpm => lt_of_lt_of_le hc hpm.2.1
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (hweak.hf_continuous.mono hsub)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  filter_upwards [hweak.DpH_upper] with x hx
  intro p m hp hcm hmM
  have hpm : (p, m) ∈ s := ⟨mem_closedBall_zero_iff.2 hp, hcm, hmM⟩
  have hfB : ‖hweak.f p m‖ ≤ B := hB (p, m) hpm
  rw [Real.norm_eq_abs] at hfB
  calc ‖DpH x p m‖ ≤ hweak.f p m := hx p m (hc.trans_le hcm)
    _ ≤ |hweak.f p m| := le_abs_self _
    _ ≤ B := hfB
    _ ≤ max B 0 := le_max_left _ _

/-- The Hamiltonian and its momentum derivative are bounded on `{‖p‖ ≤ R, c ≤ m ≤ M}`,
uniformly for almost every `x`. Above, by convexity (`rmk:cxty`, paper, lines 432–444),
`H(x,p,m) ≤ H(x,0,m) + D_pH(x,p,m) · p`, with the zero-momentum bound `H(x,0,m) ≤ C`; below, by
the lower bound `H(x,p,m) ≥ −C(m^β + 1)`. -/
theorem exists_ae_H_bound_on_compact (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) (R : ℝ) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, ‖p‖ ≤ R → c ≤ m → m ≤ M →
      |H x p m| ≤ B ∧ ‖DpH x p m‖ ≤ B := by
  obtain ⟨B₁, hB₁, hD⟩ := exists_ae_DpH_bound_on_compact hweak R hc M
  set R' := max R 0
  set M' := max M 0
  have hC := hweak.hC
  have hR' : 0 ≤ R' := le_max_right _ _
  have hM' : 0 ≤ M' ^ hweak.β := Real.rpow_nonneg (le_max_right _ _) _
  have hdB : 0 ≤ (d : ℝ) * (B₁ * R') := by positivity
  have hCM : 0 ≤ hweak.C * (M' ^ hweak.β + 1) := by positivity
  refine ⟨hweak.C + d * (B₁ * R') + hweak.C * (M' ^ hweak.β + 1) + B₁, by positivity, ?_⟩
  filter_upwards [hD, SimplePower.hamiltonian_supporting hmon, hweak.H_zero_momentum_upper,
    hweak.H_lower] with x hDx hsupp hzero hlow
  intro p m hp hcm hmM
  have hm : 0 < m := hc.trans_le hcm
  have hDp := hDx p m hp hcm hmM
  refine ⟨abs_le.2 ⟨?_, ?_⟩, by linarith⟩
  · -- the lower bound
    have hl := hlow p m hm
    have hpow : m ^ hweak.β ≤ M' ^ hweak.β :=
      Real.rpow_le_rpow hm.le (hmM.trans (le_max_left _ _)) hweak.hβ.le
    have hα : 0 ≤ ‖p‖ ^ hweak.α / hweak.C := by positivity
    have : hweak.C * (m ^ hweak.β + 1) ≤ hweak.C * (M' ^ hweak.β + 1) := by gcongr
    linarith
  · -- the upper bound, by convexity and the zero-momentum bound
    have hs := hsupp p 0 m hm
    rw [zero_sub, dotProduct_neg] at hs
    have hz := hzero m hm
    have hmβ : 0 ≤ m ^ hweak.β / hweak.C := by positivity
    have hdot : DpH x p m ⬝ᵥ p ≤ d * (B₁ * R') := by
      calc DpH x p m ⬝ᵥ p ≤ d * (‖DpH x p m‖ * ‖p‖) := dotProduct_le_card_mul_norm _ _
        _ ≤ d * (B₁ * R') := by
          gcongr
          exact hp.trans (le_max_left _ _)
    have : H x p m ≤ hweak.C + d * (B₁ * R') := by
      have h1 : H x 0 m ≤ hweak.C := by
        have : -(m ^ hweak.β) / hweak.C ≤ 0 := by
          rw [neg_div]; linarith
        linarith
      linarith
    linarith

end Compact

/-! ## Essential bounds along a test pair -/

section Along

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
  {Dυ : Gradient d} {μ υ : Field d}

/-- `H` and `D_pH` are essentially bounded along a test pair (paper, line 1963): there is one
`B` with `|H(x, Dυ, μ)| ≤ B` and `‖D_pH(x, Dυ, μ)‖ ≤ B` for almost every `x`. -/
theorem testPair_exists_ae_bound (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂cubeMeasure d,
      |H x (Dυ x) (μ x)| ≤ B ∧ ‖DpH x (Dυ x) (μ x)‖ ≤ B := by
  obtain ⟨c, M, hc, -, hcμ, hμM⟩ := testPair_exists_density_bounds ht
  obtain ⟨R, -, hR⟩ := testPair_exists_gradient_bound ht
  obtain ⟨B, hB, hHB⟩ := exists_ae_H_bound_on_compact hmon hweak R hc M
  refine ⟨B, hB, ?_⟩
  filter_upwards [hHB, hμM, hR] with x hx hxM hxR
  exact hx (Dυ x) (μ x) hxR (hcμ x) hxM

/-- `H` along a test pair is almost-everywhere strongly measurable on the cube: `H` is jointly
Borel on `m > 0`, the density is positive everywhere, and `μ`, `Dυ` are a.e. measurable. -/
theorem aestronglyMeasurable_H_testPair (hreg : RegularityH H DpH)
    (ht : IsWeakSolutionTestPair Dυ μ υ) :
    AEStronglyMeasurable (fun x => H x (Dυ x) (μ x)) (cubeMeasure d) := by
  obtain ⟨c, hc, hcμ⟩ := ht.density_pos_lower_bound
  have hpos : ∀ x, μ x ∈ {m : ℝ | 0 < m} := fun x => hc.trans_le (hcμ x)
  have hμ : AEMeasurable μ (cubeMeasure d) := ht.density_memLp.aestronglyMeasurable.aemeasurable
  have hmap : AEMeasurable
      (fun x => (x, Dυ x, (⟨μ x, hpos x⟩ : {m : ℝ // 0 < m}))) (cubeMeasure d) :=
    aemeasurable_id.prodMk ((testPair_aemeasurable_gradient ht).prodMk
      (hμ.subtype_mk (hfs := hpos)))
  exact (hreg.measurable_H.comp_aemeasurable hmap).aestronglyMeasurable

/-- `H` along a test pair is in `L^∞` on the cube. -/
theorem memLp_top_H_testPair (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) (ht : IsWeakSolutionTestPair Dυ μ υ) :
    MemLp (fun x => H x (Dυ x) (μ x)) ⊤ (cubeMeasure d) := by
  obtain ⟨B, -, hB⟩ := testPair_exists_ae_bound hmon hweak ht
  refine memLp_top_of_bound (aestronglyMeasurable_H_testPair hmon.toRegularityH ht) B ?_
  filter_upwards [hB] with x hx
  rw [Real.norm_eq_abs]
  exact hx.1

end Along

/-! ## A test pair as an element of the admissible cone -/

section Cone

variable {H' : Point d → Point d → ℝ → ℝ} {DpH' : Point d → Point d → ℝ → Point d}
  {Dυ : Gradient d} {μ υ : Field d}

/-- A test pair of `def:weak` (paper, lines 286–312) is an element `v` of the cone `K` of
nonnegative densities in `X = L^{β̄} × W^{1,γ̄}`, for any exponents `α, β` of the simple-power
layer, whose density, value and gradient representatives are `μ`, `υ` and `Dυ` almost
everywhere on the cube. The Sobolev class is given by
`AnalysisBase.Sobolev.Torus.exists_w1p_of_cube` from the challenge's periodic weak-derivative
identity, and `L^∞ ⊂ L^{β̄}, L^{γ̄}` on the cube. -/
theorem testPair_exists_mem_K (hpow : HypothesisPowerGrowth H' DpH')
    (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∃ v ∈ SimplePower.K hpow,
      SimplePower.densityRep hpow v =ᵐ[cubeMeasure d] μ ∧
        SimplePower.valueRep hpow v =ᵐ[cubeMeasure d] υ ∧
        SimplePower.gradientRep hpow v =ᵐ[cubeMeasure d] Dυ := by
  have := SimplePower.densityExponentFact hpow
  have := SimplePower.gradientExponentFact hpow
  -- the density class
  have hμβ : MemLp μ (ENNReal.ofReal (betaBar hpow.β)) (cubeMeasure d) :=
    ht.density_memLp.mono_exponent le_top
  have hμT : MemLp (cubeToTorus μ) (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) :=
    (cubeToTorus_memLp_iff μ _).2 hμβ
  -- the Sobolev class
  have hsob := ht.sobolev_gradient
  obtain ⟨U, hUv, hUg⟩ := AnalysisBase.Sobolev.Torus.exists_w1p_of_cube
    (p := ENNReal.ofReal (gammaBar hpow.α hpow.β)) υ Dυ
    (hsob.function_memLp.mono_exponent le_top)
    (fun i => (hsob.gradient_memLp i).mono_exponent le_top)
    (fun i => ⟨(hsob.weak_deriv i).1, fun φ hφ hper => (hsob.weak_deriv i).2 ⟨φ, hφ, hper⟩⟩)
  refine ⟨(hμT.toLp _, U), ?_, ?_, ?_, ?_⟩
  · -- nonnegativity of the density class
    obtain ⟨c, hc, hcμ⟩ := ht.density_pos_lower_bound
    have h0 : ∀ᵐ x ∂torusMeasure d, 0 ≤ cubeToTorus μ x :=
      (cubeToTorus_ae_iff μ (fun y => 0 ≤ y)).2
        (Eventually.of_forall fun x => hc.le.trans (hcμ x))
    change ∀ᵐ x ∂torusMeasure d, (0 : UnitAddTorus (Fin d) → ℝ) x ≤ hμT.toLp _ x
    filter_upwards [hμT.coeFn_toLp, h0] with x h1 h2
    rw [h1]
    exact h2
  · refine (cubeToTorus_ae_eq_iff _ _).1 ?_
    rw [SimplePower.cubeToTorus_densityRep]
    exact hμT.coeFn_toLp
  · refine (cubeToTorus_ae_eq_iff _ _).1 ?_
    rw [SimplePower.cubeToTorus_valueRep]
    exact hUv
  · have hi : ∀ i, (fun x => SimplePower.gradientRep hpow (hμT.toLp _, U) x i)
        =ᵐ[cubeMeasure d] fun x => Dυ x i := fun i => by
      refine (cubeToTorus_ae_eq_iff _ _).1 ?_
      rw [SimplePower.cubeToTorus_gradientRep]
      exact hUg i
    filter_upwards [ae_all_iff.2 hi] with x hx
    funext i
    exact hx i

end Cone

/-! ## One threshold for almost every `x` -/

section Stable

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
  {Dυ : Gradient d} {μ υ : Field d}

/-- Remark `observation` along a test pair (paper, lines 1963–1967): there is one `ε₀ > 0` such
that for almost every `x` and every `0 < ε < ε₀`, the minimizer vanishes at `(Dυ x, μ x)`,
`H^ε(x, Dυ, μ) = H(x, Dυ, μ)`, and `D_pH(x, Dυ − q^ε, μ) = D_pH(x, Dυ, μ)`; the last is the
paper's `D_pH^ε = D_pH` for the flux of the packet `FGU-WG-REGULARITY`. The density is
positive everywhere. -/
theorem testPair_exists_stabilization (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ (∀ x, 0 < μ x) ∧ ∀ᵐ x ∂cubeMeasure d, ∀ ε, 0 < ε → ε < ε₀ →
      regMinimizer H hweak.α ε x (Dυ x) (μ x) = 0 ∧
        regHamiltonian H hweak.α ε x (Dυ x) (μ x) = H x (Dυ x) (μ x) ∧
        DpH x (Dυ x - regMinimizer H hweak.α ε x (Dυ x) (μ x)) (μ x) = DpH x (Dυ x) (μ x) := by
  obtain ⟨c, hc, hcμ⟩ := ht.density_pos_lower_bound
  have hpos : ∀ x, 0 < μ x := fun x => hc.trans_le (hcμ x)
  obtain ⟨B, hB, hHB⟩ := testPair_exists_ae_bound hmon hweak ht
  refine ⟨stabilizationThreshold d B, stabilizationThreshold_pos hB, hpos, ?_⟩
  filter_upwards [hHB, ae_regMinimizer_eq_zero hmon hweak] with x hx hstab
  intro ε hε hεB
  exact hstab B ε (Dυ x) (μ x) (hpos x) hε hεB hx.2

/-- The form the limit passage uses: a test pair gives an element `v ∈ K` with representatives
`μ, υ, Dυ` almost everywhere, and one `ε₀ > 0` such that for almost every `x` and every
`0 < ε < ε₀`, at `(gradientRep v x, densityRep v x)` the density is positive, the minimizer
vanishes, `H^ε = H`, and `D_pH(x, p − q^ε, m) = D_pH(x, p, m)`; in addition `H` and `D_pH` are
bounded there by one constant `B`. -/
theorem testPair_exists_mem_K_stable (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) {H' : Point d → Point d → ℝ → ℝ}
    {DpH' : Point d → Point d → ℝ → Point d} (hpow : HypothesisPowerGrowth H' DpH')
    (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∃ v ∈ SimplePower.K hpow,
      SimplePower.densityRep hpow v =ᵐ[cubeMeasure d] μ ∧
      SimplePower.valueRep hpow v =ᵐ[cubeMeasure d] υ ∧
      SimplePower.gradientRep hpow v =ᵐ[cubeMeasure d] Dυ ∧
      ∃ ε₀ B : ℝ, 0 < ε₀ ∧ 0 ≤ B ∧ ∀ᵐ x ∂cubeMeasure d,
        0 < SimplePower.densityRep hpow v x ∧
        |H x (SimplePower.gradientRep hpow v x) (SimplePower.densityRep hpow v x)| ≤ B ∧
        ‖DpH x (SimplePower.gradientRep hpow v x) (SimplePower.densityRep hpow v x)‖ ≤ B ∧
        ∀ ε, 0 < ε → ε < ε₀ →
          regMinimizer H hweak.α ε x (SimplePower.gradientRep hpow v x)
              (SimplePower.densityRep hpow v x) = 0 ∧
            regHamiltonian H hweak.α ε x (SimplePower.gradientRep hpow v x)
                (SimplePower.densityRep hpow v x) =
              H x (SimplePower.gradientRep hpow v x) (SimplePower.densityRep hpow v x) ∧
            DpH x (SimplePower.gradientRep hpow v x -
                regMinimizer H hweak.α ε x (SimplePower.gradientRep hpow v x)
                  (SimplePower.densityRep hpow v x))
                (SimplePower.densityRep hpow v x) =
              DpH x (SimplePower.gradientRep hpow v x) (SimplePower.densityRep hpow v x) := by
  obtain ⟨v, hv, hμ, hυ, hD⟩ := testPair_exists_mem_K hpow ht
  obtain ⟨ε₀, hε₀, hpos, hstab⟩ := testPair_exists_stabilization hmon hweak ht
  obtain ⟨B, hB, hHB⟩ := testPair_exists_ae_bound hmon hweak ht
  refine ⟨v, hv, hμ, hυ, hD, ε₀, B, hε₀, hB, ?_⟩
  filter_upwards [hμ, hD, hstab, hHB] with x hxμ hxD hxs hxB
  rw [hxμ, hxD]
  exact ⟨hpos x, hxB.1, hxB.2, hxs⟩

/-- The eventual form along the paper's sequence `ε_n = 1/(n+1)`: for all large `n`, for almost
every `x`, the minimizer at `(Dυ x, μ x)` vanishes, `H^{ε_n} = H` and
`D_pH(x, Dυ − q^{ε_n}, μ) = D_pH(x, Dυ, μ)`. -/
theorem testPair_eventually_stable (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) (ht : IsWeakSolutionTestPair Dυ μ υ) :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂cubeMeasure d,
      regMinimizer H hweak.α (1 / ((n : ℝ) + 1)) x (Dυ x) (μ x) = 0 ∧
        regHamiltonian H hweak.α (1 / ((n : ℝ) + 1)) x (Dυ x) (μ x) = H x (Dυ x) (μ x) ∧
        DpH x (Dυ x - regMinimizer H hweak.α (1 / ((n : ℝ) + 1)) x (Dυ x) (μ x)) (μ x) =
          DpH x (Dυ x) (μ x) := by
  obtain ⟨ε₀, hε₀, -, hstab⟩ := testPair_exists_stabilization hmon hweak ht
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hε₀)
  filter_upwards [hlim] with n hn
  filter_upwards [hstab] with x hx
  exact hx _ (by positivity) hn

end Stable

end Papers.FerreiraGomesUcer2025.WeakGrowth
