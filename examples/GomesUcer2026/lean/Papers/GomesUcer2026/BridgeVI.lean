/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.BridgeData
import Papers.GomesUcer2026.BridgeBV
import Papers.GomesUcer2026.MintyTest

/-!
# The variational inequality: from `FiniteVI` to the challenge's `IsVISolution`

Piece D6 of `docs/proposals/GU-BRIDGE.md`. For the data `Data.ofChallenge` and a `FiniteVI` on the
cylinder `ℝ × 𝕋ᵈ`, the periodic extensions `m ∘ cylQ`, `u ∘ cylQ`, `g ∘ cylQ`, `a ∘ cubeQ`,
`b ∘ cubeQ` and `signedToCube τ` form an `IsVISolution` of the challenge (`isVISolution_of_lean`).

An admissible pair `(μ, υ)` of the challenge gives the proofs' pair `(ρ, φ) = (μ ∘ cylSecIco,
chalTest υ)`: `ρ` is continuous on the cylinder because `μ` is continuous and periodic
(`cylQ` is an open quotient map), and has the right initial value; `φ` has the right terminal
value because `uT` is periodic. `FiniteVI` makes the integrand `F` integrable for every such
pair, so the extended integral of the challenge is always an ordinary integral; the integrand of
the challenge is `F ∘ cylQ` on the cell, and each term of the inequality is the corresponding term
of `FiniteVI`, with `integralSigned` identified with the vector-measure integral
(`integral_signed_eq_jordan`, `jordan_integral_map`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- A periodic function on `ℝ^d` takes equal values at points with the same image in the
torus. -/
theorem isPeriodic_eq_of_cubeQ_eq {X : Type*} {f : (Fin d → ℝ) → X} (hf : IsPeriodic f)
    {x y : Fin d → ℝ} (h : cubeQ d x = cubeQ d y) : f y = f x := by
  obtain ⟨k, hk⟩ := exists_int_of_cubeQ_eq h
  rw [hk]
  exact hf k x

theorem cylQ_isOpenQuotientMap (d : ℕ) : IsOpenQuotientMap (cylQ d) :=
  ⟨fun z => ⟨cylSecIco d z, cylQ_cylSecIco d z⟩,
    continuous_id.prodMap (cubeQ_isOpenQuotientMap d).continuous,
    IsOpenMap.prodMap IsOpenMap.id (cubeQ_isOpenQuotientMap d).isOpenMap⟩


/-- The challenge's terminal datum, read through the section, is the proofs' `terminalValue`. -/
theorem terminalValue_ofChallenge {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH) (x : UnitAddTorus (Fin d)) :
    terminalValue (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow) x = uT (cubeSecIco d x) := by
  change uT (WithLp.ofLp (torusSection d x)) = _
  refine isPeriodic_eq_of_cubeQ_eq hset.terminal_periodic ?_
  rw [cubeQ_ofLp_torusSection, cubeQ_cubeSecIco]

/-- A periodic function on the cube is the same function after the round trip through the
torus. -/
theorem periodic_secIco_cubeQ {X : Type*} {f : (Fin d → ℝ) → X} (hf : IsPeriodic f)
    (x : Fin d → ℝ) : f (cubeSecIco d (cubeQ d x)) = f x :=
  isPeriodic_eq_of_cubeQ_eq hf (x := x) (y := cubeSecIco d (cubeQ d x))
    (cubeQ_cubeSecIco d (cubeQ d x)).symm

/-- **`FiniteVI ⇒ IsVISolution`.** -/
theorem isVISolution_of_lean {T : ℝ} (Hc : SpaceTime d → Point d → ℝ → ℝ)
    (DpH : SpaceTime d → Point d → ℝ → Point d) (m₀ uT : TimeDependentMFGChallenge.Field d)
    (hset : ProblemSetting T Hc DpH m₀ uT) (hmon : HypothesisMonotone T Hc DpH)
    (hpow : HypothesisPowerGrowth T Hc DpH)
    {m u : ℝ × UnitAddTorus (Fin d) → ℝ} {g : ℝ × UnitAddTorus (Fin d) → E d}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} {a b : UnitAddTorus (Fin d) → ℝ}
    (hfv : FiniteVI T (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).H
      (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).G
      (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow).m₀
      (terminalValue (Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow)) m u g τ a b) :
    IsVISolution T Hc DpH m₀ uT (fun z => m (cylQ d z)) (fun z => u (cylQ d z))
      (fun z i => g (cylQ d z) i) (signedToCube d τ) (fun x => a (cubeQ d x))
      (fun x => b (cubeQ d x)) := by
  set D := Data.ofChallenge T Hc DpH m₀ uT hset hmon hpow with hD
  obtain ⟨hmi, hm0, hBV, htr, hvar⟩ := hfv
  refine ⟨(cylQ_integrable_iff (T := T) m).2 hmi,
    (cylQ_ae_iff (T := T) (fun w => 0 ≤ m w)).2 hm0, isBVCylinder_of_lean hBV htr, ?_⟩
  intro μ υ hp
  have hper := hp.density_periodic
  have hS : MeasurableSet (Ioo 0 T ×ˢ cubeIco d) :=
    measurableSet_Ioo.prod (measurableSet_cubeIco d)
  set ρ : ℝ × UnitAddTorus (Fin d) → ℝ := fun w => μ (cylSecIco d w) with hρ
  have hρcyl : ∀ z : ℝ × (Fin d → ℝ), ρ (cylQ d z) = μ z := fun z =>
    periodic_eq_of_cubeQ_eq hper z.1 (cubeQ_cubeSecIco d (cubeQ d z.2)).symm
  have hρc : Continuous ρ := by
    refine ((cylQ_isOpenQuotientMap d).continuous_comp_iff).mp ?_
    have : ρ ∘ cylQ d = μ := funext hρcyl
    rw [this]
    exact hp.density_continuous
  have hρnn : ∀ z ∈ closedQ d T, 0 ≤ ρ z := fun z hz =>
    hp.density_nonneg z.1 _ hz.1.1 hz.1.2
  have hρ0 : ∀ x, ρ (0, x) = D.m₀ x := fun x => hp.density_initial _
  have hφT : ∀ x, (chalTest υ).toCylinder (T, x) = terminalValue D x := fun x => by
    rw [chalTest_toCylinder, terminalValue_ofChallenge]
    exact hp.value_terminal _
  obtain ⟨hF, hτρ, hρφ, hm₀a, hρb, hineq⟩ :=
    hvar ρ (chalTest υ) hρc.continuousOn hρnn hρ0 hφT
  set F : ℝ × UnitAddTorus (Fin d) → ℝ := fun z =>
    (ρ z - m z) * ((chalTest υ).timeDeriv z -
      D.H z (testGradient (chalTest υ) z) (Real.toNNReal (ρ z))) +
    ρ z * inner ℝ (D.G z (testGradient (chalTest υ) z) (Real.toNNReal (ρ z)))
      (testGradient (chalTest υ) z - g z) with hFdef
  have hF : Integrable F (cylinderMeasure d T) := hF
  -- the integrand of the challenge is `F ∘ cylQ` on the cell
  have hEq : ∀ᵐ z ∂(cylMeasure T d),
      viIntegrand Hc DpH (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i) μ υ z =
        F (cylQ d z) := by
    filter_upwards [ae_restrict_mem hS] with z hz
    have hz' : z ∈ Ioo 0 T ×ˢ cubeIco d := hz
    have hμ : 0 ≤ μ z := hp.density_nonneg z.1 z.2 hz'.1.1.le hz'.1.2.le
    have hsec : cylSecIco d (cylQ d z) = z := cylSecIco_cylQ_of_mem hz'
    have e3 : testGradient (chalTest υ) (cylQ d z) = WithLp.toLp 2 (υ.spaceGradient z) := by
      unfold testGradient
      congr 1
      funext i
      exact chalTest_spaceDeriv_cylQ υ i z
    have e5 : testGradient (chalTest υ) (cylQ d z) - g (cylQ d z) =
        WithLp.toLp 2 (υ.spaceGradient z - fun i => g (cylQ d z) i) := by
      rw [e3]
      ext i
      simp
    have eH : D.H (cylQ d z) (WithLp.toLp 2 (υ.spaceGradient z)) (Real.toNNReal (μ z)) =
        Hc z (υ.spaceGradient z) (μ z) := by
      change Hc (cylSecIco d (cylQ d z)) _ _ = _
      rw [hsec, Real.coe_toNNReal _ hμ]
    have eG : D.G (cylQ d z) (WithLp.toLp 2 (υ.spaceGradient z)) (Real.toNNReal (μ z)) =
        WithLp.toLp 2 (DpH z (υ.spaceGradient z) (μ z)) := by
      change WithLp.toLp 2 (DpH (cylSecIco d (cylQ d z)) _ _) = _
      rw [hsec, Real.coe_toNNReal _ hμ]
    simp only [viIntegrand, hFdef]
    rw [hρcyl, chalTest_timeDeriv_cylQ, e5, e3, eH, eG, ← dotProduct_eq_inner]
  have hFc : Integrable (fun z => F (cylQ d z)) (cylMeasure T d) :=
    (cylQ_integrable_iff (T := T) F).2 hF
  have hint : Integrable
      (viIntegrand Hc DpH (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i) μ υ)
      (cylMeasure T d) := hFc.congr (hEq.mono fun z hz => hz.symm)
  refine ⟨hint.aestronglyMeasurable, hint.neg.pos_part, fun _ => ?_⟩
  -- the terms of the inequality
  have t1 : (∫ z, viIntegrand Hc DpH (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i) μ υ z
      ∂(cylMeasure T d)) = ∫ z, F z ∂cylinderMeasure d T := by
    rw [integral_congr_ae hEq]
    exact cylQ_integral (T := T) F
  have t2 : integralSigned (signedToCube d τ) μ = ∫ᵛ z, ρ z ∂•τ := by
    rw [integral_signed_eq_jordan τ hτρ]
    unfold integralSigned signedToCube
    exact jordan_integral_map τ (measurableEmbedding_cylSecIco d) μ
  have t3 : (∫ z, μ z * υ.timeDeriv z ∂(cylMeasure T d)) =
      ∫ z, ρ z * (chalTest υ).timeDeriv z ∂cylinderMeasure d T := by
    rw [← cylQ_integral (T := T) (fun z => ρ z * (chalTest υ).timeDeriv z)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hρcyl, chalTest_timeDeriv_cylQ]
  have t4 : (∫ x, m₀ x * (υ (0, x) - a (cubeQ d x)) ∂cubeMeasure d) =
      ∫ x, D.m₀ x * ((chalTest υ).toCylinder (0, x) - a x) ∂torusMeasure d := by
    rw [← cubeQ_integral (fun x => D.m₀ x * ((chalTest υ).toCylinder (0, x) - a x))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : D.m₀ (cubeQ d x) = m₀ x := periodic_secIco_cubeQ hset.initial_periodic x
    have h2 : (chalTest υ).toCylinder (0, cubeQ d x) = υ (0, x) :=
      chalTest_toCylinder_cylQ υ (0, x)
    simp only [h1, h2]
  have t5 : (∫ x, μ (T, x) * (uT x - b (cubeQ d x)) ∂cubeMeasure d) =
      ∫ x, ρ (T, x) * (terminalValue D x - b x) ∂torusMeasure d := by
    rw [← cubeQ_integral (fun x => ρ (T, x) * (terminalValue D x - b x))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : ρ (T, cubeQ d x) = μ (T, x) := hρcyl (T, x)
    have h2 : terminalValue D (cubeQ d x) = uT x := by
      rw [terminalValue_ofChallenge]
      exact periodic_secIco_cubeQ hset.terminal_periodic x
    simp only [h1, h2]
  rw [t1, t2, t3, t4, t5]
  exact hineq

end

end Papers.GomesUcer2026
