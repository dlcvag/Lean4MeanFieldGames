/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.LipschitzGaussGreen
import AnalysisBase.Sobolev.LipschitzTraceTheorems

/-!
# Integration by parts with traces on bounded Lipschitz domains

For a bounded open `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary, conjugate exponents `1 ≤ p, q ≤ ∞`,
`u ∈ W^{1,p}(Ω)` and `v ∈ W^{1,q}(Ω)`,
`∫_Ω (∂_i u) v = -∫_Ω u ∂_i v + ∫_{∂Ω} (T u) (S v) ν_i dS`,
with `T`, `S` the trace operators and `ν` the outward unit normal (Evans and Gariepy, *Measure
Theory and Fine Properties of Functions*, revised ed., §4.3, Theorem 4.6(ii), for `v` of class
`C¹`; Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2, Theorem 2, for `u`, `v` of
class `C¹`).

For `1 < p < ∞` both sides are continuous in `(u, v)`, and test functions are dense in both spaces.
For `p = 1`, `v ∈ W^{1,∞}(Ω) ⊆ W^{1,2}(Ω)` and its two traces are the restriction of its Lipschitz
representative, so the case `p = 2` gives the identity for test functions `u`, and density in
`W^{1,1}(Ω)` gives it for all `u`. The case `p = ∞` is the case `p = 1` with `u`, `v` exchanged.

## Main results

* `integral_gradient_mul_value_eq`.
-/

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal Gradient InnerProductSpace Distributions

namespace AnalysisBase.Sobolev

open AnalysisBase.Domains

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- `∫ f g` is continuous in `f ∈ Lᵖ`, for `g ∈ L^q` with `p`, `q` conjugate. -/
theorem continuous_integral_mul_left {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (g : Lp ℝ q μ) :
    Continuous fun f : Lp ℝ p μ => ∫ x, f x * g x ∂μ := by
  have h : (fun f : Lp ℝ p μ => ∫ x, f x * g x ∂μ) =
      fun f => (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q f g := by
    funext f
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rfl
  rw [h]
  exact (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q).flip g).continuous

/-- `∫ (T u) g` is continuous in `u`, for continuous `T` into `Lᵖ`. -/
theorem continuous_integral_comp_mul {X α : Type*} [TopologicalSpace X] {m : MeasurableSpace α}
    {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {T : X → Lp ℝ p μ} (hT : Continuous T) (g : Lp ℝ q μ) :
    Continuous fun u => ∫ x, T u x * g x ∂μ :=
  (continuous_integral_mul_left (p := p) g).comp hT

/-- The `i`-th weak partial derivative, as a continuous linear map `W^{1,p}(Ω) → Lᵖ(Ω)`. -/
def partialL (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin (n + 1)) :
    W1p volume Ω p →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
  ((EuclideanSpace.proj i : Ambient (n + 1) →L[ℝ] ℝ).compLpL p
    (volume.restrict (Ω : Set (Ambient (n + 1))))).comp TauCeti.W1p.gradientL

theorem partialL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin (n + 1)) (u : W1p volume Ω p) :
    (partialL p i u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
      fun x => TauCeti.W1p.gradient u x i :=
  (EuclideanSpace.proj i : Ambient (n + 1) →L[ℝ] ℝ).coeFn_compLp (TauCeti.W1p.gradient u)

section Terms

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- `(∂_i u) v` is integrable on `Ω`. -/
theorem integrable_gradient_mul_value [p.HolderConjugate q] (u : W1p volume Ω p)
    (v : W1p volume Ω q) (i : Fin (n + 1)) :
    Integrable (fun x => TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
  (((Lp.memLp (partialL p i u)).ae_eq (partialL_ae i u)).integrable_mul
    (Lp.memLp (TauCeti.W1p.value v)) :)

/-- `u ∂_i v` is integrable on `Ω`. -/
theorem integrable_value_mul_gradient [p.HolderConjugate q] (u : W1p volume Ω p)
    (v : W1p volume Ω q) (i : Fin (n + 1)) :
    Integrable (fun x => TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i)
      (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
  ((Lp.memLp (TauCeti.W1p.value u)).integrable_mul
    ((Lp.memLp (partialL q i v)).ae_eq (partialL_ae i v)) :)

variable (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
  (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
  {ν : Ambient (n + 1) → Ambient (n + 1)}
  (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)

include hb hΩ hν

omit [Fact (1 ≤ q)] in
/-- `g ν_i` is in `L^q(∂Ω)` for `g ∈ L^q(∂Ω)`. -/
theorem memLp_mul_normal {g : Ambient (n + 1) → ℝ}
    (hg : MemLp g q (boundaryMeasure (Ω : Set (Ambient (n + 1))))) (i : Fin (n + 1)) :
    MemLp (fun x => g x * ν x i) q (boundaryMeasure (Ω : Set (Ambient (n + 1)))) := by
  have hm : Measurable fun x => ν x i :=
    (EuclideanSpace.proj i : Ambient (n + 1) →L[ℝ] ℝ).continuous.measurable.comp hν.1
  refine hg.of_le (hg.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [hν.ae_norm_eq_one hb hΩ] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le (ν x) i).trans hx.le)

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- `(T u) (S v) ν_i` is integrable on `∂Ω`. -/
theorem integrable_trace_mul_trace_mul_normal [p.HolderConjugate q]
    (f : Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1)))))
    (g : Lp ℝ q (boundaryMeasure (Ω : Set (Ambient (n + 1))))) (i : Fin (n + 1)) :
    Integrable (fun x => f x * g x * ν x i)
      (boundaryMeasure (Ω : Set (Ambient (n + 1)))) := by
  have h : Integrable (fun x => f x * (g x * ν x i))
      (boundaryMeasure (Ω : Set (Ambient (n + 1)))) :=
    ((Lp.memLp f).integrable_mul (memLp_mul_normal hb hΩ hν (Lp.memLp g) i) :)
  simpa only [mul_assoc] using h

variable {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
  {S : W1p volume Ω q →L[ℝ] Lp ℝ q (boundaryMeasure (Ω : Set (Ambient (n + 1))))}

set_option maxHeartbeats 1000000 in -- rewriting integrals of `Lᵖ` classes is slow here
/-- Both sides of the integration by parts formula are continuous in `u`. -/
theorem isClosed_setOf_green_left [p.HolderConjugate q] (v : W1p volume Ω q) (i : Fin (n + 1)) :
    IsClosed {u : W1p volume Ω p |
      ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x =
        -(∫ x in (Ω : Set (Ambient (n + 1))),
            TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i) +
          ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1)))} := by
  refine isClosed_eq ?_ (Continuous.add (Continuous.neg ?_) ?_)
  · have h : (fun u : W1p volume Ω p => ∫ x in (Ω : Set (Ambient (n + 1))),
        TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x) =
        fun u => ∫ x in (Ω : Set (Ambient (n + 1))), partialL p i u x * TauCeti.W1p.value v x := by
      funext u
      refine integral_congr_ae ?_
      filter_upwards [partialL_ae i u] with x hx
      rw [hx]
    rw [h]
    exact (continuous_integral_mul_left (p := p) (TauCeti.W1p.value v)).comp
      (partialL p i).continuous
  · have h : (fun u : W1p volume Ω p => ∫ x in (Ω : Set (Ambient (n + 1))),
        TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i) =
        fun u => ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u x * partialL q i v x := by
      funext u
      refine integral_congr_ae ?_
      filter_upwards [partialL_ae i v] with x hx
      rw [hx]
    rw [h]
    exact (continuous_integral_mul_left (p := p) (partialL q i v)).comp
      TauCeti.W1p.valueL.continuous
  · have hm := memLp_mul_normal hb hΩ hν (Lp.memLp (S v)) i
    have h : (fun u : W1p volume Ω p =>
        ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1)))) =
        fun u => ∫ x, T u x * hm.toLp _ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
      funext u
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, mul_assoc]
    rw [h]
    exact continuous_integral_comp_mul (p := p) T.continuous (hm.toLp _)

end Terms

/-! ### The formula -/

section Formula

variable (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
  (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
  {ν : Ambient (n + 1) → Ambient (n + 1)}
  (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)

include hb hΩ hν

omit hb hΩ hν in
/-- The formula with the two sides exchanged: the formula is symmetric in `u` and `v`. -/
theorem green_symm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    {S : W1p volume Ω q →L[ℝ] Lp ℝ q (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    {u : W1p volume Ω p} {v : W1p volume Ω q} {i : Fin (n + 1)}
    (h : ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x =
      -(∫ x in (Ω : Set (Ambient (n + 1))),
          TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i) +
        ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1)))) :
    ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.gradient v x i * TauCeti.W1p.value u x =
      -(∫ x in (Ω : Set (Ambient (n + 1))),
          TauCeti.W1p.value v x * TauCeti.W1p.gradient u x i) +
        ∫ x, S v x * T u x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  have e1 : ∫ x in (Ω : Set (Ambient (n + 1))),
      TauCeti.W1p.gradient v x i * TauCeti.W1p.value u x =
      ∫ x in (Ω : Set (Ambient (n + 1))),
        TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have e2 : ∫ x in (Ω : Set (Ambient (n + 1))),
      TauCeti.W1p.value v x * TauCeti.W1p.gradient u x i =
      ∫ x in (Ω : Set (Ambient (n + 1))),
        TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have e3 : ∫ x, S v x * T u x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) =
      ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [mul_comm (S v x)])
  rw [e1, e2, e3, h]
  ring

set_option maxHeartbeats 1000000 in -- rewriting integrals of `Lᵖ` classes is slow here
/-- The formula for two test functions. -/
theorem green_testToW1p {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T)
    {S : W1p volume Ω q →L[ℝ] Lp ℝ q (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hS : IsBoundaryTrace Ω q S)
    (φ ψ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ)) (i : Fin (n + 1)) :
    ∫ x in (Ω : Set (Ambient (n + 1))),
        TauCeti.W1p.gradient (testToW1p Ω p φ) x i * TauCeti.W1p.value (testToW1p Ω q ψ) x =
      -(∫ x in (Ω : Set (Ambient (n + 1))),
          TauCeti.W1p.value (testToW1p Ω p φ) x * TauCeti.W1p.gradient (testToW1p Ω q ψ) x i) +
        ∫ x, T (testToW1p Ω p φ) x * S (testToW1p Ω q ψ) x * ν x i
          ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  have hφ : ContDiff ℝ 1 (φ : Ambient (n + 1) → ℝ) := φ.contDiff.of_le (by exact_mod_cast le_top)
  have hψ : ContDiff ℝ 1 (ψ : Ambient (n + 1) → ℝ) := ψ.contDiff.of_le (by exact_mod_cast le_top)
  have hgrad : ∀ (f : Ambient (n + 1) → ℝ) (x : Ambient (n + 1)),
      (∇ f x) i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
    intro f x
    have h : ⟪∇ f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        fderiv ℝ f x (EuclideanSpace.single i 1) :=
      InnerProductSpace.toDual_symm_apply
    rw [← h, EuclideanSpace.inner_single_right]
    simp
  obtain ⟨a, ha⟩ : ∃ a : Ambient (n + 1) → ℝ,
      a = fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * ψ x := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : Ambient (n + 1) → ℝ,
      b = fun x => φ x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := ⟨_, rfl⟩
  have hac : Continuous a := by
    rw [ha]
    exact ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hψ.continuous
  have hbc : Continuous b := by
    rw [hb']
    exact hφ.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hint : ∀ g : Ambient (n + 1) → ℝ, Continuous g →
      IntegrableOn g (Ω : Set (Ambient (n + 1))) := fun g hg =>
    (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have h1 : ∫ x in (Ω : Set (Ambient (n + 1))),
      TauCeti.W1p.gradient (testToW1p Ω p φ) x i * TauCeti.W1p.value (testToW1p Ω q ψ) x =
      ∫ x in (Ω : Set (Ambient (n + 1))), a x := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_testToW1p_ae (Ω := Ω) (p := p) φ,
      value_testToW1p_ae (Ω := Ω) (p := q) ψ] with x e1 e2
    rw [e1, e2, hgrad, ha]
  have h2 : ∫ x in (Ω : Set (Ambient (n + 1))),
      TauCeti.W1p.value (testToW1p Ω p φ) x * TauCeti.W1p.gradient (testToW1p Ω q ψ) x i =
      ∫ x in (Ω : Set (Ambient (n + 1))), b x := by
    refine integral_congr_ae ?_
    filter_upwards [value_testToW1p_ae (Ω := Ω) (p := p) φ,
      gradient_testToW1p_ae (Ω := Ω) (p := q) ψ] with x e1 e2
    rw [e1, e2, hgrad, hb']
  have h3 : ∫ x, T (testToW1p Ω p φ) x * S (testToW1p Ω q ψ) x * ν x i
        ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) =
      ∫ x, (φ x * ψ x) * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
    refine integral_congr_ae ?_
    filter_upwards [hT _ _ φ.continuous.continuousOn (value_testToW1p_ae φ),
      hS _ _ ψ.continuous.continuousOn (value_testToW1p_ae ψ)] with x e1 e2
    rw [e1, e2]
  have hψφ : ContDiff ℝ 1 fun y => φ y * ψ y := hφ.mul hψ
  have hG : ∫ x in (Ω : Set (Ambient (n + 1))),
      fderiv ℝ (fun y => φ y * ψ y) x (EuclideanSpace.single i 1) =
      ∫ x, (φ x * ψ x) * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) :=
    (integral_fderiv_eq_integral_boundaryMeasure hb hΩ hν hψφ i).2.2
  have hprod : ∫ x in (Ω : Set (Ambient (n + 1))),
      fderiv ℝ (fun y => φ y * ψ y) x (EuclideanSpace.single i 1) =
      (∫ x in (Ω : Set (Ambient (n + 1))), a x) + ∫ x in (Ω : Set (Ambient (n + 1))), b x := by
    rw [← integral_add (hint a hac) (hint b hbc)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [fderiv_fun_mul (hφ.differentiable one_ne_zero x) (hψ.differentiable one_ne_zero x)]
    simp only [ha, hb', _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, h3, ← hG, hprod]
  ring

set_option maxHeartbeats 1000000 in -- rewriting integrals of `Lᵖ` classes is slow here
/-- The formula for finite exponents. -/
theorem green_of_ne_top {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T)
    {S : W1p volume Ω q →L[ℝ] Lp ℝ q (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hS : IsBoundaryTrace Ω q S)
    (u : W1p volume Ω p) (v : W1p volume Ω q) (i : Fin (n + 1)) :
    ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x =
      -(∫ x in (Ω : Set (Ambient (n + 1))),
          TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i) +
        ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have htest : ∀ (φ : 𝓓((⊤ : Opens (Ambient (n + 1))), ℝ)) (v : W1p volume Ω q),
      ∫ x in (Ω : Set (Ambient (n + 1))),
          TauCeti.W1p.gradient (testToW1p Ω p φ) x i * TauCeti.W1p.value v x =
        -(∫ x in (Ω : Set (Ambient (n + 1))),
            TauCeti.W1p.value (testToW1p Ω p φ) x * TauCeti.W1p.gradient v x i) +
          ∫ x, T (testToW1p Ω p φ) x * S v x * ν x i
            ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
    intro φ v
    refine (denseRange_testToW1p hb hΩ hq).induction_on v ?_ fun ψ => ?_
    · have hcl := isClosed_setOf_green_left hb hΩ hν (T := S) (S := T) (testToW1p Ω p φ) i
      have hsub : {v : W1p volume Ω q |
          ∫ x in (Ω : Set (Ambient (n + 1))),
              TauCeti.W1p.gradient (testToW1p Ω p φ) x i * TauCeti.W1p.value v x =
            -(∫ x in (Ω : Set (Ambient (n + 1))),
                TauCeti.W1p.value (testToW1p Ω p φ) x * TauCeti.W1p.gradient v x i) +
              ∫ x, T (testToW1p Ω p φ) x * S v x * ν x i
                ∂boundaryMeasure (Ω : Set (Ambient (n + 1)))} =
          {v : W1p volume Ω q |
          ∫ x in (Ω : Set (Ambient (n + 1))),
              TauCeti.W1p.gradient v x i * TauCeti.W1p.value (testToW1p Ω p φ) x =
            -(∫ x in (Ω : Set (Ambient (n + 1))),
                TauCeti.W1p.value v x * TauCeti.W1p.gradient (testToW1p Ω p φ) x i) +
              ∫ x, S v x * T (testToW1p Ω p φ) x * ν x i
                ∂boundaryMeasure (Ω : Set (Ambient (n + 1)))} :=
        Set.ext fun v => ⟨fun h => green_symm h, fun h => green_symm h⟩
      rw [hsub]
      exact hcl
    · exact green_testToW1p hb hΩ hν hT hS φ ψ i
  exact (denseRange_testToW1p hb hΩ hp).induction_on u
    (isClosed_setOf_green_left hb hΩ hν v i) fun φ => htest φ v

set_option maxHeartbeats 1000000 in -- rewriting integrals of `Lᵖ` classes is slow here
/-- The formula for `p = 1`, `q = ∞`. -/
theorem green_one_top
    {T : W1p volume Ω 1 →L[ℝ] Lp ℝ 1 (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω 1 T)
    {S : W1p volume Ω ⊤ →L[ℝ] Lp ℝ ⊤ (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hS : IsBoundaryTrace Ω ⊤ S)
    (u : W1p volume Ω 1) (v : W1p volume Ω ⊤) (i : Fin (n + 1)) :
    ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x =
      -(∫ x in (Ω : Set (Ambient (n + 1))),
          TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i) +
        ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  refine (denseRange_testToW1p hb hΩ ENNReal.one_ne_top).induction_on u
    (isClosed_setOf_green_left hb hΩ hν v i) fun φ => ?_
  obtain ⟨T₂, hT₂⟩ := exists_isBoundaryTrace hb hΩ (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨v₂, hval, hgr⟩ : ∃ v₂ : W1p volume Ω 2,
      ((TauCeti.W1p.value v₂ : Ambient (n + 1) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] TauCeti.W1p.value v) ∧
      ((TauCeti.W1p.gradient v₂ : Ambient (n + 1) → Ambient (n + 1))
        =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] TauCeti.W1p.gradient v) :=
    ⟨TauCeti.W1p.ofExponentLE le_top v, TauCeti.W1p.value_ofExponentLE_ae _ v,
      TauCeti.W1p.gradient_ofExponentLE_ae _ v⟩
  -- the two traces of `v` are its Lipschitz representative
  obtain ⟨C, hC⟩ := exists_continuous_ae_eq_value_top hb hΩ
  obtain ⟨f, hfc, hfae, -⟩ := hC v
  have hSf := hS v f hfc.continuousOn hfae
  have hT₂f := hT₂ v₂ f hfc.continuousOn (hval.trans hfae)
  have h := green_of_ne_top hb hΩ hν ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hT₂ hT₂
    (testToW1p Ω 2 φ) v₂ i
  have e1 : ∫ x in (Ω : Set (Ambient (n + 1))),
      TauCeti.W1p.gradient (testToW1p Ω 1 φ) x i * TauCeti.W1p.value v x =
      ∫ x in (Ω : Set (Ambient (n + 1))),
        TauCeti.W1p.gradient (testToW1p Ω 2 φ) x i * TauCeti.W1p.value v₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_testToW1p_ae (Ω := Ω) (p := 1) φ,
      gradient_testToW1p_ae (Ω := Ω) (p := 2) φ, hval] with x a b c
    rw [a, b, c]
  have e2 : ∫ x in (Ω : Set (Ambient (n + 1))),
      TauCeti.W1p.value (testToW1p Ω 1 φ) x * TauCeti.W1p.gradient v x i =
      ∫ x in (Ω : Set (Ambient (n + 1))),
        TauCeti.W1p.value (testToW1p Ω 2 φ) x * TauCeti.W1p.gradient v₂ x i := by
    refine integral_congr_ae ?_
    filter_upwards [value_testToW1p_ae (Ω := Ω) (p := 1) φ,
      value_testToW1p_ae (Ω := Ω) (p := 2) φ, hgr] with x a b c
    rw [a, b, c]
  have e3 : ∫ x, T (testToW1p Ω 1 φ) x * S v x * ν x i
        ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) =
      ∫ x, T₂ (testToW1p Ω 2 φ) x * T₂ v₂ x * ν x i
        ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
    refine integral_congr_ae ?_
    filter_upwards [hT _ _ φ.continuous.continuousOn (value_testToW1p_ae φ),
      hT₂ _ _ φ.continuous.continuousOn (value_testToW1p_ae φ), hSf, hT₂f] with x a b c d
    rw [a, b, c, d]
  rw [e1, e2, e3]
  exact h

/-- **Integration by parts with traces on a bounded Lipschitz domain**: for conjugate exponents
`1 ≤ p, q ≤ ∞`, trace operators `T`, `S`, an outward unit normal `ν`, `u ∈ W^{1,p}(Ω)` and
`v ∈ W^{1,q}(Ω)`, the three integrands are integrable and
`∫_Ω (∂_i u) v = -∫_Ω u ∂_i v + ∫_{∂Ω} (T u) (S v) ν_i dS`. -/
theorem integral_gradient_mul_value_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q]
    {T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hT : IsBoundaryTrace Ω p T)
    {S : W1p volume Ω q →L[ℝ] Lp ℝ q (boundaryMeasure (Ω : Set (Ambient (n + 1))))}
    (hS : IsBoundaryTrace Ω q S)
    (u : W1p volume Ω p) (v : W1p volume Ω q) (i : Fin (n + 1)) :
    Integrable (fun x => TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x)
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ∧
      Integrable (fun x => TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i)
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ∧
      Integrable (fun x => T u x * S v x * ν x i)
        (boundaryMeasure (Ω : Set (Ambient (n + 1)))) ∧
      ∫ x in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.gradient u x i * TauCeti.W1p.value v x =
        -(∫ x in (Ω : Set (Ambient (n + 1))),
            TauCeti.W1p.value u x * TauCeti.W1p.gradient v x i) +
          ∫ x, T u x * S v x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  refine ⟨integrable_gradient_mul_value u v i, integrable_value_mul_gradient u v i,
    integrable_trace_mul_trace_mul_normal hb hΩ hν (T u) (S v) i, ?_⟩
  have hpq : p⁻¹ + q⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
  by_cases hp : p = ⊤
  · have hq : q = 1 := by
      rw [hp, ENNReal.inv_top, zero_add] at hpq
      exact ENNReal.inv_eq_one.1 hpq
    subst hp hq
    exact green_symm (green_one_top hb hΩ hν hS hT v u i)
  by_cases hq : q = ⊤
  · have hp1 : p = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpq
      exact ENNReal.inv_eq_one.1 hpq
    subst hp1 hq
    exact green_one_top hb hΩ hν hT hS u v i
  exact green_of_ne_top hb hΩ hν hp hq hT hS u v i

end Formula

end AnalysisBase.Sobolev
