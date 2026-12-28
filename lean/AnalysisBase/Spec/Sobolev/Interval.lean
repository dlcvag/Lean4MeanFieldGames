/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: first-order Sobolev spaces on an interval

Definitions only, with the private lemmas the definitions need in order to elaborate. This file
is part of the trusted specification layer. It follows Brezis 2011, Section 8.2, pp. 202–203.
The domain `I` is an open subset of `ℝ`, given as `I : TopologicalSpace.Opens ℝ`, as in Brezis.

## Main definitions

* `AnalysisBase.Sobolev.Interval.C1Test`: compactly supported `C¹` test functions on `ℝ` with
  topological support in `I`.
* `AnalysisBase.Sobolev.Interval.testPairing`: integration against a continuous compactly
  supported function, as a continuous linear functional on `L^p(I)`.
* `AnalysisBase.Sobolev.Interval.Ambient`: `L^p(I) ×₁ L^p(I)` with the sum norm.
* `AnalysisBase.Sobolev.Interval.weakDerivGraph` and `AnalysisBase.Sobolev.Interval.W1p`: the
  weak-derivative graph in the ambient space, which is `W^{1,p}(I)` with the norm
  `‖u‖_{L^p(I)} + ‖u'‖_{L^p(I)}`.
* `AnalysisBase.Sobolev.Interval.value` and `AnalysisBase.Sobolev.Interval.weakDeriv`: the
  projections of `W^{1,p}(I)` onto its function and weak-derivative classes.
* `AnalysisBase.Sobolev.Interval.H1Ambient`, `AnalysisBase.Sobolev.Interval.h1Graph` and
  `AnalysisBase.Sobolev.Interval.H1`: the Hilbert space `H¹(I) = W^{1,2}(I)`, with
  `AnalysisBase.Sobolev.Interval.H1.value`, `AnalysisBase.Sobolev.Interval.H1.weakDeriv` and the
  equivalence `AnalysisBase.Sobolev.Interval.H1.equivW1p` with `W^{1,2}(I)`.
* `AnalysisBase.Sobolev.IntervalJet`: the jet space `L^p(I) ×₁ L^p(I)` of
  `AnalysisBase.Sobolev.IntervalDual`.
* `AnalysisBase.Sobolev.intervalSobolevGraph` and `AnalysisBase.Sobolev.intervalSobolevZero`: the
  subspaces `W^{1,p}(I)` and `W_0^{1,p}(I)` of the jet space (Brezis, Sections 8.2 and 8.3).
-/

open MeasureTheory Set Filter Topology
open TopologicalSpace (Opens)
open scoped ENNReal

namespace AnalysisBase.Sobolev.Interval

noncomputable section

/-- A compactly supported `C¹` test function on `ℝ` with topological support contained in `I`
(Brezis, Section 8.2, p. 202). -/
structure C1Test (I : Opens ℝ) where
  /-- The underlying test function on `ℝ`. -/
  toFun : ℝ → ℝ
  /-- Continuous differentiability of order `1` on `ℝ`. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- Compact topological support in `ℝ`. -/
  hasCompactSupport : HasCompactSupport toFun
  /-- Inclusion of the topological support in `I`. -/
  tsupport_subset : tsupport toFun ⊆ I

instance instCoeFunC1Test (I : Opens ℝ) : CoeFun (C1Test I) (fun _ => ℝ → ℝ) :=
  ⟨C1Test.toFun⟩

private theorem C1Test.continuous {I : Opens ℝ} (φ : C1Test I) : Continuous φ :=
  φ.contDiff.continuous

private theorem C1Test.continuous_deriv {I : Opens ℝ} (φ : C1Test I) : Continuous (deriv φ) :=
  φ.contDiff.continuous_deriv_one

private theorem C1Test.hasCompactSupport_deriv {I : Opens ℝ} (φ : C1Test I) :
    HasCompactSupport (deriv φ) :=
  φ.hasCompactSupport.deriv

/-- Integration against a continuous compactly supported function as a continuous linear functional
on `Lp ℝ p (volume.restrict (I : Set ℝ))` for any `1 ≤ p ≤ ∞`. -/
def testPairing {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Lp ℝ p (volume.restrict (I : Set ℝ)) →L[ℝ] ℝ :=
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (I : Set ℝ)) p q).flip
    ((hψ_cont.memLp_of_hasCompactSupport (μ := volume.restrict (I : Set ℝ)) (p := q)
      hψ_supp).toLp ψ)

/-- Ambient product `L^p(I) ×₁ L^p(I)` equipped with the `ℓ¹` sum norm `‖u‖_{L^p} + ‖g‖_{L^p}`
(Brezis, Section 8.2, p. 203). -/
abbrev Ambient (I : Opens ℝ) (p : ℝ≥0∞) :=
  WithLp 1 (Lp ℝ p (volume.restrict (I : Set ℝ)) × Lp ℝ p (volume.restrict (I : Set ℝ)))

/-- The weak-derivative graph in `L^p(I) ×₁ L^p(I)`, defined as the common kernel of all `C_c¹(I)`
weak-test functionals (Brezis, Section 8.2, pp. 202–204). -/
def weakDerivGraph (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (Ambient I p) :=
  ⨅ φ : C1Test I,
    ((testPairing φ.continuous_deriv φ.hasCompactSupport_deriv).comp
        (WithLp.fstL 1 ℝ (Lp ℝ p (volume.restrict (I : Set ℝ)))
            (Lp ℝ p (volume.restrict (I : Set ℝ)))) +
      (testPairing φ.continuous φ.hasCompactSupport).comp
        (WithLp.sndL 1 ℝ (Lp ℝ p (volume.restrict (I : Set ℝ)))
            (Lp ℝ p (volume.restrict (I : Set ℝ))))).ker

/-- The first-order Sobolev space `W^{1,p}(I)` (`1 ≤ p ≤ ∞`) with norm
`‖u‖_{W^{1,p}} = ‖u‖_{L^p(I)} + ‖u'‖_{L^p(I)}` (Brezis, Section 8.2, pp. 202–203). -/
abbrev W1p (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := weakDerivGraph I p

/-- Continuous linear projection onto the `L^p(I)` function class (Brezis, Section 8.2, p. 202). -/
def value {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p I p →L[ℝ] Lp ℝ p (volume.restrict (I : Set ℝ)) :=
  (WithLp.fstL 1 ℝ (Lp ℝ p (volume.restrict (I : Set ℝ)))
      (Lp ℝ p (volume.restrict (I : Set ℝ)))).comp
    (weakDerivGraph I p).subtypeL

/-- Continuous linear projection onto the `L^p(I)` weak derivative class
(Brezis, Section 8.2, p. 202). -/
def weakDeriv {I : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p I p →L[ℝ] Lp ℝ p (volume.restrict (I : Set ℝ)) :=
  (WithLp.sndL 1 ℝ (Lp ℝ p (volume.restrict (I : Set ℝ)))
      (Lp ℝ p (volume.restrict (I : Set ℝ)))).comp
    (weakDerivGraph I p).subtypeL

/-- Ambient `L²(I) ×₂ L²(I)` product equipped with the Hilbert inner product
`⟪u₁, v₁⟫_{L²} + ⟪u₂, v₂⟫_{L²}` and norm `√(‖u₁‖² + ‖u₂‖²)` (Brezis, Section 8.2, p. 203). -/
abbrev H1Ambient (I : Opens ℝ) :=
  WithLp 2 (Lp ℝ 2 (volume.restrict (I : Set ℝ)) × Lp ℝ 2 (volume.restrict (I : Set ℝ)))

private def h1AmbientEquiv (I : Opens ℝ) : H1Ambient I ≃L[ℝ] Ambient I 2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 (volume.restrict (I : Set ℝ))) (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).trans
    (WithLp.prodContinuousLinearEquiv 1 ℝ
      (Lp ℝ 2 (volume.restrict (I : Set ℝ))) (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).symm

/-- Closed weak-derivative graph in `L²(I) ×₂ L²(I)` defining the Hilbert space `H¹(I)`
(Brezis, Section 8.2, p. 203). -/
def h1Graph (I : Opens ℝ) : Submodule ℝ (H1Ambient I) :=
  (weakDerivGraph I 2).comap
    ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (Lp ℝ 2 (volume.restrict (I : Set ℝ))) (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).trans
      (WithLp.prodContinuousLinearEquiv 1 ℝ
        (Lp ℝ 2 (volume.restrict (I : Set ℝ)))
        (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).symm).toLinearMap

/-- The Hilbert Sobolev space `H¹(I) = W^{1,2}(I)` equipped with the scalar product
`⟪u, v⟫_{H¹} = ∫_I (u v + u' v')` and associated norm `√(‖u‖_{L²}² + ‖u'‖_{L²}²)`
(Brezis, Section 8.2, pp. 202–203). -/
abbrev H1 (I : Opens ℝ) := h1Graph I

/-- Continuous linear projection from `H¹(I)` onto the `L²(I)` function class
(Brezis, Section 8.2, p. 203). -/
def H1.value {I : Opens ℝ} : H1 I →L[ℝ] Lp ℝ 2 (volume.restrict (I : Set ℝ)) :=
  (WithLp.fstL 2 ℝ (Lp ℝ 2 (volume.restrict (I : Set ℝ)))
      (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).comp
    (h1Graph I).subtypeL

/-- Continuous linear projection from `H¹(I)` onto the `L²(I)` weak derivative class
(Brezis, Section 8.2, p. 203). -/
def H1.weakDeriv {I : Opens ℝ} : H1 I →L[ℝ] Lp ℝ 2 (volume.restrict (I : Set ℝ)) :=
  (WithLp.sndL 2 ℝ (Lp ℝ 2 (volume.restrict (I : Set ℝ)))
      (Lp ℝ 2 (volume.restrict (I : Set ℝ)))).comp
    (h1Graph I).subtypeL

/-- Canonical continuous linear equivalence identifying `H¹(I)` (with its Hilbert norm) and
`W^{1,2}(I)` (with its sum norm), preserving function and weak-derivative classes
(Brezis, Section 8.2, pp. 202–203). -/
def H1.equivW1p (I : Opens ℝ) : H1 I ≃L[ℝ] W1p I 2 where
  toFun u := ⟨h1AmbientEquiv I u.val, u.property⟩
  invFun v := ⟨(h1AmbientEquiv I).symm v.val, by
    change h1AmbientEquiv I ((h1AmbientEquiv I).symm v.val) ∈ weakDerivGraph I 2
    rw [(h1AmbientEquiv I).apply_symm_apply v.val]
    exact v.property⟩
  left_inv u := Subtype.ext ((h1AmbientEquiv I).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((h1AmbientEquiv I).apply_symm_apply v.val)
  map_add' u v := Subtype.ext (map_add (h1AmbientEquiv I) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (h1AmbientEquiv I) c u.val)
  continuous_toFun :=
    ((h1AmbientEquiv I).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((h1AmbientEquiv I).symm.continuous.comp continuous_subtype_val).subtype_mk _)

end

end AnalysisBase.Sobolev.Interval

noncomputable section

namespace AnalysisBase.Sobolev

/-- Ambient value-derivative jet space `L^p(I) × L^p(I)` equipped with the `ℓ¹` sum norm
`‖x‖ = ‖x.fst‖ + ‖x.snd‖` (`Brezis`, Section 8.2, p. 203). -/
abbrev IntervalJet (I : Opens ℝ) (p : ℝ≥0∞) : Type :=
  WithLp 1 (Lp ℝ p (volume.restrict (I : Set ℝ)) × Lp ℝ p (volume.restrict (I : Set ℝ)))


private lemma memLp_restrict_of_continuous_hasCompactSupport {I : Set ℝ} {q : ℝ≥0∞}
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    MemLp ψ q (volume.restrict (I : Set ℝ)) :=
  (hψ.memLp_of_hasCompactSupport hsupp (p := q) (μ := volume)).restrict I

private lemma integrable_mul_of_continuous_hasCompactSupport {I : Set ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : Lp ℝ p (volume.restrict (I : Set ℝ))) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun t => u t * ψ t) (volume.restrict (I : Set ℝ)) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  exact (Lp.memLp u).integrable_mul
    (memLp_restrict_of_continuous_hasCompactSupport hψ hsupp (q := ENNReal.conjExponent p))

/-- First-order Sobolev weak-derivative graph `W^{1,p}(I)` (`Brezis`, Section 8.2, Definition,
pp. 202–203), realized as the linear subspace of `IntervalJet I p` satisfying integration by parts
against `C¹` functions with compact support contained in `I`. -/
def intervalSobolevGraph (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (IntervalJet I p) where
  carrier := {x : IntervalJet I p |
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ I →
      ∫ t in I, x.fst t * deriv φ t = -∫ t in I, x.snd t * φ t}
  zero_mem' := by
    intro φ _ _ _
    have h1 : (fun t => (0 : IntervalJet I p).fst t * deriv φ t) =ᵐ[volume.restrict (I : Set ℝ)]
        0 := by
      filter_upwards [Lp.coeFn_zero ℝ p (volume.restrict (I : Set ℝ))] with t ht
      change (0 : Lp ℝ p (volume.restrict (I : Set ℝ))) t * deriv φ t = 0
      rw [ht, Pi.zero_apply, zero_mul]
    have h2 : (fun t => (0 : IntervalJet I p).snd t * φ t) =ᵐ[volume.restrict (I : Set ℝ)] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ p (volume.restrict (I : Set ℝ))] with t ht
      change (0 : Lp ℝ p (volume.restrict (I : Set ℝ))) t * φ t = 0
      rw [ht, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    simp
  add_mem' := by
    intro x y hx hy φ hφ hsupp hsub
    have hφ_cont : Continuous φ := hφ.continuous
    have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
    have hdφ_supp : HasCompactSupport (deriv φ) := hsupp.deriv
    have h1 : (fun t => (x + y).fst t * deriv φ t) =ᵐ[volume.restrict (I : Set ℝ)]
        fun t => x.fst t * deriv φ t + y.fst t * deriv φ t := by
      filter_upwards [Lp.coeFn_add x.fst y.fst] with t ht
      change (x.fst + y.fst) t * deriv φ t = _
      rw [ht, Pi.add_apply, add_mul]
    have h2 : (fun t => (x + y).snd t * φ t) =ᵐ[volume.restrict (I : Set ℝ)]
        fun t => x.snd t * φ t + y.snd t * φ t := by
      filter_upwards [Lp.coeFn_add x.snd y.snd] with t ht
      change (x.snd + y.snd) t * φ t = _
      rw [ht, Pi.add_apply, add_mul]
    rw [integral_congr_ae h1,
      integral_add (integrable_mul_of_continuous_hasCompactSupport x.fst hdφ_cont hdφ_supp)
        (integrable_mul_of_continuous_hasCompactSupport y.fst hdφ_cont hdφ_supp),
      integral_congr_ae h2,
      integral_add (integrable_mul_of_continuous_hasCompactSupport x.snd hφ_cont hsupp)
        (integrable_mul_of_continuous_hasCompactSupport y.snd hφ_cont hsupp),
      hx φ hφ hsupp hsub, hy φ hφ hsupp hsub, neg_add]
  smul_mem' := by
    intro c x hx φ hφ hsupp hsub
    have h1 : (fun t => (c • x).fst t * deriv φ t) =ᵐ[volume.restrict (I : Set ℝ)]
        fun t => c * (x.fst t * deriv φ t) := by
      filter_upwards [Lp.coeFn_smul c x.fst] with t ht
      change (c • x.fst) t * deriv φ t = _
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have h2 : (fun t => (c • x).snd t * φ t) =ᵐ[volume.restrict (I : Set ℝ)]
        fun t => c * (x.snd t * φ t) := by
      filter_upwards [Lp.coeFn_smul c x.snd] with t ht
      change (c • x.snd) t * φ t = _
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae h1, integral_const_mul, integral_congr_ae h2, integral_const_mul,
      hx φ hφ hsupp hsub, mul_neg]

/-- Zero-boundary Sobolev space `W_0^{1,p}(I)` (`Brezis`, Section 8.3, Definition, p. 217),
defined as the topological closure in `IntervalJet I p` of the linear span of jets of `C¹`
functions with compact support contained in `I`. -/
def intervalSobolevZero (I : Opens ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (IntervalJet I p) :=
  (Submodule.span ℝ
    {x : IntervalJet I p | ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ I ∧ (x.fst : ℝ → ℝ) =ᵐ[volume.restrict (I : Set ℝ)] φ ∧
      (x.snd : ℝ → ℝ) =ᵐ[volume.restrict (I : Set ℝ)] deriv φ}).topologicalClosure

end AnalysisBase.Sobolev

end
