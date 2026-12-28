/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Interface.Sobolev.Interpolation

/-!
# Challenge: interior `W^{2,p}` estimates with continuous leading coefficients

Targets from `PDEBase.Elliptic.W2pContinuousCoefficients`: Gilbarg and Trudinger, *Elliptic
Partial Differential Equations of Second Order*, Theorem 9.11 (p. 235), for `n ≥ 3`, in a form
uniform over coefficients with a common modulus of continuity and for a fixed continuous leading
coefficient. Each statement is the proved one, with `sorry` for its proof.
-/

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDEBase.Elliptic

/-- **Uniform interior `W^{2,p}` estimate for nondivergence elliptic equations**
(Gilbarg–Trudinger, Theorem 9.11, p. 235). For `n ≥ 3`, `1 < p < ∞`, an open set `Ω ⊆ ℝⁿ`,
an interior subdomain `Ω' ⋐ Ω`, ellipticity lower bound `λ > 0`, coefficient bound `Λ ≥ 0`,
lower-order bounds `M_b, M_c ≥ 0`, and modulus of continuity `ω` (`ω(t) → 0` as `t → 0⁺`), there
is a constant `C ≥ 0` depending only on `n, p, λ, Λ, ω, M_b, M_c, Ω', Ω` such that every
`u ∈ W^{2,p}(Ω)` solving `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u = f` a.e. obeys
`‖u‖_{W^{2,p}(Ω')} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem interior_w2p_estimate_of_modulus
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega Omega' : Opens (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))))
    (hsub : closure (Omega' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {lam Lam Mb Mc : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    {modCont : ℝ → ℝ} (hmod : Filter.Tendsto modCont (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ∀ i j, |a x i j| ≤ Lam) →
        (∀ x ∈ closure (Omega' : Set (EuclideanSpace ℝ (Fin n))),
          ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
            ∀ i j, |a x i j - a y i j| ≤ modCont (dist x y)) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ Mc) →
        ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
          (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
            ∑ i, ∑ j, a x i j *
              ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ +
              ⟪b x, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ +
              c x * TauCeti.Wkp.value 2 u x = f x) →
          ‖AnalysisBase.Sobolev.wkp_restrictL (subset_closure.trans hsub) 2 u‖ ≤
            C * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
  sorry

/-- **Interior `W^{2,p}` estimate for nondivergence elliptic equations with continuous leading
coefficients** (Gilbarg–Trudinger, Theorem 9.11, p. 235). For `n ≥ 3`, `1 < p < ∞`, an open set
`Ω ⊆ ℝⁿ`, an interior subdomain `Ω' ⋐ Ω`, continuous leading coefficients `a` on `Ω` with uniform
lower ellipticity `λ > 0`, and essentially bounded measurable lower-order coefficients
`‖b‖_{L^∞(Ω)} ≤ M_b` and `‖c‖_{L^∞(Ω)} ≤ M_c`, there is a constant `C ≥ 0` depending only on
`n, p, λ, a, M_b, M_c, Ω', Ω` such that every `u ∈ W^{2,p}(Ω)` solving
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u + c u = f` a.e. obeys
`‖u‖_{W^{2,p}(Ω')} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖u‖_{Lᵖ(Ω)})`. -/
theorem interior_w2p_estimate_of_continuousOn
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega Omega' : Opens (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact (closure (Omega' : Set (EuclideanSpace ℝ (Fin n)))))
    (hsub : closure (Omega' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam Mb Mc : ℝ} (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hMc : 0 ≤ Mc)
    (ha_cont : ContinuousOn a (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (ha_ellip : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ},
        AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ Mb) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ Mc) →
        ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
          (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
            ∑ i, ∑ j, a x i j *
              ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ +
              ⟪b x, TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x⟫_ℝ +
              c x * TauCeti.Wkp.value 2 u x = f x) →
          ‖AnalysisBase.Sobolev.wkp_restrictL (subset_closure.trans hsub) 2 u‖ ≤
            C * (‖f‖ + ‖TauCeti.Wkp.value 2 u‖) := by
  sorry

end PDEBase.Elliptic

end
