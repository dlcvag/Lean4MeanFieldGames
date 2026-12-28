/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace
import TauCeti.Analysis.PDE.Regularity.Hessian.Lp
import TauCeti.Analysis.PDE.Regularity.Hessian.ConstantCoefficient
import TauCeti.Analysis.PDE.Regularity.Hessian.Sobolev
import TauCeti.Analysis.PDE.Regularity.Hessian.VariableCoefficient
import TauCeti.Analysis.PDE.Regularity.Hessian.Localization

/-!
# Calderón–Zygmund `Lᵖ` Hessian estimates interface to TauCeti

Thin interface layer re-exporting whole-space, constant-coefficient, small-oscillation, and
localized interior `Lᵖ` Hessian estimates for nondivergence second-order elliptic operators
from TauCeti in `PDEBase.Elliptic`, corresponding to D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order* (2001), Theorem 9.9 (p. 230),
Sections 9.4–9.5, and Theorem 9.11 (p. 235).

All statements require dimension `n ≥ 3` (`hn : 3 ≤ n`), inherited from TauCeti's Newtonian-kernel
representation of the singular integral operator `∂ᵢ ∂ⱼ Δ⁻¹`.

## Main declarations

* `PDEBase.Elliptic.calderon_zygmund_hessian_schwartz` and
  `PDEBase.Elliptic.calderon_zygmund_hessian_schwartz_real`: whole-space Calderón–Zygmund bound
  `‖D²u‖_p ≤ C ‖Δu‖_p` for Schwartz functions.
* `PDEBase.Elliptic.calderon_zygmund_hessian_constCoeff_schwartz` and
  `PDEBase.Elliptic.calderon_zygmund_hessian_constCoeff_schwartz_real`: constant-coefficient
  bound `‖D²u‖_p ≤ (C / λ) ‖∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu‖_p` for Schwartz functions.
* `PDEBase.Elliptic.calderon_zygmund_hessian_constCoeff_w2p`: constant-coefficient bound in
  `W^{2,p}(ℝⁿ)`.
* `PDEBase.Elliptic.calderon_zygmund_hessian_smallOsc_w2p`: whole-space `W^{2,p}(ℝⁿ)` estimate
  for coefficients of small oscillation supported in a closed set.
* `PDEBase.Elliptic.calderon_zygmund_hessian_localized_w2p`: localized interior `W^{2,p}(Ω)`
  estimate for coefficients of small oscillation with a smooth cutoff.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal SchwartzMap

namespace PDEBase.Elliptic

/-- **Calderón–Zygmund `Lᵖ` Hessian estimate for Hilbert-space-valued Schwartz functions**
(Gilbarg–Trudinger, Theorem 9.9, p. 230; upstream
`TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian`). For `n ≥ 3` and `1 < p < ∞`,
there exists `C : ℝ≥0` such that `‖D²u‖_{Lᵖ} ≤ C ‖Δu‖_{Lᵖ}` for every Schwartz function `u`
on `ℝⁿ` valued in a complex Hilbert space `F`. -/
theorem calderon_zygmund_hessian_schwartz
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), F),
      eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume ≤
        C * eLpNorm (⇑(Δ u : 𝓢(EuclideanSpace ℝ (Fin n), F))) p volume :=
  TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian hn hp hp_top

/-- **Calderón–Zygmund `Lᵖ` Hessian estimate for real Schwartz functions** (Gilbarg–Trudinger,
Theorem 9.9, p. 230; upstream
`TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real`). For `n ≥ 3` and
`1 < p < ∞`, there exists `C : ℝ≥0` such that `‖D²u‖_{Lᵖ} ≤ C ‖Δu‖_{Lᵖ}` for every real
Schwartz function `u` on `ℝⁿ`. -/
theorem calderon_zygmund_hessian_schwartz_real
    {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume ≤
        C * eLpNorm (⇑(Δ u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))) p volume :=
  TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian_real hn hp hp_top

/-- **Constant-coefficient Calderón–Zygmund `Lᵖ` Hessian estimate for Hilbert-space-valued
Schwartz functions** (Gilbarg–Trudinger, Sections 6.1 and 9.5; upstream
`TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv`). For `n ≥ 3`
and `1 < p < ∞`, there exists `C : ℝ≥0` depending only on `n`, `p`, and `F` such that for every
matrix `A` with `λ ‖ξ‖² ≤ ξᵀ A ξ` (`λ > 0`), `‖D²u‖_{Lᵖ} ≤ (C / λ) ‖∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu‖_{Lᵖ}`. -/
theorem calderon_zygmund_hessian_constCoeff_schwartz
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
        ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), F),
          eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume ≤
            ENNReal.ofReal (C / lam) * eLpNorm (fun x => ∑ i, ∑ j, A i j •
              fderiv ℝ (fderiv ℝ ⇑u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
                p volume :=
  TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv hn hp hp_top

/-- **Constant-coefficient Calderón–Zygmund `Lᵖ` Hessian estimate for real Schwartz functions**
(Gilbarg–Trudinger, Sections 6.1 and 9.5; upstream
`TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv_real`). For
`n ≥ 3` and `1 < p < ∞`, there exists `C : ℝ≥0` depending only on `n` and `p` such that for every
matrix `A` with `λ ‖ξ‖² ≤ ξᵀ A ξ` (`λ > 0`), `‖D²u‖_{Lᵖ} ≤ (C / λ) ‖∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu‖_{Lᵖ}`. -/
theorem calderon_zygmund_hessian_constCoeff_schwartz_real
    {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
        ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
          eLpNorm (iteratedFDeriv ℝ 2 ⇑u) p volume ≤
            ENNReal.ofReal (C / lam) * eLpNorm (fun x => ∑ i, ∑ j, A i j •
              fderiv ℝ (fderiv ℝ ⇑u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
                p volume :=
  TauCeti.PDE.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_sum_smul_fderiv_fderiv_real hn hp hp_top

/-- **Constant-coefficient Calderón–Zygmund estimate in `W^{2,p}(ℝⁿ)`** (Gilbarg–Trudinger,
Theorem 9.9 and Section 9.4, pp. 230–234; upstream
`TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq`). For `n ≥ 3` and
`1 < p < ∞`, there exists `C : ℝ≥0` depending only on `n` and `p` such that every
`u ∈ W^{2,p}(ℝⁿ)` with `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` a.e. obeys `‖D²u‖_{Lᵖ} ≤ (C / λ) ‖f‖_{Lᵖ}`. -/
theorem calderon_zygmund_hessian_constCoeff_w2p
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))),
        (∀ᵐ x, ∑ i, ∑ j, A i j *
          ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ ≤ C / lam * ‖f‖ :=
  TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq hn hp hp_top

/-- **Whole-space `W^{2,p}(ℝⁿ)` estimate for coefficients of small oscillation**
(Gilbarg–Trudinger, proof of Theorem 9.11, p. 235; upstream
`TauCeti.PDE.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq_of_abs_sub_le`). For
`n ≥ 3` and `1 < p < ∞`, there exist `C : ℝ≥0` and `δ > 0` depending only on `n` and `p` such
that if `u ∈ W^{2,p}(ℝⁿ)` vanishes a.e. outside a closed set `s` and solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f`
a.e. with `|aᵢⱼ - Aᵢⱼ| ≤ ε ≤ δ λ` on `s`, then `‖D²u‖_{Lᵖ} ≤ (C / λ) ‖f‖_{Lᵖ}`. -/
theorem calderon_zygmund_hessian_smallOsc_w2p
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {s : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}, IsClosed s → ε ≤ δ * lam →
        (∀ᵐ x, x ∈ s → ∀ i j, |a x i j - A i j| ≤ ε) →
      ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))),
        (∀ᵐ x, x ∉ s → TauCeti.Wkp.value 2 u x = 0) →
        (∀ᵐ x, ∑ i, ∑ j, a x i j *
          ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ ≤ C / lam * ‖f‖ :=
  TauCeti.PDE.exists_norm_iteratedGradient_le_mul_norm_of_sum_mul_inner_eq_of_abs_sub_le
    hn hp hp_top

/-- **Localized `W^{2,p}(Ω)` estimate for coefficients of small oscillation** (Gilbarg–Trudinger,
proof of Theorem 9.11, p. 235; upstream
`TauCeti.PDE.exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le`). For
`n ≥ 3` and `1 < p < ∞`, there exist `C : ℝ≥0` and `δ > 0` depending only on `n` and `p` such
that for any smooth cutoff `ζ` compactly supported in `Ω` with `‖∇ζ‖ ≤ M₁` and `‖D²ζ‖ ≤ M₂`,
measurable coefficients `a` with `|aᵢⱼ - Aᵢⱼ| ≤ ε ≤ δ λ` and `|aᵢⱼ| ≤ Λ` a.e. on
`tsupport ζ`, and `u ∈ W^{2,p}(Ω)` satisfying `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` a.e. on `Ω`,
`‖ζ D²u‖_{Lᵖ(Ω)} ≤ (C / λ) ‖ζ f‖_{Lᵖ(Ω)} +`
`(C n² Λ / λ + 1) (2 M₁ ‖∇u‖_{Lᵖ(Ω)} + M₂ ‖u‖_{Lᵖ(Ω)})`. -/
theorem calderon_zygmund_hessian_localized_w2p
    {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))} {zeta : EuclideanSpace ℝ (Fin n) → ℝ}
        {M₁ M₂ : ℝ}, ContDiff ℝ ∞ zeta → HasCompactSupport zeta →
        tsupport zeta ⊆ Omega → (∀ x, ‖∇ zeta x‖ ≤ M₁) →
        (∀ x, ‖fderiv ℝ (∇ zeta) x‖ ≤ M₂) →
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ},
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        ε ≤ δ * lam → (∀ᵐ x, x ∈ tsupport zeta → ∀ i j, |a x i j - A i j| ≤ ε) → 0 ≤ Λ →
        (∀ᵐ x, x ∈ tsupport zeta → ∀ i j, |a x i j| ≤ Λ) →
      ∀ (u : AnalysisBase.Sobolev.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
        (∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))),
          ∑ i, ∑ j, a x i j *
            ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ = f x) →
        lpNorm (fun x => zeta x • TauCeti.Wkp.iteratedGradient 1 u x) p (volume.restrict Omega) ≤
          C / lam * lpNorm (fun x => zeta x * f x) p (volume.restrict Omega) +
            (C / lam * n ^ 2 * Λ + 1) *
              (2 * M₁ * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)‖ +
                M₂ * ‖TauCeti.Wkp.value 2 u‖) :=
  TauCeti.PDE.exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le
    hn hp hp_top

end PDEBase.Elliptic
