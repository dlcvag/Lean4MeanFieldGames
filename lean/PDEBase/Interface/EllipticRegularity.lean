/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace
import PDEBase.Interface.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.PDE.Regularity.Classical

/-!
# Elliptic regularity interface to TauCeti

Thin interface layer re-exporting whole-space `H²`, interior `H²`, higher interior `H^{k+2}`,
and interior `C^∞` regularity theorems for weak solutions of second-order divergence-form
elliptic equations from TauCeti in `PDEBase.Elliptic`, corresponding to L. C. Evans,
*Partial Differential Equations*, 2nd ed., Section 6.3.1 (Theorems 1–3, pp. 327, 332, 334).

Existing shared abbreviations (`UniformlyEllipticOn`, `energyFormH1`, `IsWeakSolutionDirichlet`
in `PDEBase.Elliptic` and `W1p`, `W1p0`, `Wkp` in `AnalysisBase.Sobolev`) are imported from
`PDEBase.Interface.DirichletProblem` and `AnalysisBase.Interface.Sobolev.WholeSpace`. Boundary
regularity (Evans, Section 6.3.2, Theorems 4–5, pp. 334, 340) and interior `H²`/`H^{k+2}` norm
estimates on arbitrary open domains are absent from TauCeti.

## New abbreviations

* `PDEBase.Elliptic.matrixBilinearForm`: continuous bilinear form attached to a matrix (`ηᵀ A ξ`).
* `PDEBase.Elliptic.HasWeakLineDerivOn`: weak directional derivative predicate on an open set.
* `PDEBase.Elliptic.divMatrixGradient`: divergence of the constant-matrix conormal gradient.

## Main declarations

* `PDEBase.Elliptic.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith`: quantitative
  whole-space second-derivative `L²` estimate for Lipschitz uniformly elliptic coefficients
  (Theorem 1, p. 327, whole-space case).
* `PDEBase.Elliptic.exists_lowerOrder_eq_of_lipschitzWith`: whole-space `H²(ℝⁿ)` membership for
  Lipschitz uniformly elliptic coefficients (Theorem 1, p. 327, whole-space case).
* `PDEBase.Elliptic.exists_norm_le_hasWeakLineDerivOn_gradient`: quantitative whole-space
  second-derivative `L²` estimate for constant uniformly elliptic coefficients (Theorem 1, p. 327,
  whole-space constant-coefficient case).
* `PDEBase.Elliptic.exists_lowerOrder_eq`: whole-space `H²(ℝⁿ)` membership for constant uniformly
  elliptic coefficients (Theorem 1, p. 327, whole-space constant-coefficient case).
* `PDEBase.Elliptic.exists_lowerOrder_eq_restrictL`: interior `H²_loc` regularity for constant
  principal part and bounded `b, c ∈ L^∞` (Theorem 1, p. 327, membership only).
* `PDEBase.Elliptic.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn`: a weak derivative of a
  constant-coefficient weak solution solves the differentiated equation (Theorem 2, p. 332).
* `PDEBase.Elliptic.exists_value_eq_value_restrictL`: interior `H^{k+2}_loc` regularity for
  constant principal part, zero lower-order terms, and `F ∈ W^{k,2}` (Theorem 2, p. 332,
  membership only).
* `PDEBase.Elliptic.exists_contDiffOn_ae_eq`: interior `C^∞` smoothness for constant principal
  part, zero lower-order terms, and data locally in every `W^{k,2}` (Theorem 3, p. 334).
* `PDEBase.Elliptic.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero`: smooth classical
  representative of a homogeneous constant-coefficient weak solution (Theorem 3, p. 334).
* `PDEBase.Elliptic.divMatrixGradient_eq_sum_fderiv_fderiv_apply`: classical Hessian contraction
  formula for `divMatrixGradient` on `C²` functions.
-/

open MeasureTheory Set TopologicalSpace
open AnalysisBase.Sobolev (W1p W1p0 Wkp)
open scoped ContDiff Gradient InnerProductSpace NNReal

namespace PDEBase.Elliptic

noncomputable section

/-- **Pointwise matrix bilinear form** (`(η, ξ) ↦ ηᵀ A ξ`; upstream
`TauCeti.PDE.matrixBilinearForm`). Bundles a real matrix as a continuous bilinear map on
`EuclideanSpace ℝ n`. -/
abbrev matrixBilinearForm {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  TauCeti.PDE.matrixBilinearForm A

/-- **Weak directional derivative on an open set** (upstream `TauCeti.HasWeakLineDerivOn`).
States that `F` is complete, `u` and `u'` are locally integrable on `Omega` for `mu`, and the
distributional integration-by-parts identity holds in direction `v`. -/
abbrev HasWeakLineDerivOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (mu : Measure E) (Omega : Opens E) (u u' : E → F) (v : E) : Prop :=
  TauCeti.HasWeakLineDerivOn mu Omega u u' v

/-- **Divergence of the conormal gradient for a constant matrix** (`∑ i, ∂_i (A ∇ψ)_i`; upstream
`TauCeti.PDE.divMatrixGradient`). Equal to `∑ j, ∑ i, A j i * ∂_j ∂_i ψ` on `C²` functions. -/
abbrev divMatrixGradient {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (ψ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.PDE.divMatrixGradient A ψ x

/-- **Whole-space second-derivative `L²` estimate for Lipschitz coefficients** (Evans,
Section 6.3.1, Theorem 1, p. 327, whole-space case; upstream
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith`).
If `a` is uniformly elliptic on `ℝⁿ` with lower bound `lam > 0` and `x ↦ matrixBilinearForm (a x)`
is `K`-Lipschitz, then any weak solution `u ∈ H¹(ℝⁿ)` of `-div(a ∇u) = f` with `f ∈ L²(ℝⁿ)` has
weak directional second derivatives `∂_w ∂_y u ∈ L²(ℝⁿ)` obeying
`‖∂_w ∂_y u‖_{L²} ≤ ‖y‖ ‖w‖ (‖f‖_{L²} + K ‖∇u‖_{L²}) / lam`. -/
theorem exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith {ι : Type*} [Fintype ι]
    [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn Set.univ a lam Lam)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {f : Lp ℝ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)))}
    {u : W1p0 mu ⊤ 2} (hu : IsWeakSolutionDirichlet a 0 0 f u)
    (y w : EuclideanSpace ℝ ι) :
    ∃ G : Lp ℝ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))),
      ‖G‖ ≤ ‖y‖ * (‖w‖ * (‖f‖ + K * ‖TauCeti.W1p.gradient (u : W1p mu ⊤ 2)‖) / lam) ∧
        HasWeakLineDerivOn mu ⊤
          (fun x => ⟪TauCeti.W1p.gradient (u : W1p mu ⊤ 2) x, y⟫_ℝ) G w :=
  TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith
    ha hK hu y w

/-- **Whole-space `H²` regularity for Lipschitz coefficients** (Evans, Section 6.3.1, Theorem 1,
p. 327, whole-space case; upstream
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_lipschitzWith`). A weak solution
`u ∈ H¹(ℝⁿ)` of `-div(a ∇u) = f` with `f ∈ L²(ℝⁿ)` and Lipschitz uniformly elliptic `a` is the
first-order part of an element of `W^{2,2}(ℝⁿ)`. -/
theorem exists_lowerOrder_eq_of_lipschitzWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn Set.univ a lam Lam)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {f : Lp ℝ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)))}
    {u : W1p0 mu ⊤ 2} (hu : IsWeakSolutionDirichlet a 0 0 f u) :
    ∃ U : Wkp mu ⊤ 2 2, TauCeti.Wkp.lowerOrder 1 U = (u : W1p mu ⊤ 2) :=
  TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_lipschitzWith ha hK hu

/-- **Whole-space second-derivative `L²` estimate for constant coefficients** (Evans, Section 6.3.1,
Theorem 1, p. 327, whole-space constant-coefficient case; upstream
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient`). For constant
uniformly elliptic `A` with lower bound `lam > 0`, any weak solution `u ∈ H¹(ℝⁿ)` of
`-div(A ∇u) = f` satisfies `‖∂_w ∂_y u‖_{L²} ≤ ‖y‖ ‖w‖ ‖f‖_{L²} / lam`. -/
theorem exists_norm_le_hasWeakLineDerivOn_gradient {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {A : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {f : Lp ℝ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)))}
    {u : W1p0 mu ⊤ 2} (hu : IsWeakSolutionDirichlet (fun _ => A) 0 0 f u)
    (y w : EuclideanSpace ℝ ι) :
    ∃ G : Lp ℝ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))),
      ‖G‖ ≤ ‖y‖ * (‖w‖ * ‖f‖ / lam) ∧
        HasWeakLineDerivOn mu ⊤
          (fun x => ⟪TauCeti.W1p.gradient (u : W1p mu ⊤ 2) x, y⟫_ℝ) G w :=
  TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient hlam hA hu y w

/-- **Whole-space `H²` regularity for constant coefficients** (Evans, Section 6.3.1, Theorem 1,
p. 327, whole-space constant-coefficient case; upstream
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq`). Any weak solution `u ∈ H¹(ℝⁿ)` of
`-div(A ∇u) = f` for constant uniformly elliptic `A` and `f ∈ L²(ℝⁿ)` lies in `W^{2,2}(ℝⁿ)`. -/
theorem exists_lowerOrder_eq {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {A : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {f : Lp ℝ 2 (mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)))}
    {u : W1p0 mu ⊤ 2} (hu : IsWeakSolutionDirichlet (fun _ => A) 0 0 f u) :
    ∃ U : Wkp mu ⊤ 2 2, TauCeti.Wkp.lowerOrder 1 U = (u : W1p mu ⊤ 2) :=
  TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq hlam hA hu

/-- **Interior `H²` regularity for a constant principal coefficient** (Evans, Section 6.3.1,
Theorem 1, p. 327; upstream `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL`).
For constant uniformly elliptic `A`, `b, c ∈ L^∞(Omega)`, `f ∈ L²(Omega)`, and a weak solution
`u ∈ H¹(Omega)` of `-div(A ∇u) + ⟨b, ∇u⟩ + c u = f`, the restriction of `u` to every open `V`
with compact `closure V ⊆ Omega` is the first-order part of an element of `W^{2,2}(V)`. States
membership only, without the interior `H²(V)` norm estimate. -/
theorem exists_lowerOrder_eq_restrictL {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * TauCeti.W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 2, TauCeti.Wkp.lowerOrder 1 U =
      TauCeti.W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u :=
  TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL hlam hA hb hc hu hV hVΩ

/-- **A weak derivative of a constant-coefficient weak solution solves the differentiated
equation** (Evans, Section 6.3.1, Theorem 2, p. 332, inductive equation step; upstream
`TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn`). If `u` satisfies
`a(u, v) = ∫ f v` with constant `A` and has weak derivative `d ∈ H¹(Omega)` while `f` has weak
derivative `g ∈ L²(Omega)` in direction `e`, then `d` satisfies `a(d, v) = ∫ g v` on `Omega`. -/
theorem energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} {f g : Lp ℝ 2 (mu.restrict Omega)} {u d : W1p mu Omega 2}
    {e : EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * TauCeti.W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hd : HasWeakLineDerivOn mu Omega (TauCeti.W1p.value u) (TauCeti.W1p.value d) e)
    (hf : HasWeakLineDerivOn mu Omega f g e) (v : W1p0 mu Omega 2) :
    energyFormH1 (fun _ => A) 0 0 d (v : W1p mu Omega 2) =
      ∫ x in Omega, g x * TauCeti.W1p.value (v : W1p mu Omega 2) x ∂mu :=
  TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn hu hd hf v

/-- **Higher interior `H^{k+2}` regularity for a constant principal coefficient** (Evans,
Section 6.3.1, Theorem 2, p. 332; upstream
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL`). For constant uniformly
elliptic `A`, zero lower-order terms `b = 0`, `c = 0`, `F ∈ W^{k,2}(Omega)`, and a weak solution
`u ∈ H¹(Omega)` of `-div(A ∇u) = F`, the restriction of `u` to every open `V` with compact
`closure V ⊆ Omega` is the value of an element of `W^{k+2,2}(V)`. States membership only, without
the interior `H^{k+2}(V)` norm estimate. -/
theorem exists_value_eq_value_restrictL {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ)) (k : ℕ)
    {F : Wkp mu Omega 2 k} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 (fun _ => A) 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, TauCeti.Wkp.value k F x * TauCeti.W1p.value (v : W1p mu Omega 2) x ∂mu)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ U : Wkp mu V 2 (k + 2), TauCeti.Wkp.value (k + 2) U =
      TauCeti.W1p.value
        (TauCeti.W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u) :=
  TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL hlam hA k hu hV hVΩ

/-- **Infinite differentiability in the interior for a constant principal coefficient** (Evans,
Section 6.3.1, Theorem 3, p. 334; upstream
`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq`). For constant uniformly elliptic `A`,
zero lower-order terms `b = 0`, `c = 0`, Lebesgue measure `volume`, and data `f` lying locally in
`W^{k,2}` for every `k`, any weak solution `u ∈ H¹(Omega)` of `-div(A ∇u) = f` agrees almost
everywhere on `Omega` with a function in `C^∞(Omega)`. -/
theorem exists_contDiffOn_ae_eq {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ x ∈ Omega, ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∀ k, ∃ F : Wkp volume V 2 k,
      (TauCeti.Wkp.value k F : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (V : Set _)] f)
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ => A) 0 0 u (v : W1p volume Omega 2) =
      ∫ x in Omega, f x * TauCeti.W1p.value (v : W1p volume Omega 2) x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) g Omega ∧
      (TauCeti.W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g :=
  TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq hlam hA hf hu

/-- **Smooth classical representative of a homogeneous weak solution** (Evans, Section 6.3.1,
Theorem 3, p. 334, homogeneous case; upstream
`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero`). For
constant uniformly elliptic `A`, any weak solution `u ∈ H¹(Omega)` of `-div(A ∇u) = 0` has a
smooth representative `g ∈ C^∞(Omega)` whose classical gradient agrees almost everywhere with the
weak gradient of `u` and which satisfies `divMatrixGradient A g x = 0` everywhere on `Omega`. -/
theorem exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero {ι : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ => A) 0 0 u (v : W1p volume Omega 2) = 0) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) g Omega ∧
      TauCeti.W1p.value u =ᵐ[volume.restrict Omega] g ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict Omega] ∇ g ∧
      ∀ x ∈ Omega, divMatrixGradient A g x = 0 :=
  TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero
    hlam hA hu

/-- **Classical Hessian formula for `divMatrixGradient`** (Evans, Section 6.3.1, p. 327; upstream
`TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply`). On an open set `Omega`, for any
`C²` function `g`, `divMatrixGradient A g x` equals the contraction of `A` against the iterated
directional derivatives `∂_j ∂_i g(x)`. -/
theorem divMatrixGradient_eq_sum_fderiv_fderiv_apply {ι : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ContDiffOn ℝ 2 g Omega) {x : EuclideanSpace ℝ ι} (hx : x ∈ Omega) :
    divMatrixGradient A g x = ∑ j, ∑ i, A j i *
      fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ i)) x
        (EuclideanSpace.basisFun ι ℝ j) :=
  TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply hg hx

end

end PDEBase.Elliptic
