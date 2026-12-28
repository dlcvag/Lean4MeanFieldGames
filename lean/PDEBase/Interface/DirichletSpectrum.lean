/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Interface.DirichletProblem
import TauCeti.Analysis.PDE.Spectrum.Basic

/-!
# Dirichlet spectrum interface to TauCeti

Thin interface layer re-exporting the spectral theory of divergence-form symmetric elliptic
Dirichlet operators from TauCeti in `PDEBase.Elliptic`, corresponding to L. C. Evans,
*Partial Differential Equations*, 2nd ed., Section 6.2 (Theorem 5, p. 323) and Section 6.5
(Theorems 1 and 2, pp. 355–357).

## Main declarations

* `PDEBase.Elliptic.dirichletSolutionOperator`, `PDEBase.Elliptic.IsDirichletEigenvalue`,
  `PDEBase.Elliptic.firstDirichletEigenvalue`: upstream abbreviations for the solution operator on
  `L²(Ω)`, the Dirichlet eigenvalue predicate, and the principal (first) Dirichlet eigenvalue.
* `PDEBase.Elliptic.isDirichletEigenvalue_iff_setIntegral`,
  `PDEBase.Elliptic.isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const`: integral
  and homogeneous shifted-equation characterizations of Dirichlet eigenvalues (Definition, p. 323).
* `PDEBase.Elliptic.existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue`:
  solvability away from eigenvalues (Section 6.2, Theorem 5(i), p. 323, partial).
* `PDEBase.Elliptic.isCompactOperator_dirichletSolutionOperator`,
  `PDEBase.Elliptic.isSymmetric_dirichletSolutionOperator`,
  `PDEBase.Elliptic.inner_dirichletSolutionOperator_self_nonneg`,
  `PDEBase.Elliptic.isDirichletEigenvalue_iff_hasEigenvalue`,
  `PDEBase.Elliptic.pos_of_isDirichletEigenvalue`,
  `PDEBase.Elliptic.finiteDimensional_eigenspace_dirichletSolutionOperator`,
  `PDEBase.Elliptic.exists_hilbertBasis_forall_isDirichletEigenvalue`: compactness, symmetry,
  positivity, reciprocal spectrum, finite multiplicity, and orthonormal eigenbasis in `L²(Ω)`
  (Section 6.5, Theorem 1, pp. 355–356).
* `PDEBase.Elliptic.isDirichletEigenvalue_first`, `PDEBase.Elliptic.firstDirichletEigenvalue_pos`,
  `PDEBase.Elliptic.firstDirichletEigenvalue_le`,
  `PDEBase.Elliptic.firstDirichletEigenvalue_mul_norm_value_sq_le`,
  `PDEBase.Elliptic.isLeast_rayleighQuotient_firstDirichletEigenvalue`,
  `PDEBase.Elliptic.isGreatest_firstDirichletEigenvalue`: variational characterization of the
  first Dirichlet eigenvalue via the Rayleigh quotient (Section 6.5, Theorem 2, pp. 356–357).
-/

open Bornology MeasureTheory Module.End Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace PDEBase.Elliptic

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- **Solution operator of the Dirichlet problem on `L²(Ω)`** (Evans, Section 6.5.1, Proof of
Theorem 1, p. 355; upstream `TauCeti.PDE.dirichletSolutionOperator`). Maps `f ∈ L²(Ω)` to the
`L²(Ω)` value of the weak solution of `L u = f` in `Ω`, `u = 0` on `∂Ω`. -/
abbrev dirichletSolutionOperator {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    Lp ℝ 2 (mu.restrict Omega) →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
  TauCeti.PDE.dirichletSolutionOperator hcoeff hcoercive

/-- **Dirichlet eigenvalue of a divergence-form elliptic operator** (Evans, Section 6.2,
Definition, p. 323, and Section 6.5, eq. (1), p. 354; upstream
`TauCeti.PDE.IsDirichletEigenvalue`). Holds at `κ : ℝ` when some nonzero `u ∈ H¹₀(Ω)` satisfies
`energyFormH1 a b c u v = κ * ⟪value u, value v⟫_{L²}` for all `v ∈ H¹₀(Ω)`. -/
abbrev IsDirichletEigenvalue {ι : Type*} [Fintype ι] (mu : Measure (EuclideanSpace ℝ ι))
    [mu.IsAddHaarMeasure] (Omega : Opens (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : EuclideanSpace ℝ ι → ℝ) (kappa : ℝ) : Prop :=
  TauCeti.PDE.IsDirichletEigenvalue mu Omega a b c kappa

/-- **Principal (first) Dirichlet eigenvalue** (Evans, Section 6.5.1, Definition, p. 356;
upstream `TauCeti.PDE.firstDirichletEigenvalue`). Defined as the reciprocal operator norm
`‖dirichletSolutionOperator‖⁻¹` on `L²(Ω)`. -/
abbrev firstDirichletEigenvalue {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) : ℝ :=
  TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive

/-- **Integral characterization of a Dirichlet eigenvalue** (Evans, Section 6.2, Definition,
p. 323, and Section 6.5, eq. (1), p. 354; upstream
`TauCeti.PDE.isDirichletEigenvalue_iff_setIntegral`). -/
theorem isDirichletEigenvalue_iff_setIntegral {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (kappa : ℝ) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      ∃ u : TauCeti.W1p0 mu Omega 2, u ≠ 0 ∧ ∀ v : TauCeti.W1p0 mu Omega 2,
        energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
          kappa * ∫ x in Omega, TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu :=
  TauCeti.PDE.isDirichletEigenvalue_iff_setIntegral kappa

/-- **Homogeneous shifted-problem characterization of a Dirichlet eigenvalue** (Evans, Section 6.2,
Definition, p. 323; upstream
`TauCeti.PDE.isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const`). -/
theorem isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (kappa : ℝ) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      ∃ u : TauCeti.W1p0 mu Omega 2, u ≠ 0 ∧
        IsWeakSolutionDirichlet a b (fun x => c x - kappa) 0 u :=
  TauCeti.PDE.isDirichletEigenvalue_iff_exists_isWeakSolutionDirichlet_sub_const hcoeff kappa

/-- **Third existence theorem, solvability away from eigenvalues** (Evans, Section 6.2.3, Theorem 5,
p. 323, sufficiency half; upstream
`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue`). On a
bounded open domain `Ω`, if `κ` is not a Dirichlet eigenvalue of a bounded coercive operator
`(a, b, c)`, then `L u - κ u = f` admits a unique weak Dirichlet solution for every `f ∈ L²(Ω)`. -/
theorem existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue
    {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {kappa : ℝ}
    (hkappa : ¬ IsDirichletEigenvalue mu Omega a b c kappa) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : TauCeti.W1p0 mu Omega 2, IsWeakSolutionDirichlet a b (fun x => c x - kappa) f u :=
  TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_sub_const_of_not_isDirichletEigenvalue
    hcoeff hcoercive hOmega hkappa f

/-- **Compactness of the Dirichlet solution operator** (Evans, Section 6.5.1, Proof of Theorem 1,
Step 1, p. 355; upstream `TauCeti.PDE.isCompactOperator_dirichletSolutionOperator`). -/
theorem isCompactOperator_dirichletSolutionOperator {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) :
    IsCompactOperator (dirichletSolutionOperator hcoeff hcoercive) :=
  TauCeti.PDE.isCompactOperator_dirichletSolutionOperator hcoeff hcoercive hOmega

/-- **Symmetry of the Dirichlet solution operator** (Evans, Section 6.5.1, Proof of Theorem 1,
Step 2, pp. 355–356; upstream `TauCeti.PDE.isSymmetric_dirichletSolutionOperator`). -/
theorem isSymmetric_dirichletSolutionOperator {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Omega 2,
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
        energyFormH1 a b c (v : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2)) :
    LinearMap.IsSymmetric (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) :=
  TauCeti.PDE.isSymmetric_dirichletSolutionOperator hcoeff hcoercive hsymm

/-- **Nonnegativity of the Dirichlet solution operator** (Evans, Section 6.5.1, Proof of Theorem 1,
Step 3, p. 356; upstream `TauCeti.PDE.inner_dirichletSolutionOperator_self_nonneg`). -/
theorem inner_dirichletSolutionOperator_self_nonneg {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    0 ≤ ⟪f, dirichletSolutionOperator hcoeff hcoercive f⟫_ℝ :=
  TauCeti.PDE.inner_dirichletSolutionOperator_self_nonneg hcoeff hcoercive f

/-- **Reciprocal eigenvalue correspondence** (Evans, Section 6.5.1, Proof of Theorem 1, Step 3,
p. 356; upstream `TauCeti.PDE.isDirichletEigenvalue_iff_hasEigenvalue`). -/
theorem isDirichletEigenvalue_iff_hasEigenvalue {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ} (hkappa : kappa ≠ 0) :
    IsDirichletEigenvalue mu Omega a b c kappa ↔
      HasEigenvalue (dirichletSolutionOperator hcoeff hcoercive :
        Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) kappa⁻¹ :=
  TauCeti.PDE.isDirichletEigenvalue_iff_hasEigenvalue hcoeff hcoercive hkappa

/-- **Positivity of Dirichlet eigenvalues for coercive forms** (Evans, Section 6.5.1, Theorem 1(ii),
p. 355; upstream `TauCeti.PDE.pos_of_isDirichletEigenvalue`). -/
theorem pos_of_isDirichletEigenvalue {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ}
    (h : IsDirichletEigenvalue mu Omega a b c kappa) : 0 < kappa :=
  TauCeti.PDE.pos_of_isDirichletEigenvalue hcoeff hcoercive h

/-- **Finite multiplicity of Dirichlet eigenspaces** (Evans, Section 6.5.1, Theorem 1(ii), p. 355,
finite-multiplicity part via the compact solution operator; upstream
`TauCeti.PDE.finiteDimensional_eigenspace_dirichletSolutionOperator`). -/
theorem finiteDimensional_eigenspace_dirichletSolutionOperator {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {nu : ℝ} (hnu : nu ≠ 0) :
    FiniteDimensional ℝ (eigenspace (dirichletSolutionOperator hcoeff hcoercive :
      Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) nu) :=
  TauCeti.PDE.finiteDimensional_eigenspace_dirichletSolutionOperator hcoeff hcoercive hOmega hnu

/-- **Orthonormal basis of Dirichlet eigenfunctions in `L²(Ω)`** (Evans, Section 6.5.1,
Theorem 1(iii), p. 355; upstream `TauCeti.PDE.exists_hilbertBasis_forall_isDirichletEigenvalue`). On
a bounded open domain `Ω` with a bounded coercive symmetric energy form, `L²(Ω)` admits an
orthonormal basis of `H¹₀(Ω)` eigenfunctions with positive eigenvalues and a convergent spectral
expansion for `dirichletSolutionOperator`. -/
theorem exists_hilbertBasis_forall_isDirichletEigenvalue {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Omega 2,
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
        energyFormH1 a b c (v : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2)) :
    ∃ (s : Set (Lp ℝ 2 (mu.restrict Omega)))
      (basis : HilbertBasis s ℝ (Lp ℝ 2 (mu.restrict Omega))) (kappa : s → ℝ)
      (u : s → TauCeti.W1p0 mu Omega 2),
      ⇑basis = ((↑) : s → Lp ℝ 2 (mu.restrict Omega)) ∧ (∀ f : s, 0 < kappa f) ∧
      (∀ f : s, IsDirichletEigenvalue mu Omega a b c (kappa f)) ∧
      (∀ f : s, TauCeti.W1p.value (u f : TauCeti.W1p mu Omega 2) =
        (f : Lp ℝ 2 (mu.restrict Omega))) ∧
      (∀ (f : s) (v : TauCeti.W1p0 mu Omega 2),
        energyFormH1 a b c (u f : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
          kappa f * ⟪TauCeti.W1p.value (u f : TauCeti.W1p mu Omega 2),
            TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2)⟫_ℝ) ∧
      ∀ f : Lp ℝ 2 (mu.restrict Omega),
        HasSum (fun g : s => (kappa g)⁻¹ • basis.repr f g • basis g)
          (dirichletSolutionOperator hcoeff hcoercive f) :=
  TauCeti.PDE.exists_hilbertBasis_forall_isDirichletEigenvalue hcoeff hcoercive hOmega hsymm

/-- **Attainment of the principal Dirichlet eigenvalue** (Evans, Section 6.5.1, Theorem 2(ii),
p. 356, eigenfunction attainment without positivity; upstream
`TauCeti.PDE.isDirichletEigenvalue_first`). -/
theorem isDirichletEigenvalue_first {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Omega 2,
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
        energyFormH1 a b c (v : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsDirichletEigenvalue mu Omega a b c (firstDirichletEigenvalue hcoeff hcoercive) :=
  TauCeti.PDE.isDirichletEigenvalue_first hcoeff hcoercive hOmega hsymm hOmega_nonempty

/-- **Positivity of the principal Dirichlet eigenvalue** (Evans, Section 6.5.1, Definition, p. 356;
upstream `TauCeti.PDE.firstDirichletEigenvalue_pos`). -/
theorem firstDirichletEigenvalue_pos {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Omega 2,
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
        energyFormH1 a b c (v : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    0 < firstDirichletEigenvalue hcoeff hcoercive :=
  TauCeti.PDE.firstDirichletEigenvalue_pos hcoeff hcoercive hOmega hsymm hOmega_nonempty

/-- **Minimality of the principal Dirichlet eigenvalue** (Evans, Section 6.5.1, Theorem 1(ii) &
Definition, pp. 355–356; upstream `TauCeti.PDE.firstDirichletEigenvalue_le`). -/
theorem firstDirichletEigenvalue_le {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {kappa : ℝ}
    (hkappa : IsDirichletEigenvalue mu Omega a b c kappa) :
    firstDirichletEigenvalue hcoeff hcoercive ≤ kappa :=
  TauCeti.PDE.firstDirichletEigenvalue_le hcoeff hcoercive hkappa

/-- **Poincaré-type inequality with the principal Dirichlet eigenvalue** (Evans, Section 6.5.1,
Theorem 2(i), p. 356, inequality half; upstream
`TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le`). -/
theorem firstDirichletEigenvalue_mul_norm_value_sq_le {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Omega 2,
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
        energyFormH1 a b c (v : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2))
    (u : TauCeti.W1p0 mu Omega 2) :
    firstDirichletEigenvalue hcoeff hcoercive *
        ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2) :=
  TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff hcoercive hsymm u

/-- **Variational principle for the principal eigenvalue** (Evans, Section 6.5.1, Theorem 2(i) &
Remark (ii), pp. 356–357; upstream
`TauCeti.PDE.isLeast_rayleighQuotient_firstDirichletEigenvalue`). On a nonempty bounded open domain
with a bounded coercive symmetric energy form, `firstDirichletEigenvalue` is the minimum of the
Rayleigh quotient `energyFormH1 a b c u u / ‖value u‖²_{L²(Ω)}` over `u ∈ H¹₀(Ω)` with
`value u ≠ 0`. -/
theorem isLeast_rayleighQuotient_firstDirichletEigenvalue {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Omega 2,
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
        energyFormH1 a b c (v : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsLeast {r : ℝ | ∃ u : TauCeti.W1p0 mu Omega 2,
        TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2) ≠ 0 ∧
        energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2) /
          ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)‖ ^ 2 = r}
      (firstDirichletEigenvalue hcoeff hcoercive) :=
  TauCeti.PDE.isLeast_rayleighQuotient_firstDirichletEigenvalue hcoeff hcoercive hOmega hsymm
    hOmega_nonempty

/-- **Optimal Poincaré constant characterization of the principal eigenvalue** (Evans,
Section 6.5.1, Theorem 2(i), p. 356; upstream `TauCeti.PDE.isGreatest_firstDirichletEigenvalue`). -/
theorem isGreatest_firstDirichletEigenvalue {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hsymm : ∀ u v : TauCeti.W1p0 mu Omega 2,
      energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (v : TauCeti.W1p mu Omega 2) =
        energyFormH1 a b c (v : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    IsGreatest {C : ℝ | ∀ u : TauCeti.W1p0 mu Omega 2,
        C * ‖TauCeti.W1p.value (u : TauCeti.W1p mu Omega 2)‖ ^ 2 ≤
          energyFormH1 a b c (u : TauCeti.W1p mu Omega 2) (u : TauCeti.W1p mu Omega 2)}
      (firstDirichletEigenvalue hcoeff hcoercive) :=
  TauCeti.PDE.isGreatest_firstDirichletEigenvalue hcoeff hcoercive hsymm hOmega_nonempty

end

end PDEBase.Elliptic
