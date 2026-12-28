/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.FredholmAlternative

/-!
# Weak Dirichlet problem interface to TauCeti

Thin interface layer re-exporting energy estimates, Lax–Milgram existence, the Fredholm
alternative dichotomy, and a priori bounds for weak solutions of second-order divergence-form
elliptic Dirichlet problems from TauCeti in `PDEBase.Elliptic`, corresponding to L. C. Evans,
*Partial Differential Equations*, 2nd ed., Section 6.2 (Theorems 2, 3, 4, and 6, pp. 318–324).

## Main declarations

* `PDEBase.Elliptic.UniformlyEllipticOn`, `PDEBase.Elliptic.energyIntegrand`,
  `PDEBase.Elliptic.energyFormH1`, `PDEBase.Elliptic.energyFormH1L0`,
  `PDEBase.Elliptic.IsWeakSolutionDirichlet`, `PDEBase.Elliptic.dirichletMassOperator`:
  upstream abbreviations for uniform ellipticity, the divergence-form energy bilinear form,
  weak Dirichlet solutions, and the compact mass operator.
* `PDEBase.Elliptic.norm_energyFormH1_le`: upper energy bound (Theorem 2(i), p. 318).
* `PDEBase.Elliptic.garding_energyFormH1_self_norm_of_norm_le`: Gårding energy lower bound
  (Theorem 2(ii), p. 318).
* `PDEBase.Elliptic.existsUnique_isWeakSolutionDirichlet`: existence and uniqueness for a
  coercive energy form on `H¹₀(Ω)` (Theorem 3, p. 319, coercive case).
* `PDEBase.Elliptic.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`: existence and
  uniqueness under the mass-floor condition `β² < 4λδ` (Theorem 3, p. 319).
* `PDEBase.Elliptic.fredholmAlternative_isWeakSolutionDirichlet_sub_const`: Fredholm alternative
  dichotomy for the mass-shifted Dirichlet problem (Theorem 4(i), p. 321).
* `PDEBase.Elliptic.finiteDimensional_ker_one_sub_smul_dirichletMassOperator`: finite
  dimensionality of the homogeneous solution space (Theorem 4(ii), p. 321, kernel dimension).
* `PDEBase.Elliptic.norm_le_of_isWeakSolutionDirichlet`: a priori `H¹` bound for weak solutions
  of a coercive Dirichlet problem (Theorem 6, p. 324, coercive case).
-/

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace PDEBase.Elliptic

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- **Uniform ellipticity on a domain** (Evans, Section 6.1.1, p. 314; upstream
`TauCeti.PDE.UniformlyEllipticOn`). The principal coefficient matrix `a` satisfies the pointwise
quadratic lower bound `lam * ‖ξ‖²` and bilinear upper bound `Lam * ‖η‖ * ‖ξ‖` on `Ω`, with
`0 < lam`. -/
abbrev UniformlyEllipticOn {X n : Type*} [Fintype n] [DecidableEq n] (Ω : Set X)
    (a : X → Matrix n n ℝ) (lam Lam : ℝ) : Prop :=
  TauCeti.PDE.UniformlyEllipticOn Ω a lam Lam

/-- **Pointwise divergence-form energy integrand** (Evans, Section 6.1.2, p. 315; upstream
`TauCeti.PDE.energyIntegrand`). Maps `(A, b₀, c₀)` to the continuous bilinear form on jets
`ℝ × EuclideanSpace ℝ n` giving `A(∇u, ∇v) + ⟪b₀, ∇u⟫ v + c₀ u v`. -/
abbrev energyIntegrand {n : Type*} [Fintype n] (A : Matrix n n ℝ) (b₀ : EuclideanSpace ℝ n)
    (c₀ : ℝ) : (ℝ × EuclideanSpace ℝ n) →L[ℝ] (ℝ × EuclideanSpace ℝ n) →L[ℝ] ℝ :=
  TauCeti.PDE.energyIntegrand A b₀ c₀

/-- **Integrated divergence-form energy bilinear form on `H¹(Ω)`** (Evans, Section 6.1.2, p. 315;
upstream `TauCeti.PDE.energyFormH1`). -/
abbrev energyFormH1 {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : EuclideanSpace ℝ ι → ℝ) (u v : TauCeti.W1p mu Omega 2) : ℝ :=
  TauCeti.PDE.energyFormH1 a b c u v

/-- **Continuous energy bilinear form on `H¹₀(Ω)`** (Evans, Section 6.1.2, p. 315; upstream
`TauCeti.PDE.energyFormH1L0`). Restricts the bounded energy form to `H¹₀(Ω)` as a bundled
continuous bilinear map, used to state `IsCoercive (energyFormH1L0 hcoeff)`. -/
abbrev energyFormH1L0 {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] TauCeti.W1p0 mu Omega 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 hcoeff

/-- **Weak solution of the homogeneous Dirichlet problem** (Evans, Section 6.1.2, p. 315; upstream
`TauCeti.PDE.IsWeakSolutionDirichlet`). An element `u ∈ H¹₀(Ω)` satisfies
`energyFormH1 a b c u v = ∫_Ω f v` for all `v ∈ H¹₀(Ω)`. -/
abbrev IsWeakSolutionDirichlet {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (c : EuclideanSpace ℝ ι → ℝ) (f : Lp ℝ 2 (mu.restrict Omega))
    (u : TauCeti.W1p0 mu Omega 2) : Prop :=
  TauCeti.PDE.IsWeakSolutionDirichlet a b c f u

/-- **Compact Dirichlet mass operator on `H¹₀(Ω)`** (Evans, Section 6.2.3, p. 321; upstream
`TauCeti.PDE.dirichletMassOperator`). Represents the `L²` inner product relative to a coercive
energy form on `H¹₀(Ω)`. -/
abbrev dirichletMassOperator {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    TauCeti.W1p0 mu Omega 2 →L[ℝ] TauCeti.W1p0 mu Omega 2 :=
  TauCeti.PDE.dirichletMassOperator hcoeff hcoercive

/-- **Upper energy estimate for the bilinear form** (Evans, Section 6.2.2, Theorem 2(i), p. 318;
upstream `TauCeti.PDE.UniformlyEllipticOn.norm_energyFormH1_le`). For uniformly elliptic `a` with
upper bound `Lam` and bounded lower-order coefficients `‖b x‖ ≤ beta`, `‖c x‖ ≤ gamma` on `Ω`,
`‖energyFormH1 a b c u v‖ ≤ (Lam + beta + gamma) * (‖u‖ * ‖v‖)` for all `u, v ∈ H¹(Ω)`. -/
theorem norm_energyFormH1_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (u v : TauCeti.W1p mu Omega 2) :
    ‖energyFormH1 a b c u v‖ ≤ (Lam + beta + gamma) * (‖u‖ * ‖v‖) :=
  TauCeti.PDE.UniformlyEllipticOn.norm_energyFormH1_le h hbeta hgamma hb_bound hc_bound u v

/-- **Gårding energy lower bound** (Evans, Section 6.2.2, Theorem 2(ii), p. 318; upstream
`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`). For measurable,
uniformly elliptic `a` with lower constant `lam > 0` and measurable bounded `b, c` (`‖b x‖ ≤ beta`,
`‖c x‖ ≤ gamma`, with no sign condition on `c`), every `u ∈ H¹(Ω)` satisfies
`(lam / 2) * ‖u‖² - (lam / 2 + gamma + beta² / (2 * lam)) * ‖u‖_{L²}² ≤ energyFormH1 a b c u u`. -/
theorem garding_energyFormH1_self_norm_of_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (u : TauCeti.W1p mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 - (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖TauCeti.W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u :=
  TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le h ha hb hc hb_bound
    hc_bound u

/-- **Existence and uniqueness for a coercive Dirichlet problem** (Evans, Section 6.2.2,
Theorem 3, p. 319, coercive case; upstream `TauCeti.PDE.existsUnique_isWeakSolutionDirichlet`).
When the energy form is bounded and coercive on `H¹₀(Ω)`, every `f ∈ L²(Ω)` admits a unique weak
Dirichlet solution `u ∈ H¹₀(Ω)`. -/
theorem existsUnique_isWeakSolutionDirichlet {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : TauCeti.W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  TauCeti.PDE.existsUnique_isWeakSolutionDirichlet hcoeff hcoercive f

/-- **First existence theorem under the mass-floor condition** (Evans, Section 6.2.2, Theorem 3,
p. 319; upstream
`TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound`).
For measurable uniformly elliptic `a` with lower constant `lam` and measurable bounded `b, c`
satisfying `‖b x‖ ≤ beta`, `‖c x‖ ≤ gamma`, `delta ≤ c x`, and `beta² < 4 * lam * delta`, every
`f ∈ L²(Ω)` admits a unique weak Dirichlet solution `u ∈ H¹₀(Ω)` on any open domain `Ω`. -/
theorem existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound {ι : Type*} [Fintype ι]
    [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    {lam Lam beta gamma delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (hmass : beta ^ 2 < 4 * lam * delta) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : TauCeti.W1p0 mu Omega 2, IsWeakSolutionDirichlet a b c f u :=
  TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound h ha hb
    hc hb_bound hc_bound hc_lower hmass f

/-- **Fredholm alternative dichotomy for the mass-shifted Dirichlet problem** (Evans,
Section 6.2.3, Theorem 4(i), p. 321; upstream
`TauCeti.PDE.fredholmAlternative_isWeakSolutionDirichlet_sub_const`). On a bounded open domain
`Ω`, shifting a bounded coercive Dirichlet form by `-κ` gives the dichotomy: either there is a
nonzero weak solution of the homogeneous problem with mass `c - κ`, or every `f ∈ L²(Ω)` has a
unique weak solution. -/
theorem fredholmAlternative_isWeakSolutionDirichlet_sub_const {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (kappa : ℝ) :
    (∃ u : TauCeti.W1p0 mu Omega 2, u ≠ 0 ∧
      IsWeakSolutionDirichlet a b (fun x ↦ c x - kappa) 0 u) ∨
      ∀ f : Lp ℝ 2 (mu.restrict Omega),
        ∃! u : TauCeti.W1p0 mu Omega 2,
          IsWeakSolutionDirichlet a b (fun x ↦ c x - kappa) f u :=
  TauCeti.PDE.fredholmAlternative_isWeakSolutionDirichlet_sub_const hcoeff hcoercive hOmega kappa

/-- **Finite dimensionality of the homogeneous solution space** (Evans, Section 6.2.3,
Theorem 4(ii), p. 321, kernel-dimension part; upstream
`TauCeti.PDE.finiteDimensional_ker_one_sub_smul_dirichletMassOperator`). On a bounded open
domain `Ω`, the kernel of `1 - κ • dirichletMassOperator` (corresponding to homogeneous weak
solutions for mass `c - κ`) is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_ker_one_sub_smul_dirichletMassOperator {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (kappa : ℝ) :
    FiniteDimensional ℝ
      (LinearMap.ker
        ((1 - kappa • dirichletMassOperator hcoeff hcoercive :
          TauCeti.W1p0 mu Omega 2 →L[ℝ] TauCeti.W1p0 mu Omega 2) :
            TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] TauCeti.W1p0 mu Omega 2)) :=
  TauCeti.PDE.finiteDimensional_ker_one_sub_smul_dirichletMassOperator hcoeff hcoercive hOmega kappa

/-- **A priori `H¹` bound for weak Dirichlet solutions** (Evans, Section 6.2.3, Theorem 6, p. 324,
coercive case; upstream `TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet`). If the energy form
satisfies the coercivity lower bound `C * ‖w‖² ≤ energyFormH1 a b c w w` on `H¹₀(Ω)` with `0 < C`,
then any weak solution `u ∈ H¹₀(Ω)` with forcing `f ∈ L²(Ω)` obeys `‖u‖ ≤ ‖f‖ / C`. -/
theorem norm_le_of_isWeakSolutionDirichlet {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ} (hC : 0 < C)
    (hlower : ∀ w : TauCeti.W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : TauCeti.W1p mu Omega 2) (w : TauCeti.W1p mu Omega 2))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakSolutionDirichlet a b c f u) :
    ‖u‖ ≤ ‖f‖ / C :=
  TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet hC hlower hu

end

end PDEBase.Elliptic
