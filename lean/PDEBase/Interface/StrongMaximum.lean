/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.Strong

/-!
# Hopf's lemma and strong maximum principles interface to TauCeti

Thin interface layer re-exporting Hopf's boundary-point lemma and the strong maximum and minimum
principles from TauCeti in `PDEBase.Elliptic`, corresponding to L. C. Evans,
*Partial Differential Equations*, 2nd ed., Section 6.4.2 (Lemma, p. 347; Theorem 3, p. 349;
Theorem 4, p. 350).

## Main declarations

* `PDEBase.Elliptic.hopf_lemma_laplacian_drift_mass`: Hopf's boundary-point lemma for
  `-Δ - b · ∇ + c` with `0 ≤ c ≤ γ` and `‖b‖ ≤ β` on a ball (Lemma, p. 347, Laplacian case).
* `PDEBase.Elliptic.hopf_lemma_laplacian`: Hopf's boundary-point lemma for subharmonic functions
  `0 ≤ Δ u` on a ball (Lemma, p. 347, `b = 0, c = 0` case).
* `PDEBase.Elliptic.strong_maximum_principle_subharmonic`: strong maximum principle for `C²`
  subharmonic functions on a preconnected open set (Theorem 3, p. 349, Laplacian `b = 0` case).
* `PDEBase.Elliptic.strong_maximum_principle_laplacian_drift_mass`: strong maximum principle for
  `-Δ - b · ∇ + c` with locally bounded `b` and `c ≥ 0` (Theorem 4, p. 350, Laplacian case).
* `PDEBase.Elliptic.strong_minimum_principle_laplacian_drift_mass`: strong minimum principle for
  `-Δ - b · ∇ + c` with locally bounded `b` and `c ≥ 0` (Theorem 4, p. 350, Laplacian case).
* `PDEBase.Elliptic.strong_maximum_principle_weak_subsolution`: strong maximum principle for weak
  `H¹` subsolutions of `-∂ⱼ(aⁱʲ ∂ᵢu) ≤ 0` with measurable uniformly elliptic `a` (divergence-form
  counterpart to Theorem 3, p. 349, with `b = 0, c = 0`).
* `PDEBase.Elliptic.strong_minimum_principle_weak_supersolution`: strong minimum principle for weak
  `H¹` supersolutions of `-∂ⱼ(aⁱʲ ∂ᵢu) ≥ 0` (supersolution counterpart).
-/

open Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology

namespace PDEBase.Elliptic

/-- **Hopf's boundary-point lemma for `-Δ - b · ∇ + c`** (Evans, Section 6.4.2, Lemma, p. 347,
Laplacian principal part; upstream
`TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball_of_le_sphere`). On a ball `ball y R`
(`0 < R`) with outward unit vector `e` and boundary point `x₀ = y + R • e`, if `u` is continuous on
`closedBall y R`, `C²` on `ball y R`, differentiable at `x₀`, satisfies `c u ≤ Δ u + ⟪b, ∇u⟫` with
`0 ≤ c ≤ γ` and `‖b‖ ≤ β` on `ball y R`, `0 ≤ u x₀`, `u < u x₀` on `ball y R`, and `u ≤ u x₀` on
`sphere y R`, then `0 < fderiv ℝ u x₀ e`. -/
theorem hopf_lemma_laplacian_drift_mass
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u c : E → ℝ} {b : E → E} {y e : E} {R β γ : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hucont : ContinuousOn u (closedBall y R))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hc : ∀ x ∈ ball y R, 0 ≤ c x) (hcγ : ∀ x ∈ ball y R, c x ≤ γ)
    (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hsub : ∀ x ∈ ball y R, c x * u x ≤ Δ u x + fderiv ℝ u x (b x))
    (hnonneg : 0 ≤ u (y + R • e))
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e))
    (hle : ∀ x ∈ sphere y R, u x ≤ u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e :=
  TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball_of_le_sphere hR he hucont
    huinterior hderiv hc hcγ hb hsub hnonneg hlt hle

/-- **Hopf's boundary-point lemma for subharmonic functions** (Evans, Section 6.4.2, Lemma, p. 347,
Laplacian `b = 0, c = 0` case; upstream
`TauCeti.fderiv_pos_of_laplacian_nonneg_of_lt_ball_of_le_sphere`). No sign condition on `u x₀` is
needed when `c = 0`. -/
theorem hopf_lemma_laplacian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {y : E} {R : ℝ} {e : E} (hR : 0 < R) (he : ‖e‖ = 1)
    (hucont : ContinuousOn u (closedBall y R))
    (huinterior : ∀ x ∈ ball y R, ContDiffAt ℝ 2 u x)
    (hderiv : DifferentiableAt ℝ u (y + R • e))
    (hlap : ∀ x ∈ ball y R, 0 ≤ Δ u x)
    (hlt : ∀ x ∈ ball y R, u x < u (y + R • e))
    (hle : ∀ x ∈ sphere y R, u x ≤ u (y + R • e)) :
    0 < fderiv ℝ u (y + R • e) e :=
  TauCeti.fderiv_pos_of_laplacian_nonneg_of_lt_ball_of_le_sphere hR he hucont huinterior hderiv
    hlap hlt hle

/-- **Strong maximum principle for subharmonic functions** (Evans, Section 6.4.2, Theorem 3,
p. 349, Laplacian `b = 0, c = 0` case; upstream
`TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn`). A `C²` function satisfying `0 ≤ Δ u` on a
preconnected open set `U` that attains its maximum over `U` at `a ∈ U` is constant on `U`. -/
theorem strong_maximum_principle_subharmonic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {u : E → ℝ} {a : E} (hU : IsOpen U) (ha : a ∈ U) (hUconn : IsPreconnected U)
    (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hlap : ∀ x ∈ U, 0 ≤ Δ u x) (hmax : IsMaxOn u U a) :
    EqOn u (const E (u a)) U :=
  TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn hU ha hUconn hcd hlap hmax

/-- **Strong maximum principle for `-Δ - b · ∇ + c`** (Evans, Section 6.4.2, Theorem 4, p. 350,
Laplacian principal part; upstream `TauCeti.eqOn_const_of_mul_le_laplacian_add_fderiv_of_isMaxOn`).
A `C²` subsolution `c u ≤ Δ u + ⟪b, ∇u⟫` on a preconnected open set `U` with locally bounded drift
`b` and locally bounded `c ≥ 0` that attains a nonnegative maximum over `U` at `a ∈ U` is constant
on `U`. -/
theorem strong_maximum_principle_laplacian_drift_mass
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {u c : E → ℝ} {b : E → E} {a : E} (hU : IsOpen U) (ha : a ∈ U)
    (hUconn : IsPreconnected U) (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hc : ∀ x ∈ U, 0 ≤ c x)
    (hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) c)
    (hbbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun y ↦ ‖b y‖)
    (hsub : ∀ x ∈ U, c x * u x ≤ Δ u x + fderiv ℝ u x (b x)) (hnonneg : 0 ≤ u a)
    (hmax : IsMaxOn u U a) :
    EqOn u (const E (u a)) U :=
  TauCeti.eqOn_const_of_mul_le_laplacian_add_fderiv_of_isMaxOn hU ha hUconn hcd hc hcbdd hbbdd
    hsub hnonneg hmax

/-- **Strong minimum principle for `-Δ - b · ∇ + c`** (Evans, Section 6.4.2, Theorem 4, p. 350,
Laplacian principal part, supersolution form; upstream
`TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn`). A `C²` supersolution
`Δ u + ⟪b, ∇u⟫ ≤ c u` on a preconnected open set `U` with locally bounded drift `b` and locally
bounded `c ≥ 0` that attains a nonpositive minimum over `U` at `a ∈ U` is constant on `U`. -/
theorem strong_minimum_principle_laplacian_drift_mass
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {u c : E → ℝ} {b : E → E} {a : E} (hU : IsOpen U) (ha : a ∈ U)
    (hUconn : IsPreconnected U) (hcd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hc : ∀ x ∈ U, 0 ≤ c x)
    (hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) c)
    (hbbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun y ↦ ‖b y‖)
    (hsuper : ∀ x ∈ U, Δ u x + fderiv ℝ u x (b x) ≤ c x * u x) (hnonpos : u a ≤ 0)
    (hmin : IsMinOn u U a) :
    EqOn u (const E (u a)) U :=
  TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn hU ha hUconn hcd hc hcbdd hbbdd
    hsuper hnonpos hmin

/-- **Strong maximum principle for weak divergence-form subsolutions** (divergence-form `H¹`
counterpart to Evans, Section 6.4.2, Theorem 3, p. 349, with `b = 0, c = 0`; upstream
`TauCeti.PDE.UniformlyEllipticOn.ae_value_eq_of_frequently_sub_lt`). For measurable uniformly
elliptic `a` on a preconnected open set `Ω`, a weak subsolution `u ∈ H¹(Ω)` of
`-∂ⱼ(aⁱʲ ∂ᵢu) ≤ 0` with `u ≤ M` a.e. on `Ω` whose essential supremum on every ball around some
`y ∈ Ω` equals `M` satisfies `u = M` a.e. on `Ω`. -/
theorem strong_maximum_principle_weak_subsolution
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {lam Lam M : ℝ} {u : TauCeti.W1p mu Omega 2}
    (h : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : TauCeti.W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) →
        TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p mu Omega 2) ≤ 0)
    (hM : ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value u x ≤ M) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ Omega)
    (hfreq : ∀ ρ > 0, ball y ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ ε > 0, ∃ᵐ x ∂mu.restrict (ball y ρ), M - ε < TauCeti.W1p.value u x) :
    ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value u x = M :=
  h.ae_value_eq_of_frequently_sub_lt ha hΩ hu hM hy hfreq

/-- **Strong minimum principle for weak divergence-form supersolutions** (divergence-form `H¹`
counterpart to Evans, Section 6.4.2, Theorem 3, p. 349, supersolution form with `b = 0, c = 0`;
upstream `TauCeti.PDE.UniformlyEllipticOn.ae_value_eq_of_frequently_lt_add`). -/
theorem strong_minimum_principle_weak_supersolution
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {lam Lam m : ℝ} {u : TauCeti.W1p mu Omega 2}
    (h : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : TauCeti.W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x) →
        0 ≤ TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p mu Omega 2))
    (hm : ∀ᵐ x ∂mu.restrict Omega, m ≤ TauCeti.W1p.value u x) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ Omega)
    (hfreq : ∀ ρ > 0, ball y ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ ε > 0, ∃ᵐ x ∂mu.restrict (ball y ρ), TauCeti.W1p.value u x < m + ε) :
    ∀ᵐ x ∂mu.restrict Omega, TauCeti.W1p.value u x = m :=
  h.ae_value_eq_of_frequently_lt_add ha hΩ hu hm hy hfreq

end PDEBase.Elliptic
