/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.TorusCellCalculus
import PDEBase.EuclideanLaplacian
import PDEBase.Interface.StrongMaximum

/-!
# Strict positivity dichotomy for the stationary Fokker–Planck equation on the torus

This module establishes the strong minimum principle dichotomy ("either identically zero or strictly
positive everywhere") for nonnegative `C²` supersolutions and solutions of the stationary
Fokker–Planck equation
`ε Δm - div(m b) = 0` (`ε > 0`, and in particular `ε = 1`) with `C¹` drift `b` on connected open
subsets of `ℝ^d` and on the whole space `ℝ^d`, together with uniform positive lower bounds for
nontrivial periodic solutions on the hybrid torus model `AnalysisBase.Domains`.

Expanding `div(m b) = (div b) m + b · ∇m` rewrites `ε Δm - div(m b) ≤ 0` into the nondivergence
elliptic inequality
`Δm + (-ε⁻¹ b) · ∇m ≤ (ε⁻¹ div b) m ≤ max(ε⁻¹ div b, 0) m`,
where `c₊ := max(ε⁻¹ div b, 0) ≥ 0` is nonnegative and locally bounded, allowing direct application
of `PDEBase.Elliptic.strong_minimum_principle_laplacian_drift_mass` at any zero of `m`.

## Main results

* `PDEBase.FokkerPlanck.stationary_fokker_planck_supersolution_pos_or_zero`:
  `C²` nonnegative supersolution dichotomy (`m ≡ 0` or `m > 0`) on a preconnected open set `U`.
* `PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero_viscosity`:
  global `ℝ^d` dichotomy for `ε Δm - div(m b) = 0` (`ε > 0`).
* `PDEBase.FokkerPlanck.stationary_fokker_planck_pos_or_zero`:
  global `ℝ^d` dichotomy for `Δm - div(m b) = 0` (`ε = 1`).
* `PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_viscosity`:
  uniform positive lower bound `∃ δ > 0, ∀ x, δ ≤ m x` for nontrivial `IsPeriodic` solutions.
* `PDEBase.FokkerPlanck.stationary_fokker_planck_periodic_pos_lower_bound_of_integral_pos`:
  uniform positive lower bound from strictly positive unit-cell integral.
-/

open MeasureTheory Set Filter Finset Topology InnerProductSpace Laplacian
open scoped BigOperators ContDiff

noncomputable section

namespace PDEBase.FokkerPlanck

/-! ### Private calculus and periodic compactness helpers -/

private theorem partialDeriv_partialDeriv_eq_fderiv_fderiv {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (i : Fin d) :
    AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x =
      fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ m) x :=
    (hm.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (AnalysisBase.Domains.partialDeriv i m)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ m) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      hfd.hasFDerivAt
  calc
    AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x
        = fderiv ℝ (AnalysisBase.Domains.partialDeriv i m) x (EuclideanSpace.single i 1) := rfl
    _ = ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ m) x)) (EuclideanSpace.single i 1) := by
          rw [hcomp.fderiv]
    _ = fderiv ℝ (fderiv ℝ m) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := rfl

private theorem laplacian_eq_sum_partialDeriv_partialDeriv {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) :
    Δ m x = ∑ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x := by
  rw [PDEBase.laplacian_eq_sum_fderiv_euclidean]
  exact Finset.sum_congr rfl fun i _ => (partialDeriv_partialDeriv_eq_fderiv_fderiv hm i).symm

private theorem partialDeriv_mul_eq_at {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    AnalysisBase.Domains.partialDeriv i (fun y => f y * g y) x =
      AnalysisBase.Domains.partialDeriv i f x * g x +
        f x * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem sum_coord_mul_partialDeriv_eq_fderiv {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (x v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, v i * AnalysisBase.Domains.partialDeriv i m x = fderiv ℝ m x v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, AnalysisBase.Domains.partialDeriv]

private theorem div_mul_expand {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hm : DifferentiableAt ℝ m x) (hb : DifferentiableAt ℝ b x) :
    (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) =
      (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i) x) * m x +
        fderiv ℝ m x (b x) := by
  have hterm : ∀ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x =
        AnalysisBase.Domains.partialDeriv i (fun y => b y i) x * m x +
          b x i * AnalysisBase.Domains.partialDeriv i m x := fun i => by
    have hbi : DifferentiableAt ℝ (fun y => b y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hb
    exact partialDeriv_mul_eq_at hbi hm i
  calc
    (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x)
        = ∑ i : Fin d,
            (AnalysisBase.Domains.partialDeriv i (fun y => b y i) x * m x +
              b x i * AnalysisBase.Domains.partialDeriv i m x) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i) x * m x) +
          ∑ i : Fin d, b x i * AnalysisBase.Domains.partialDeriv i m x :=
        Finset.sum_add_distrib
    _ = (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i) x) * m x +
          fderiv ℝ m x (b x) := by
        rw [Finset.sum_mul, sum_coord_mul_partialDeriv_eq_fderiv x (b x)]

private theorem isBoundedUnder_le_of_continuousAt {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {x : E} (hf : ContinuousAt f x) :
    (𝓝 x).IsBoundedUnder (· ≤ ·) f :=
  ⟨f x + 1, (hf.eventually (Iio_mem_nhds (lt_add_one (f x)))).mono fun _ hy => le_of_lt hy⟩

private theorem exists_global_min_periodic {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm_cont : Continuous m) (hm_per : AnalysisBase.Domains.IsPeriodic m) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), ∀ x : EuclideanSpace ℝ (Fin d), m x₀ ≤ m x := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
  have hK_comp : IsCompact K := AnalysisBase.Domains.CellCalculus.isCompact_closedCell d
  have hK_ne : K.Nonempty := ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x₀, _, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne hm_cont.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  let k : Fin d → ℤ := fun i => -Int.floor (x i)
  let y : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i => (k i : ℝ))
  have hyK : y ∈ K := fun i => by
    have hfl := Int.floor_le (x i)
    have hlt := Int.lt_floor_add_one (x i)
    dsimp only [y, k]
    simp only [PiLp.add_apply, Int.cast_neg]
    constructor <;> linarith
  exact (hx₀_min hyK).trans_eq (hm_per k x)

/-! ### Strong positivity dichotomy for stationary Fokker–Planck -/

/-- **Strong positivity dichotomy for stationary Fokker–Planck supersolutions on connected open
sets.** Let `U ⊆ ℝ^d` be a preconnected open set and `ε > 0`. If `m ∈ C²(U)` is nonnegative on `U`
and satisfies `ε Δm - div(m b) ≤ 0` pointwise on `U` for a `C¹` drift `b : ℝ^d → ℝ^d`, then
either `m ≡ 0` on `U` or `0 < m x` for all `x ∈ U`. -/
theorem stationary_fokker_planck_supersolution_pos_or_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m U) (hb : ContDiffOn ℝ 1 b U)
    (hm_nonneg : ∀ x ∈ U, 0 ≤ m x)
    (hpde : ∀ x ∈ U,
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) ≤ 0) :
    (∀ x ∈ U, m x = 0) ∨ (∀ x ∈ U, 0 < m x) := by
  by_cases hpos : ∀ x ∈ U, 0 < m x
  · exact Or.inr hpos
  · left
    push Not at hpos
    obtain ⟨a, haU, ha_le⟩ := hpos
    have ha_eq : m a = 0 := le_antisymm ha_le (hm_nonneg a haU)
    let b' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y => -(ε⁻¹ • b y)
    let c' : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
      max (ε⁻¹ * ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun z => b z i) y) 0
    have hcd : ∀ x ∈ U, ContDiffAt ℝ 2 m x := fun x hx => hm.contDiffAt (hU.mem_nhds hx)
    have hc_nonneg : ∀ x ∈ U, 0 ≤ c' x := fun _ _ => le_max_right _ _
    have hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) c' := fun x hx => by
      have hsum_cont : ContinuousAt
          (fun y => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun z => b z i) y) x :=
        tendsto_finsetSum Finset.univ fun i _ => by
          have hbi_at : ContDiffAt ℝ 1 (fun z => b z i) x :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x
              (hb.contDiffAt (hU.mem_nhds hx))
          have hfd_cont : ContinuousAt (fderiv ℝ (fun z => b z i)) x :=
            (hbi_at.fderiv_right (m := 0) (by norm_num)).continuousAt
          exact hfd_cont.clm_apply continuousAt_const
      have hc'_cont : ContinuousAt c' x :=
        (hsum_cont.const_mul ε⁻¹).max continuousAt_const
      exact isBoundedUnder_le_of_continuousAt hc'_cont
    have hbbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun y => ‖b' y‖ := fun x hx => by
      have hb_cont : ContinuousAt b x := hb.continuousOn.continuousAt (hU.mem_nhds hx)
      have hb'_cont : ContinuousAt (fun y => ‖b' y‖) x := ((hb_cont.const_smul ε⁻¹).neg).norm
      exact isBoundedUnder_le_of_continuousAt hb'_cont
    have hsuper : ∀ x ∈ U, Δ m x + fderiv ℝ m x (b' x) ≤ c' x * m x := fun x hx => by
      have hmx_at : ContDiffAt ℝ 2 m x := hcd x hx
      have hmx_diff : DifferentiableAt ℝ m x := hmx_at.differentiableAt (by decide)
      have hbx_diff : DifferentiableAt ℝ b x :=
        (hb.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)
      have hlap := laplacian_eq_sum_partialDeriv_partialDeriv hmx_at
      have hdiv := div_mul_expand hmx_diff hbx_diff
      have hdrift : fderiv ℝ m x (b' x) = -(ε⁻¹ * fderiv ℝ m x (b x)) := by
        simp only [b', map_neg, map_smul, smul_eq_mul]
      have hid : Δ m x + fderiv ℝ m x (b' x) =
          ε⁻¹ * (ε * (∑ i : Fin d,
            AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x)) +
          (ε⁻¹ * ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i) x) * m x := by
        have hε_ne : ε ≠ 0 := hε.ne'
        rw [hlap, hdrift, hdiv]
        field_simp
        ring
      have hpde_le : ε⁻¹ * (ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hε).le (hpde x hx)
      have hc_le : (ε⁻¹ * ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i) x) *
          m x ≤ c' x * m x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hm_nonneg x hx)
      linarith
    have hmin : IsMinOn m U a := fun x hx => ha_eq.symm ▸ hm_nonneg x hx
    have hconst := PDEBase.Elliptic.strong_minimum_principle_laplacian_drift_mass
      hU haU hUconn hcd hc_nonneg hcbdd hbbdd hsuper ha_le hmin
    intro x hx
    exact (hconst hx).trans ha_eq

/-- **Strict positivity dichotomy for the stationary Fokker–Planck equation with viscosity on
`ℝ^d`.** Let `ε > 0`. If `m ∈ C²(ℝ^d)` is nonnegative and solves `ε Δm - div(m b) = 0` on `ℝ^d`
for a `C¹` vector field `b : ℝ^d → ℝ^d`, then either `m ≡ 0` on `ℝ^d` or `0 < m x` everywhere. -/
theorem stationary_fokker_planck_pos_or_zero_viscosity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0) :
    (∀ x : EuclideanSpace ℝ (Fin d), m x = 0) ∨
      (∀ x : EuclideanSpace ℝ (Fin d), 0 < m x) := by
  have h := stationary_fokker_planck_supersolution_pos_or_zero hε isOpen_univ isPreconnected_univ
    hm.contDiffOn hb.contDiffOn (fun x _ => hm_nonneg x) (fun x _ => (hpde x).le)
  rcases h with h0 | hpos
  · exact Or.inl fun x => h0 x trivial
  · exact Or.inr fun x => hpos x trivial

/-- **Strict positivity dichotomy for the stationary Fokker–Planck equation on `ℝ^d`.**
If `m ∈ C²(ℝ^d)` is nonnegative and solves `Δm - div(m b) = 0` on `ℝ^d` for a `C¹` vector field
`b : ℝ^d → ℝ^d`, then either `m ≡ 0` on `ℝ^d` or `0 < m x` for every `x`. -/
theorem stationary_fokker_planck_pos_or_zero {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0) :
    (∀ x : EuclideanSpace ℝ (Fin d), m x = 0) ∨
      (∀ x : EuclideanSpace ℝ (Fin d), 0 < m x) :=
  stationary_fokker_planck_pos_or_zero_viscosity one_pos hm hb hm_nonneg fun x => by
    simpa [one_mul] using hpde x

/-- **Uniform positive lower bound for nontrivial periodic stationary Fokker–Planck solutions.**
Let `ε > 0`. If `m ∈ C²(ℝ^d)` is nonnegative, `ℤ^d`-periodic, not identically zero, and solves
`ε Δm - div(m b) = 0` for a `C¹` vector field `b`, then `∃ δ > 0, ∀ x, δ ≤ m x`. -/
theorem stationary_fokker_planck_periodic_pos_lower_bound_viscosity {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hm_per : AnalysisBase.Domains.IsPeriodic m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0)
    (hm_ne : ∃ x₀ : EuclideanSpace ℝ (Fin d), m x₀ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin d), δ ≤ m x := by
  have hm_pos : ∀ x : EuclideanSpace ℝ (Fin d), 0 < m x := by
    rcases stationary_fokker_planck_pos_or_zero_viscosity hε hm hb hm_nonneg hpde with h0 | hpos
    · obtain ⟨x₀, hx₀⟩ := hm_ne
      exact False.elim (hx₀ (h0 x₀))
    · exact hpos
  obtain ⟨x_min, hx_min⟩ := exists_global_min_periodic hm.continuous hm_per
  exact ⟨m x_min, hm_pos x_min, hx_min⟩

/-- **Uniform positive lower bound from strictly positive unit-cell mass.**
Let `ε > 0`. If `m ∈ C²(ℝ^d)` is nonnegative, `ℤ^d`-periodic, has strictly positive integral over
`AnalysisBase.Domains.euclideanCell d`, and solves `ε Δm - div(m b) = 0` for a `C¹` vector field
`b`, then `∃ δ > 0, ∀ x, δ ≤ m x`. -/
theorem stationary_fokker_planck_periodic_pos_lower_bound_of_integral_pos {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 2 m) (hm_per : AnalysisBase.Domains.IsPeriodic m) (hb : ContDiff ℝ 1 b)
    (hm_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ m x)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin d),
      ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b y i * m y) x) = 0)
    (hint : 0 < ∫ x in AnalysisBase.Domains.euclideanCell d, m x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin d), δ ≤ m x := by
  have hm_ne : ∃ x₀ : EuclideanSpace ℝ (Fin d), m x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : m = 0 := funext hall
    rw [hzero] at hint
    simp at hint
  exact stationary_fokker_planck_periodic_pos_lower_bound_viscosity hε hm hm_per hb hm_nonneg
    hpde hm_ne

end PDEBase.FokkerPlanck

end
