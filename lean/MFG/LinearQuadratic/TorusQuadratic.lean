/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import MFG.LinearQuadratic.StationaryIsotropic

/-!
# Explicit Stationary Quadratic-Gibbs, Hopf–Cole, and Uniqueness Theorems on the Torus

This module establishes Group LQ2 of `MFG/LinearQuadratic`, proving explicit stationary Gibbs
solutions, the quadratic Hopf–Cole Fokker–Planck reduction, and classical Lasry–Lions uniqueness
for periodic quadratic mean-field games on `EuclideanSpace ℝ (Fin d)` over the unit cell
`AnalysisBase.Domains.euclideanCell d`:

* `MFG.LinearQuadratic.torus_first_order_quadratic_gibbs_exists`: explicit smooth periodic
  solution `(u, m, Hbar)` for the first-order stationary quadratic MFG with conservative drift
  `∇ψ` and logarithmic coupling (`GPV` §2.1, eqs. (2.1)–(2.2), printed p. 15).
* `MFG.LinearQuadratic.torus_second_order_quadratic_gibbs_exists`: explicit smooth periodic
  solution `(u, m, Hbar)` and matched potential `V` for the reversible second-order stationary
  quadratic MFG with logarithmic coupling (`GPV` §2.1, p. 15, §2.3, p. 16, and §6.1, eq. (6.1),
  p. 61).
* `MFG.LinearQuadratic.torus_quadratic_hopf_cole_fp_reduction`: Hopf–Cole density
  `m = exp((v - u) / 2)` solving the stationary Fokker–Planck equation with drift `P + ∇u` from the
  coupled semilinear elliptic system (`GPV` §2.2, eqs. (2.4)–(2.7), printed p. 16).
* `MFG.LinearQuadratic.torus_quadratic_mfg_uniqueness`: classical stationary Lasry–Lions uniqueness
  `(m₁ = m₂ ∧ u₁ = u₂ ∧ Hbar₁ = Hbar₂)` for first- and second-order (`ν ≥ 0`) periodic quadratic
  MFGs under strict coupling monotonicity (`GPV` §1.1.5, Theorem 1.3, printed p. 13, and §6.1,
  eq. (6.1), printed p. 61).

## References

* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), §1.1.5 (p. 13), §2.1–§2.3 (pp. 15–16), and §6.1 (p. 61).
-/

open MeasureTheory Set AnalysisBase.Domains
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MFG.LinearQuadratic

private lemma contDiff_gradient_top {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) := by
  change ContDiff ℝ ∞
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ f)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma contDiff_gradient_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) := by
  change ContDiff ℝ 1
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ f)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    (hf.fderiv_right (m := 1) (by decide))

private lemma contDiff_norm_gradient_sq_top {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => ‖gradient f x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) => ‖gradient f x‖ ^ 2) =
      fun x => ⟪gradient f x, gradient f x⟫ := by
    ext x
    exact (real_inner_self_eq_norm_sq (gradient f x)).symm
  rw [heq]
  exact (contDiff_gradient_top hf).inner ℝ (contDiff_gradient_top hf)

private lemma isPeriodic_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfp : IsPeriodic f) : IsPeriodic (gradient f) := by
  intro k x
  have h : (fun y => f (y + WithLp.toLp 2 (fun j => (k j : ℝ)))) = f := funext (hfp k)
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ f (x + WithLp.toLp 2 (fun j => (k j : ℝ)))) =
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)
  rw [← fderiv_comp_add_right, h]

private lemma inner_basisFun_gradient_eq_partialDeriv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    ⟪EuclideanSpace.basisFun (Fin d) ℝ i, gradient f x⟫ = partialDeriv i f x := by
  have hgrad := hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  unfold partialDeriv
  rw [hgrad.fderiv, InnerProductSpace.toDual_apply_apply, ← EuclideanSpace.basisFun_apply,
    real_inner_comm]

private lemma trace_fderiv_eq_sum_partialDeriv {d : ℕ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hX : DifferentiableAt ℝ X x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ X x).toLinearMap =
      ∑ i : Fin d,
        partialDeriv i (fun y => ⟪EuclideanSpace.basisFun (Fin d) ℝ i, X y⟫) x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp : HasFDerivAt (fun y => ⟪b i, X y⟫)
      ((innerSL ℝ (b i)).comp (fderiv ℝ X x)) x :=
    (innerSL ℝ (b i)).hasFDerivAt.comp x hX.hasFDerivAt
  unfold partialDeriv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← EuclideanSpace.basisFun_apply]
  rfl

private lemma contDiff_partialDeriv_top {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (partialDeriv i f) := by
  change ContDiff ℝ ∞
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ f)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma laplacian_eq_sum_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient f) x).toLinearMap =
      ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
  have hgrad_diff : DifferentiableAt ℝ (gradient f) x :=
    (contDiff_gradient_one hf).differentiable (by decide) x
  rw [trace_fderiv_eq_sum_partialDeriv hgrad_diff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (fun y => ⟪EuclideanSpace.basisFun (Fin d) ℝ i, gradient f y⟫) =
      partialDeriv i f := by
    ext y
    exact inner_basisFun_gradient_eq_partialDeriv (hf.differentiable (by decide) y) i
  rw [hfun]

private lemma contDiff_laplacian_top {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) =>
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient f) x).toLinearMap) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient f) x).toLinearMap) =
      fun x => ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
    ext x
    exact laplacian_eq_sum_partialDeriv (hf.of_le (by simp)) x
  rw [heq]
  exact ContDiff.sum fun i _ => contDiff_partialDeriv_top (contDiff_partialDeriv_top hf i) i

private lemma gradient_linear_comb {d : ℕ} (a b c : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => a * f y + b * g y + c) x = a • gradient f x + b • gradient g x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf' := hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have hg' := hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt
  have h1 : HasFDerivAt (fun y => a * f y)
      (a • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient f x)) x :=
    hf'.const_mul a
  have h2 : HasFDerivAt (fun y => b * g y)
      (b • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient g x)) x :=
    hg'.const_mul b
  have h12 : HasFDerivAt (fun y => a * f y + b * g y)
      (a • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient f x) +
        b • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient g x)) x :=
    h1.add h2
  refine (h12.add_const c).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

private lemma isPeriodic_laplacian {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfp : IsPeriodic f) :
    IsPeriodic (fun x : EuclideanSpace ℝ (Fin d) =>
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient f) x).toLinearMap) := by
  intro k x
  dsimp only
  rw [laplacian_eq_sum_partialDeriv hf, laplacian_eq_sum_partialDeriv hf]
  exact Finset.sum_congr rfl fun i _ => ((hfp.partialDeriv i).partialDeriv i) k x

private lemma divergence_smul {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : Differentiable ℝ φ) (hX : Differentiable ℝ X) (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fun y => φ y • X y) x).toLinearMap =
      ⟪gradient φ x, X x⟫ +
        φ x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ X x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hsmul : DifferentiableAt ℝ (fun y => φ y • X y) x := (hφ x).smul (hX x)
  rw [trace_fderiv_eq_sum_partialDeriv hsmul, trace_fderiv_eq_sum_partialDeriv (hX x)]
  have hprod : ∀ i : Fin d,
      partialDeriv i (fun y => ⟪b i, φ y • X y⟫) x =
        partialDeriv i φ x * ⟪b i, X x⟫ +
          φ x * partialDeriv i (fun y => ⟪b i, X y⟫) x := by
    intro i
    have hfun : (fun y => ⟪b i, φ y • X y⟫) = fun y => φ y * ⟪b i, X y⟫ := by
      ext y
      exact real_inner_smul_right (b i) (X y) (φ y)
    have hXi : DifferentiableAt ℝ (fun y => ⟪b i, X y⟫) x :=
      (innerSL ℝ (b i)).differentiableAt.comp x (hX x)
    rw [hfun]
    unfold partialDeriv
    rw [fderiv_fun_mul (hφ x) hXi]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum_eq : (∑ i : Fin d,
      partialDeriv i (fun y => ⟪EuclideanSpace.basisFun (Fin d) ℝ i, φ y • X y⟫) x) =
      ∑ i : Fin d, (partialDeriv i φ x * ⟪b i, X x⟫ +
        φ x * partialDeriv i (fun y => ⟪EuclideanSpace.basisFun (Fin d) ℝ i, X y⟫) x) :=
    Finset.sum_congr rfl fun i _ => hprod i
  rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hgrad_sum : (∑ i : Fin d, partialDeriv i φ x * ⟪b i, X x⟫) =
      ∑ i : Fin d, ⟪gradient φ x, b i⟫ * ⟪b i, X x⟫ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_basisFun_gradient_eq_partialDeriv (hφ x) i, real_inner_comm]
  rw [hgrad_sum]
  exact b.sum_inner_mul_inner (gradient φ x) (X x)

private lemma integral_cell_divergence_mul {d : ℕ}
    {X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : ContDiff ℝ ∞ X) (hX_per : IsPeriodic X)
    (hφ : ContDiff ℝ ∞ φ) (hφ_per : IsPeriodic φ) :
    (∫ x in euclideanCell d,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ X x).toLinearMap * φ x) =
      -(∫ x in euclideanCell d, ⟪X x, gradient φ x⟫) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ X x).toLinearMap * φ x =
        ∑ i : Fin d, partialDeriv i (fun y => ⟪b i, X y⟫) x * φ x := by
    intro x
    rw [trace_fderiv_eq_sum_partialDeriv (hX.differentiable (by simp) x), Finset.sum_mul]
  simp_rw [hpoint]
  have hXi_cd : ∀ i : Fin d, ContDiff ℝ ∞ (fun y => ⟪b i, X y⟫) :=
    fun i => (innerSL ℝ (b i)).contDiff.comp hX
  have hXi_per : ∀ i : Fin d, IsPeriodic (fun y => ⟪b i, X y⟫) := by
    intro i k y
    dsimp only
    rw [hX_per k y]
  have hint_lhs : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (fun x => partialDeriv i (fun y => ⟪b i, X y⟫) x * φ x) (euclideanCell d) :=
    fun i _ => integrableOn_euclideanCell
      ((contDiff_partialDeriv_top (hXi_cd i) i).continuous.mul hφ.continuous)
  rw [integral_finsetSum Finset.univ hint_lhs]
  have hibp : ∀ i : Fin d,
      (∫ x in euclideanCell d, partialDeriv i (fun y => ⟪b i, X y⟫) x * φ x) =
        -(∫ x in euclideanCell d, ⟪b i, X x⟫ * partialDeriv i φ x) :=
    fun i => periodic_cell_integration_by_parts (hXi_cd i) hφ (hXi_per i) hφ_per i
  simp_rw [hibp, Finset.sum_neg_distrib]
  congr 1
  have hint_rhs : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (fun x => ⟪b i, X x⟫ * partialDeriv i φ x) (euclideanCell d) :=
    fun i _ => integrableOn_euclideanCell
      ((hXi_cd i).continuous.mul (contDiff_partialDeriv_top hφ i).continuous)
  rw [← integral_finsetSum Finset.univ hint_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hsum : (∑ i : Fin d, ⟪b i, X x⟫ * partialDeriv i φ x) =
      ∑ i : Fin d, ⟪X x, b i⟫ * ⟪b i, gradient φ x⟫ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b i) (X x),
      inner_basisFun_gradient_eq_partialDeriv (hφ.differentiable (by simp) x) i]
  rw [hsum, b.sum_inner_mul_inner (X x) (gradient φ x)]

private lemma integral_cell_laplacian_mul_comm {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_per : IsPeriodic f)
    (hg : ContDiff ℝ ∞ g) (hg_per : IsPeriodic g) :
    (∫ x in euclideanCell d,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient f) x).toLinearMap * g x) =
      ∫ x in euclideanCell d, f x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient g) x).toLinearMap := by
  have h1 := integral_cell_divergence_mul
    (contDiff_gradient_top hf) (isPeriodic_gradient hf_per) hg hg_per
  have h2 := integral_cell_divergence_mul
    (contDiff_gradient_top hg) (isPeriodic_gradient hg_per) hf hf_per
  have hsymm : (∫ x in euclideanCell d, ⟪gradient f x, gradient g x⟫) =
      ∫ x in euclideanCell d, ⟪gradient g x, gradient f x⟫ := by
    simp_rw [real_inner_comm (gradient f _) (gradient g _)]
  have hcomm : (∫ x in euclideanCell d,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient g) x).toLinearMap * f x) =
      ∫ x in euclideanCell d, f x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient g) x).toLinearMap := by
    simp_rw [mul_comm _ (f _)]
  linarith

private lemma setIntegral_euclideanCell_const {d : ℕ} (c : ℝ) :
    (∫ _ in euclideanCell d, c) = c := by
  rw [← integral_lift d (fun _ : UnitAddTorus (Fin d) => c), integral_const]
  simp [Measure.real, torusMeasure]

private lemma cell_integral_shift_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_per : IsPeriodic g) (a : EuclideanSpace ℝ (Fin d)) :
    (∫ x in euclideanCell d, g (x + a)) = ∫ x in euclideanCell d, g x := by
  let G : UnitAddTorus (Fin d) → ℝ := fun z => g (torusSection d z)
  have hG : ∀ y : EuclideanSpace ℝ (Fin d), G (torusQuotient d y) = g y :=
    fun y => hg_per.periodize_restrict y
  calc (∫ x in euclideanCell d, g (x + a))
      = ∫ x in euclideanCell d, G (torusQuotient d (x + a)) := by simp_rw [hG]
    _ = ∫ x in euclideanCell d, G (torusQuotient d x + torusQuotient d a) := rfl
    _ = ∫ z, G (z + torusQuotient d a) ∂torusMeasure d :=
        (integral_lift d (fun z => G (z + torusQuotient d a))).symm
    _ = ∫ z, G z ∂torusMeasure d :=
        integral_add_right_eq_self (μ := torusMeasure d) G (torusQuotient d a)
    _ = ∫ x in euclideanCell d, G (torusQuotient d x) := integral_lift d G
    _ = ∫ x in euclideanCell d, g x := by simp_rw [hG]

private lemma eq_zero_of_nonneg_of_cell_integral_zero {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_per : IsPeriodic g)
    (hg_nn : ∀ x, 0 ≤ g x) (hint_zero : (∫ x in euclideanCell d, g x) = 0) :
    ∀ x, g x = 0 := by
  intro x₀
  let openCell : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}
  have hopen : IsOpen openCell := by
    have hpre : openCell =
        (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
          Set.pi Set.univ (fun _ => Ioo (0 : ℝ) 1) := by
      ext x
      simp [openCell]
    rw [hpre]
    exact (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous
  have hsub : openCell ⊆ euclideanCell d := fun x hx i => Ioo_subset_Ioc_self (hx i)
  let center : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hcenter : center ∈ openCell := by
    intro i
    change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
    norm_num
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x => g (x + (x₀ - center))
  have hh_cont : Continuous h := hg_cont.comp (continuous_id.add continuous_const)
  have hh_nn : 0 ≤ h := fun x => hg_nn _
  have hh_int : IntegrableOn h (euclideanCell d) := integrableOn_euclideanCell hh_cont
  have hh_zero : (∫ x in euclideanCell d, h x) = 0 := by
    dsimp only [h]
    rw [cell_integral_shift_eq hg_per (x₀ - center), hint_zero]
  have hae_cell : h =ᵐ[volume.restrict (euclideanCell d)] 0 :=
    (integral_eq_zero_iff_of_nonneg hh_nn hh_int).mp hh_zero
  have hae_open : h =ᵐ[volume.restrict openCell] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hae_cell
  have heq_on := Measure.eqOn_open_of_ae_eq hae_open hopen hh_cont.continuousOn continuousOn_const
  have hc := heq_on hcenter
  simpa only [h, Pi.zero_apply, add_sub_cancel] using hc

private lemma cell_integral_pos_of_pos {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_per : IsPeriodic g) (hg_pos : ∀ x, 0 < g x) :
    0 < ∫ x in euclideanCell d, g x := by
  have hmeas : MeasurableSet (euclideanCell d) :=
    (MeasurableSet.univ_pi' (fun _ : Fin d => measurableSet_Ioc)).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hnn : 0 ≤ ∫ x in euclideanCell d, g x :=
    setIntegral_nonneg hmeas fun x _ => (hg_pos x).le
  refine lt_of_le_of_ne hnn fun hzero => ?_
  have hg0 := eq_zero_of_nonneg_of_cell_integral_zero hg_cont hg_per
    (fun x => (hg_pos x).le) hzero.symm 0
  exact (hg_pos 0).ne' hg0

/-- Explicit smooth periodic solution `(u, m, Hbar)` to the stationary first-order quadratic
mean-field game on the torus with conservative drift `∇ψ` and logarithmic coupling `log m`.

Note: Equation (2.1) of Gomes, Pimentel, and Voskanyan (2016) is displayed in 1D notation where
every zero-mean periodic drift `b` is a derivative `ψ_x`, and line 117 transitions to
`ψ : 𝕋ᵈ → ℝ`; in general dimension `d` the hypothesis is stated directly via a smooth
`ℤᵈ`-periodic potential `ψ` with conservative drift `gradient ψ`.

Source: Gomes, Pimentel, and Voskanyan (2016), §2.1, eqs. (2.1)–(2.2), printed p. 15. -/
theorem torus_first_order_quadratic_gibbs_exists {d : ℕ}
    {V ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_smooth : ContDiff ℝ ∞ V) (hV_per : AnalysisBase.Domains.IsPeriodic V)
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => -ψ x + ∫ y in AnalysisBase.Domains.euclideanCell d, ψ y
    let Z : ℝ :=
      ∫ y in AnalysisBase.Domains.euclideanCell d,
        Real.exp (V y - (1 / 2 : ℝ) * ‖gradient ψ y‖ ^ 2)
    let m : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Z⁻¹ * Real.exp (V x - (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2)
    let Hbar : ℝ := Real.log Z
    0 < Z ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      AnalysisBase.Domains.IsPeriodic u ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      (∀ x, 0 < m x) ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, u x) = 0 ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 ∧
      (∀ x,
        (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + ⟪gradient ψ x, gradient u x⟫ + V x =
          Real.log (m x) + Hbar) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m y • (gradient u y + gradient ψ y)) x).toLinearMap = 0) := by
  intro u Z m Hbar
  set E_exp : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => Real.exp (V y - (1 / 2 : ℝ) * ‖gradient ψ y‖ ^ 2)
  have hE_cd : ContDiff ℝ ∞ E_exp :=
    Real.contDiff_exp.comp
      (hV_smooth.sub (contDiff_const.mul (contDiff_norm_gradient_sq_top hψ_smooth)))
  have hE_per : IsPeriodic E_exp := by
    intro k y
    dsimp only [E_exp]
    rw [hV_per k y, isPeriodic_gradient hψ_per k y]
  have hZ_pos : 0 < Z :=
    cell_integral_pos_of_pos hE_cd.continuous hE_per (fun y => Real.exp_pos _)
  have hu_cd : ContDiff ℝ ∞ u := hψ_smooth.neg.add contDiff_const
  have hm_cd : ContDiff ℝ ∞ m := contDiff_const.mul hE_cd
  have hu_per : IsPeriodic u := by
    intro k x
    dsimp only [u]
    rw [hψ_per k x]
  have hm_per : IsPeriodic m := by
    intro k x
    change Z⁻¹ * E_exp (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = Z⁻¹ * E_exp x
    rw [hE_per k x]
  have hm_pos : ∀ x, 0 < m x := fun x => mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)
  have hu_zero : (∫ x in euclideanCell d, u x) = 0 := by
    set avg : ℝ := ∫ y in euclideanCell d, ψ y
    have hψ_int : IntegrableOn (fun x => -ψ x) (euclideanCell d) :=
      integrableOn_euclideanCell hψ_smooth.continuous.neg
    have havg_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => avg) (euclideanCell d) :=
      integrableOn_euclideanCell continuous_const
    change (∫ x in euclideanCell d, (-ψ x + avg)) = 0
    rw [integral_add hψ_int havg_int, integral_neg, setIntegral_euclideanCell_const]
    exact neg_add_cancel avg
  have hm_mass : (∫ x in euclideanCell d, m x) = 1 := by
    change (∫ x in euclideanCell d, Z⁻¹ * E_exp x) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ_pos.ne'
  have hgrad_u : ∀ x, gradient u x = -gradient ψ x := by
    intro x
    have hu_fun : u = fun y => (-1 : ℝ) * ψ y + 0 * (0 : ℝ) +
        ∫ z in euclideanCell d, ψ z := by
      ext y
      simp only [u]
      ring
    rw [hu_fun, gradient_linear_comb (-1) 0 (∫ z in euclideanCell d, ψ z)
      (hψ_smooth.differentiable (by simp) x) (differentiableAt_const 0)]
    simp
  have hhjb : ∀ x,
      (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + ⟪gradient ψ x, gradient u x⟫ + V x =
        Real.log (m x) + Hbar := by
    intro x
    rw [hgrad_u x, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    simp only [m, Hbar]
    rw [Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  have hfp : ∀ x,
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y => m y • (gradient u y + gradient ψ y)) x).toLinearMap = 0 := by
    intro x
    have hzero_vec : (fun y => m y • (gradient u y + gradient ψ y)) = 0 := by
      ext1 y
      rw [hgrad_u y, neg_add_cancel, smul_zero, Pi.zero_apply]
    rw [hzero_vec]
    simp
  exact ⟨hZ_pos, hu_cd, hm_cd, hu_per, hm_per, hm_pos, hu_zero, hm_mass, hhjb, hfp⟩

/-- Explicit smooth periodic solution `(u, m, Hbar)` and matched potential `V` for the reversible
second-order stationary quadratic mean-field game on the torus with viscosity `ν > 0` and
logarithmic coupling `σ log m`.

Source: Gomes, Pimentel, and Voskanyan (2016), §2.1, printed p. 15, §2.3, printed p. 16, and §6.1,
eq. (6.1), printed p. 61. -/
theorem torus_second_order_quadratic_gibbs_exists {d : ℕ} {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => ψ x - ∫ y in AnalysisBase.Domains.euclideanCell d, ψ y
    let Z : ℝ :=
      ∫ y in AnalysisBase.Domains.euclideanCell d, Real.exp (-ψ y / ν)
    let m : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => Z⁻¹ * Real.exp (-ψ x / ν)
    let Hbar : ℝ := σ * Real.log Z
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x =>
        ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient ψ) x).toLinearMap -
          (1 / 2 : ℝ) * ‖gradient ψ x‖ ^ 2 - (σ / ν) * ψ x
    0 < Z ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      ContDiff ℝ ∞ V ∧
      AnalysisBase.Domains.IsPeriodic u ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      AnalysisBase.Domains.IsPeriodic V ∧
      (∀ x, 0 < m x) ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, u x) = 0 ∧
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x) = 1 ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + V x = σ * Real.log (m x) + Hbar) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  have _ := hσ
  intro u Z m Hbar V
  set E_exp : EuclideanSpace ℝ (Fin d) → ℝ := fun y => Real.exp (-ψ y / ν)
  have hE_cd : ContDiff ℝ ∞ E_exp :=
    Real.contDiff_exp.comp (hψ_smooth.neg.div_const ν)
  have hE_per : IsPeriodic E_exp := by
    intro k y
    dsimp only [E_exp]
    rw [hψ_per k y]
  have hZ_pos : 0 < Z :=
    cell_integral_pos_of_pos hE_cd.continuous hE_per (fun y => Real.exp_pos _)
  have hu_cd : ContDiff ℝ ∞ u := hψ_smooth.sub contDiff_const
  have hm_cd : ContDiff ℝ ∞ m := contDiff_const.mul hE_cd
  have hV_cd : ContDiff ℝ ∞ V :=
    ((contDiff_const.mul (contDiff_laplacian_top hψ_smooth)).sub
      (contDiff_const.mul (contDiff_norm_gradient_sq_top hψ_smooth))).sub
      (contDiff_const.mul hψ_smooth)
  have hu_per : IsPeriodic u := by
    intro k x
    dsimp only [u]
    rw [hψ_per k x]
  have hm_per : IsPeriodic m := by
    intro k x
    change Z⁻¹ * E_exp (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = Z⁻¹ * E_exp x
    rw [hE_per k x]
  have hV_per : IsPeriodic V := by
    intro k x
    dsimp only [V]
    have hlap_k := isPeriodic_laplacian (hψ_smooth.of_le (by simp)) hψ_per k x
    dsimp only at hlap_k
    rw [hlap_k, isPeriodic_gradient hψ_per k x, hψ_per k x]
  have hm_pos : ∀ x, 0 < m x := fun x => mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)
  have hu_zero : (∫ x in euclideanCell d, u x) = 0 := by
    set avg : ℝ := ∫ y in euclideanCell d, ψ y
    have hψ_int : IntegrableOn ψ (euclideanCell d) :=
      integrableOn_euclideanCell hψ_smooth.continuous
    have havg_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => avg) (euclideanCell d) :=
      integrableOn_euclideanCell continuous_const
    change (∫ x in euclideanCell d, (ψ x - avg)) = 0
    rw [integral_sub hψ_int havg_int, setIntegral_euclideanCell_const]
    exact sub_self avg
  have hm_mass : (∫ x in euclideanCell d, m x) = 1 := by
    change (∫ x in euclideanCell d, Z⁻¹ * E_exp x) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ_pos.ne'
  have hgrad_u : gradient u = gradient ψ := by
    ext1 x
    have hu_fun : u = fun y => (1 : ℝ) * ψ y + 0 * (0 : ℝ) +
        (-(∫ z in euclideanCell d, ψ z)) := by
      ext y
      simp only [u]
      ring
    rw [hu_fun, gradient_linear_comb 1 0 (-(∫ z in euclideanCell d, ψ z))
      (hψ_smooth.differentiable (by simp) x) (differentiableAt_const 0)]
    simp
  have hhjb : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + V x = σ * Real.log (m x) + Hbar := by
    intro x
    rw [hgrad_u]
    simp only [V, m, Hbar]
    rw [Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  set avg : ℝ := ∫ y in euclideanCell d, ψ y
  have hm_boltz : m = fun x => (Z⁻¹ * Real.exp (-avg / ν)) * Real.exp (-u x / ν) := by
    ext x
    simp only [m, u, avg]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hfp := (gaussian_boltzmann_stationary_fp hν (Z⁻¹ * Real.exp (-avg / ν))
    (hu_cd.of_le (by simp))).2.2
  rw [← hm_boltz] at hfp
  exact ⟨hZ_pos, hu_cd, hm_cd, hV_cd, hu_per, hm_per, hV_per, hm_pos, hu_zero, hm_mass, hhjb, hfp⟩

/-- Quadratic Hopf–Cole reduction on the torus: if `C²` periodic functions `(u, v)` solve the
coupled semilinear elliptic system (eq. (2.6) of `GPV`), then `m = exp((v - u) / 2)` is `C²`,
periodic, and strictly positive, and `(u, m)` solves the stationary quadratic HJB–Fokker–Planck
system with drift `P + ∇u` (eq. (2.4) of `GPV`).

Source: Gomes, Pimentel, and Voskanyan (2016), §2.2, eqs. (2.4)–(2.7), printed p. 16. -/
theorem torus_quadratic_hopf_cole_fp_reduction {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hu_per : AnalysisBase.Domains.IsPeriodic u) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hu_eq : ∀ x,
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u x‖ ^ 2 + V x = (v x - u x) / 2)
    (hv_eq : ∀ x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient v) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient v x‖ ^ 2 + V x = (v x - u x) / 2) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.exp ((v x - u x) / 2)
    ContDiff ℝ 2 m ∧
      AnalysisBase.Domains.IsPeriodic m ∧
      (∀ x, 0 < m x) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖P + gradient u x‖ ^ 2 + V x = Real.log (m x)) ∧
      (∀ x,
        -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • (P + gradient u y)) x).toLinearMap = 0) := by
  intro m
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (v x - u x) / 2
  have hw_cd : ContDiff ℝ 2 w := (hv_cd.sub hu_cd).div_const 2
  have hm_cd : ContDiff ℝ 2 m := Real.contDiff_exp.comp hw_cd
  have hm_per : IsPeriodic m := by
    intro k x
    dsimp only [m]
    rw [hv_per k x, hu_per k x]
  have hm_pos : ∀ x, 0 < m x := fun x => Real.exp_pos _
  have hhjb : ∀ x,
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u x‖ ^ 2 + V x = Real.log (m x) := by
    intro x
    simp only [m, Real.log_exp]
    exact hu_eq x
  have hgrad_w : gradient w = fun x => (1 / 2 : ℝ) • (gradient v x - gradient u x) := by
    ext1 x
    have hw_fun : w = fun y => (1 / 2 : ℝ) * v y + (-1 / 2 : ℝ) * u y + 0 := by
      ext y
      simp only [w]
      ring
    rw [hw_fun, gradient_linear_comb (1 / 2) (-1 / 2) 0
      (hv_cd.differentiable (by decide) x) (hu_cd.differentiable (by decide) x)]
    module
  have hgrad_m : gradient m = fun x => m x • gradient w x := by
    ext1 x
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hw_fderiv : HasFDerivAt w
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient w x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp (hw_cd.differentiable (by decide) x).hasGradientAt
    refine ((Real.hasDerivAt_exp (w x)).comp_hasFDerivAt x hw_fderiv).congr_fderiv ?_
    ext ξ
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, m, w]
  have hm_diff : Differentiable ℝ m := hm_cd.differentiable (by decide)
  have hgw_diff : Differentiable ℝ (gradient w) :=
    (contDiff_gradient_one hw_cd).differentiable (by decide)
  have hgu_diff : Differentiable ℝ (gradient u) :=
    (contDiff_gradient_one hu_cd).differentiable (by decide)
  have hgv_diff : Differentiable ℝ (gradient v) :=
    (contDiff_gradient_one hv_cd).differentiable (by decide)
  refine ⟨hm_cd, hm_per, hm_pos, hhjb, fun x => ?_⟩
  have hlap_m : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (gradient m) x).toLinearMap =
      ⟪gradient m x, gradient w x⟫ + m x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap := by
    rw [show fderiv ℝ (gradient m) x = fderiv ℝ (fun y => m y • gradient w y) x by rw [hgrad_m]]
    exact divergence_smul hm_diff hgw_diff x
  have hdiv_drift : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fun y => m y • (P + gradient u y)) x).toLinearMap =
      ⟪gradient m x, P + gradient u x⟫ +
        m x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => P + gradient u y) x).toLinearMap :=
    divergence_smul hm_diff ((differentiable_const P).add hgu_diff) x
  have hdiv_P_gu : fderiv ℝ (fun y => P + gradient u y) x = fderiv ℝ (gradient u) x := by
    have hadd : HasFDerivAt (fun y => P + gradient u y) (0 + fderiv ℝ (gradient u) x) x :=
      (hasFDerivAt_const P x).add (hgu_diff x).hasFDerivAt
    simpa only [zero_add] using hadd.fderiv
  have hlap_w : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (gradient w) x).toLinearMap =
      (1 / 2 : ℝ) * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (gradient v) x).toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (gradient u) x).toLinearMap) := by
    rw [hgrad_w]
    have hf : fderiv ℝ (fun y => (1 / 2 : ℝ) • (gradient v y - gradient u y)) x =
        (1 / 2 : ℝ) • (fderiv ℝ (gradient v) x - fderiv ℝ (gradient u) x) :=
      (((hgv_diff x).hasFDerivAt.sub (hgu_diff x).hasFDerivAt).const_smul (1 / 2 : ℝ)).fderiv
    rw [hf]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((1 / 2 : ℝ) • ((fderiv ℝ (gradient v) x).toLinearMap -
        (fderiv ℝ (gradient u) x).toLinearMap)) = _
    rw [map_smul, map_sub, smul_eq_mul]
  rw [hlap_m, hdiv_drift, hdiv_P_gu, hlap_w]
  have hgm_x : gradient m x = m x • ((1 / 2 : ℝ) • (gradient v x - gradient u x)) := by
    rw [congrFun hgrad_m x, congrFun hgrad_w x]
  have hgw_x : gradient w x = (1 / 2 : ℝ) • (gradient v x - gradient u x) :=
    congrFun hgrad_w x
  rw [hgm_x, hgw_x]
  set A : EuclideanSpace ℝ (Fin d) := P + gradient v x
  set B : EuclideanSpace ℝ (Fin d) := P + gradient u x
  have hAB : gradient v x - gradient u x = A - B := by
    simp only [A, B, add_sub_add_left_eq_sub]
  rw [hAB]
  have hquad : ⟪m x • ((1 / 2 : ℝ) • (A - B)), (1 / 2 : ℝ) • (A - B)⟫ +
      ⟪m x • ((1 / 2 : ℝ) • (A - B)), B⟫ =
      m x * ((1 / 4 : ℝ) * ‖A‖ ^ 2 - (1 / 4 : ℝ) * ‖B‖ ^ 2) := by
    have hnormA : ‖A‖ ^ 2 = ‖(A - B) + B‖ ^ 2 := by rw [sub_add_cancel]
    rw [hnormA, norm_add_sq_real (A - B) B]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    ring
  have hsub_eq : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradient v) x).toLinearMap +
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradient u) x).toLinearMap +
      (1 / 2 : ℝ) * ‖A‖ ^ 2 - (1 / 2 : ℝ) * ‖B‖ ^ 2 = 0 := by
    have h1 := hu_eq x
    have h2 := hv_eq x
    dsimp only [A, B]
    linarith
  have hsum_m := congrArg (fun z => m x * z) hsub_eq
  linarith [hquad, hsum_m]

/-- Classical stationary Lasry–Lions uniqueness on the torus for first- and second-order (`ν ≥ 0`)
quadratic mean-field games with drift `P`, potential `V`, and strictly Lasry–Lions monotone
coupling `F`.

Note: Equations (1.22)–(1.24) of Gomes, Pimentel, and Voskanyan (2016) (printed p. 13) alternate
between `ℝᵈ` and `𝕋ᵈ` when integrating by parts without boundary terms; this theorem states the
stationary periodic case uniformly over `euclideanCell d`. Subtracting the two Hamilton–Jacobi
equations cancels `V` and shows `F m₁ - F m₂` is smooth and periodic, so the monotonicity integral
is genuinely integrable without separate regularity hypotheses on `V` or `F`.

Source: Gomes, Pimentel, and Voskanyan (2016), §1.1.5, Theorem 1.3 (printed p. 13), and §6.1,
eq. (6.1) (printed p. 61). -/
theorem torus_quadratic_mfg_uniqueness {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    (P : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {u₁ u₂ m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ} {Hbar₁ Hbar₂ : ℝ}
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂)
    (hm₁ : ContDiff ℝ ∞ m₁) (hm₂ : ContDiff ℝ ∞ m₂)
    (hu₁_per : AnalysisBase.Domains.IsPeriodic u₁)
    (hu₂_per : AnalysisBase.Domains.IsPeriodic u₂)
    (hm₁_per : AnalysisBase.Domains.IsPeriodic m₁)
    (hm₂_per : AnalysisBase.Domains.IsPeriodic m₂)
    (hm₁_pos : ∀ x, 0 < m₁ x) (hm₂_pos : ∀ x, 0 < m₂ x)
    (hm₁_mass : (∫ x in AnalysisBase.Domains.euclideanCell d, m₁ x) = 1)
    (hm₂_mass : (∫ x in AnalysisBase.Domains.euclideanCell d, m₂ x) = 1)
    (hu₁_zero : (∫ x in AnalysisBase.Domains.euclideanCell d, u₁ x) = 0)
    (hu₂_zero : (∫ x in AnalysisBase.Domains.euclideanCell d, u₂ x) = 0)
    (hhjb₁ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₁) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u₁ x‖ ^ 2 + V x = F m₁ x + Hbar₁)
    (hhjb₂ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₂) x).toLinearMap +
        (1 / 2 : ℝ) * ‖P + gradient u₂ x‖ ^ 2 + V x = F m₂ x + Hbar₂)
    (hfp₁ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m₁) x).toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m₁ y • (P + gradient u₁ y)) x).toLinearMap = 0)
    (hfp₂ : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m₂) x).toLinearMap -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y => m₂ y • (P + gradient u₂ y)) x).toLinearMap = 0)
    (hmon : m₁ ≠ m₂ →
      0 < ∫ x in AnalysisBase.Domains.euclideanCell d, (F m₁ x - F m₂ x) * (m₁ x - m₂ x)) :
    m₁ = m₂ ∧ u₁ = u₂ ∧ Hbar₁ = Hbar₂ := by
  have _ := hν
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u₁ x - u₂ x
  have hw_cd : ContDiff ℝ ∞ w := hu₁.sub hu₂
  have hw_per : IsPeriodic w := fun k x => by
    dsimp only [w]
    rw [hu₁_per k x, hu₂_per k x]
  have hgrad_w : gradient w = fun x => gradient u₁ x - gradient u₂ x := by
    ext1 x
    have hw_fun : w = fun y => (1 : ℝ) * u₁ y + (-1 : ℝ) * u₂ y + 0 := by
      ext y
      simp only [w]
      ring
    rw [hw_fun, gradient_linear_comb 1 (-1) 0
      (hu₁.differentiable (by simp) x) (hu₂.differentiable (by simp) x)]
    module
  have hlap_w : ∀ x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₁) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u₂) x).toLinearMap := by
    intro x
    rw [hgrad_w]
    have hf : fderiv ℝ (fun y => gradient u₁ y - gradient u₂ y) x =
        fderiv ℝ (gradient u₁) x - fderiv ℝ (gradient u₂) x :=
      (((contDiff_gradient_top hu₁).differentiable (by simp) x).hasFDerivAt.sub
        ((contDiff_gradient_top hu₂).differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hf]
    exact map_sub (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)))
      (fderiv ℝ (gradient u₁) x).toLinearMap (fderiv ℝ (gradient u₂) x).toLinearMap
  -- Integrate `hfp₁ * w` and `hfp₂ * w` by parts over `euclideanCell d`
  let J₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => m₁ y • (P + gradient u₁ y)
  let J₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => m₂ y • (P + gradient u₂ y)
  have hJ₁_cd : ContDiff ℝ ∞ J₁ :=
    hm₁.smul (contDiff_const.add (contDiff_gradient_top hu₁))
  have hJ₂_cd : ContDiff ℝ ∞ J₂ :=
    hm₂.smul (contDiff_const.add (contDiff_gradient_top hu₂))
  have hJ₁_per : IsPeriodic J₁ := fun k y => by
    dsimp only [J₁]
    rw [hm₁_per k y, isPeriodic_gradient hu₁_per k y]
  have hJ₂_per : IsPeriodic J₂ := fun k y => by
    dsimp only [J₂]
    rw [hm₂_per k y, isPeriodic_gradient hu₂_per k y]
  have hfp_ibp : ∀ (m : EuclideanSpace ℝ (Fin d) → ℝ)
      (J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ m → IsPeriodic m → ContDiff ℝ ∞ J → IsPeriodic J →
      (∀ x, -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap = 0) →
      -ν * (∫ x in euclideanCell d, m x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap) +
        (∫ x in euclideanCell d, ⟪J x, gradient w x⟫) = 0 := by
    intro m J hm hm_per hJ hJ_per hfp
    have hzero : (∫ x in euclideanCell d,
        (-ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap) * w x) = 0 := by
      simp_rw [hfp, zero_mul]
      simp
    have hsplit : ∀ x,
        (-ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap) * w x =
        (-ν) * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (gradient m) x).toLinearMap * w x) -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap * w x :=
      fun x => by ring
    simp_rw [hsplit] at hzero
    have hint1 : IntegrableOn (fun x => (-ν) * (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradient m) x).toLinearMap * w x)) (euclideanCell d) :=
      integrableOn_euclideanCell
        (continuous_const.mul ((contDiff_laplacian_top hm).continuous.mul hw_cd.continuous))
    have hint2 : IntegrableOn (fun x =>
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap * w x)
        (euclideanCell d) := by
      have hdiv_cont : Continuous (fun x =>
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap) := by
        have heq : (fun x =>
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap) =
            fun x => ∑ i : Fin d,
              partialDeriv i (fun y => ⟪EuclideanSpace.basisFun (Fin d) ℝ i, J y⟫) x := by
          ext x
          exact trace_fderiv_eq_sum_partialDeriv (hJ.differentiable (by simp) x)
        rw [heq]
        exact continuous_finsetSum _ fun i _ =>
          (contDiff_partialDeriv_top
            ((innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).contDiff.comp hJ) i).continuous
      exact integrableOn_euclideanCell (hdiv_cont.mul hw_cd.continuous)
    rw [integral_sub hint1 hint2, integral_const_mul,
      integral_cell_laplacian_mul_comm hm hm_per hw_cd hw_per,
      integral_cell_divergence_mul hJ hJ_per hw_cd hw_per] at hzero
    linarith
  have hfp₁_int := hfp_ibp m₁ J₁ hm₁ hm₁_per hJ₁_cd hJ₁_per hfp₁
  have hfp₂_int := hfp_ibp m₂ J₂ hm₂ hm₂_per hJ₂_cd hJ₂_per hfp₂
  -- Subtract HJB equations to express `(F m₁ x - F m₂ x) * (m₁ x - m₂ x)` via smooth terms
  have hhjb_diff : ∀ x,
      F m₁ x - F m₂ x =
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap +
          (1 / 2 : ℝ) * (‖P + gradient u₁ x‖ ^ 2 - ‖P + gradient u₂ x‖ ^ 2) -
          (Hbar₁ - Hbar₂) := by
    intro x
    rw [hlap_w x]
    linarith [hhjb₁ x, hhjb₂ x]
  have hF_prod : ∀ x,
      (F m₁ x - F m₂ x) * (m₁ x - m₂ x) =
        (-ν) * (m₁ x *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap -
          m₂ x *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap) +
        (1 / 2 : ℝ) * (‖P + gradient u₁ x‖ ^ 2 - ‖P + gradient u₂ x‖ ^ 2) * (m₁ x - m₂ x) -
        (Hbar₁ - Hbar₂) * (m₁ x - m₂ x) := by
    intro x
    rw [hhjb_diff x]
    ring
  have hint_m₁ : IntegrableOn m₁ (euclideanCell d) := integrableOn_euclideanCell hm₁.continuous
  have hint_m₂ : IntegrableOn m₂ (euclideanCell d) := integrableOn_euclideanCell hm₂.continuous
  have hint_lap₁ : IntegrableOn (fun x => m₁ x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap)
      (euclideanCell d) :=
    integrableOn_euclideanCell (hm₁.continuous.mul (contDiff_laplacian_top hw_cd).continuous)
  have hint_lap₂ : IntegrableOn (fun x => m₂ x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap)
      (euclideanCell d) :=
    integrableOn_euclideanCell (hm₂.continuous.mul (contDiff_laplacian_top hw_cd).continuous)
  have hgu₁_cont : Continuous (gradient u₁) := (contDiff_gradient_top hu₁).continuous
  have hgu₂_cont : Continuous (gradient u₂) := (contDiff_gradient_top hu₂).continuous
  have hint_ham : IntegrableOn (fun x =>
      (1 / 2 : ℝ) * (‖P + gradient u₁ x‖ ^ 2 - ‖P + gradient u₂ x‖ ^ 2) * (m₁ x - m₂ x))
      (euclideanCell d) :=
    integrableOn_euclideanCell ((continuous_const.mul
      (((continuous_const.add hgu₁_cont).norm.pow 2).sub
        ((continuous_const.add hgu₂_cont).norm.pow 2))).mul (hm₁.continuous.sub hm₂.continuous))
  have hint_hbar : IntegrableOn (fun x => (Hbar₁ - Hbar₂) * (m₁ x - m₂ x)) (euclideanCell d) :=
    (hint_m₁.sub hint_m₂).const_mul (Hbar₁ - Hbar₂)
  have hint_J₁ : IntegrableOn (fun x => ⟪J₁ x, gradient w x⟫) (euclideanCell d) :=
    integrableOn_euclideanCell (hJ₁_cd.continuous.inner (contDiff_gradient_top hw_cd).continuous)
  have hint_J₂ : IntegrableOn (fun x => ⟪J₂ x, gradient w x⟫) (euclideanCell d) :=
    integrableOn_euclideanCell (hJ₂_cd.continuous.inner (contDiff_gradient_top hw_cd).continuous)
  have henergy_int :
      (∫ x in euclideanCell d, (F m₁ x - F m₂ x) * (m₁ x - m₂ x)) =
        -(∫ x in euclideanCell d,
          (1 / 2 : ℝ) * (m₁ x + m₂ x) * ‖gradient u₁ x - gradient u₂ x‖ ^ 2) := by
    simp_rw [hF_prod]
    have hint_lap_scaled : IntegrableOn (fun x => (-ν) * (m₁ x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap -
        m₂ x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap))
        (euclideanCell d) :=
      (hint_lap₁.sub hint_lap₂).const_mul (-ν)
    have hint_part1 : IntegrableOn (fun x => (-ν) * (m₁ x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap -
        m₂ x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap) +
        (1 / 2 : ℝ) * (‖P + gradient u₁ x‖ ^ 2 - ‖P + gradient u₂ x‖ ^ 2) * (m₁ x - m₂ x))
        (euclideanCell d) :=
      hint_lap_scaled.add hint_ham
    have hint_J_neg : IntegrableOn
        (fun x => -(⟪J₁ x, gradient w x⟫ - ⟪J₂ x, gradient w x⟫)) (euclideanCell d) :=
      (hint_J₁.sub hint_J₂).neg
    rw [integral_sub hint_part1 hint_hbar,
      integral_add hint_lap_scaled hint_ham,
      integral_const_mul, integral_sub hint_lap₁ hint_lap₂,
      integral_const_mul, integral_sub hint_m₁ hint_m₂, hm₁_mass, hm₂_mass, sub_self, mul_zero,
      sub_zero]
    have hlap_cancel : (-ν) * ((∫ x in euclideanCell d, m₁ x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap) -
        ∫ x in euclideanCell d, m₂ x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient w) x).toLinearMap) =
        -(∫ x in euclideanCell d, (⟪J₁ x, gradient w x⟫ - ⟪J₂ x, gradient w x⟫)) := by
      rw [integral_sub hint_J₁ hint_J₂]
      linarith [hfp₁_int, hfp₂_int]
    rw [hlap_cancel, ← integral_neg, ← integral_add hint_J_neg hint_ham, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [J₁, J₂]
    rw [congrFun hgrad_w x]
    set A : EuclideanSpace ℝ (Fin d) := P + gradient u₁ x
    set B : EuclideanSpace ℝ (Fin d) := P + gradient u₂ x
    have hAB : gradient u₁ x - gradient u₂ x = A - B := by
      simp only [A, B, add_sub_add_left_eq_sub]
    rw [hAB, norm_sub_sq_real A B]
    simp only [inner_smul_left, inner_sub_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm B A]
    ring
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => (1 / 2 : ℝ) * (m₁ x + m₂ x) * ‖gradient u₁ x - gradient u₂ x‖ ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.mul (hm₁.continuous.add hm₂.continuous)).mul
      ((hgu₁_cont.sub hgu₂_cont).norm.pow 2)
  have hg_per : IsPeriodic g := fun k x => by
    dsimp only [g]
    rw [hm₁_per k x, hm₂_per k x, isPeriodic_gradient hu₁_per k x, isPeriodic_gradient hu₂_per k x]
  have hg_nn : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (mul_nonneg (by norm_num) (add_pos (hm₁_pos x) (hm₂_pos x)).le) (sq_nonneg _)
  have hmeas : MeasurableSet (euclideanCell d) :=
    (MeasurableSet.univ_pi' (fun _ : Fin d => measurableSet_Ioc)).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hg_int_nn : 0 ≤ ∫ x in euclideanCell d, g x :=
    setIntegral_nonneg hmeas fun x _ => hg_nn x
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have hpos := hmon hne
    linarith [henergy_int, hg_int_nn]
  subst hm_eq
  have hF_zero : (∫ x in euclideanCell d, (F m₁ x - F m₁ x) * (m₁ x - m₁ x)) = 0 := by
    simp
  have hg_int_zero : (∫ x in euclideanCell d, g x) = 0 := by
    linarith [henergy_int, hF_zero]
  have hg_zero : ∀ x, g x = 0 :=
    eq_zero_of_nonneg_of_cell_integral_zero hg_cont hg_per hg_nn hg_int_zero
  have hfderiv_w_zero : ∀ x, fderiv ℝ w x = 0 := by
    intro x
    have hpos_m : 0 < (1 / 2 : ℝ) * (m₁ x + m₁ x) :=
      mul_pos (by norm_num) (add_pos (hm₁_pos x) (hm₁_pos x))
    have hsq_zero : ‖gradient u₁ x - gradient u₂ x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (hg_zero x)).resolve_left hpos_m.ne'
    have hgw_zero : gradient w x = 0 := by
      rw [congrFun hgrad_w x]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have hw_fderiv := hasGradientAt_iff_hasFDerivAt.mp
      (hw_cd.differentiable (by simp) x).hasGradientAt
    rw [hw_fderiv.fderiv, hgw_zero, map_zero]
  have hw_const : ∀ x, w x = w 0 :=
    fun x => _root_.is_const_of_fderiv_eq_zero (hw_cd.differentiable (by simp)) hfderiv_w_zero x 0
  have hw0 : w 0 = 0 := by
    have hint_u₁ : IntegrableOn u₁ (euclideanCell d) := integrableOn_euclideanCell hu₁.continuous
    have hint_u₂ : IntegrableOn u₂ (euclideanCell d) := integrableOn_euclideanCell hu₂.continuous
    have hint_w : (∫ x in euclideanCell d, w x) = 0 := by
      change (∫ x in euclideanCell d, (u₁ x - u₂ x)) = 0
      rw [integral_sub hint_u₁ hint_u₂, hu₁_zero, hu₂_zero, sub_self]
    simp_rw [hw_const] at hint_w
    rwa [setIntegral_euclideanCell_const] at hint_w
  have hu_eq : u₁ = u₂ := by
    ext x
    have hx := hw_const x
    rw [hw0] at hx
    exact sub_eq_zero.mp hx
  subst hu_eq
  have hHbar_eq : Hbar₁ = Hbar₂ := by
    linarith [hhjb₁ 0, hhjb₂ 0]
  exact ⟨rfl, rfl, hHbar_eq⟩

end MFG.LinearQuadratic

end
