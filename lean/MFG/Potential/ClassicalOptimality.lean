/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Potential.Defect
import AnalysisBase.Convex.Subgradient
import AnalysisBase.Sobolev.CylinderGreen
import MFG.Spec.Potential.Basic

/-!
# Classical Variational Optimality and Saddle-Point Structure for Potential MFGs

This module establishes the classical primal–dual variational theory for time-dependent and
stationary potential mean-field games on periodic domains (Group P2 of
`docs/POTENTIAL_MFG_PLAN.md`):

* `MFG.Potential.cylinder_primal_dual_weak_duality_c1`: weak duality `-J_dual ≤ J_primal` on
  `(0, T) × 𝕋^d` between `C¹` subterminal potentials and nonnegative finite-action density-flux
  triples satisfying the weak continuity equation.
* `MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual`: zero duality gap and
  simultaneous primal and dual optimality for classical potential-MFG solutions satisfying
  Hamilton–Jacobi and terminal vacuum complementarity.
* `MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange`: first-variation derivation of
  the Hamilton–Jacobi vacuum complementarity relation and weak continuity equation for smooth
  primal minimizers on `(0, T) × 𝕋^d`.
* `MFG.Potential.torus_stationary_potential_mfg_saddle_point`: stationary/ergodic primal–dual
  characterization on `𝕋^d` for arbitrary viscosity `ν : ℝ` (covering both first-order `ν = 0`
  and viscous `ν > 0` stationary potential MFGs).

## References

* D. A. Gomes and M. Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann
  Boundary Conditions*, ESAIM: Control Optim. Calc. Var. **32** (2026), Paper No. 20
  (`gomesTimeDependentFirstOrder2024`), §2.2, pp. 6–7, §3.1, Propositions 3.1 & 3.2, pp. 9–10,
  and §6, proof of Theorem 2.6, pp. 26–28.
* D. Gomes, E. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016) (`GPV`), §1.2.4, pp. 9–11, and §4.3.2, pp. 63–66.
* I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, SIAM (1999) (`Ekeland`),
  Chapter III, §4, Theorem 4.1, pp. 59–61.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal ContDiff Topology
open AnalysisBase.Convex AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace MFG.Potential

/-! ### Private Boundedness, Integrability, and Measurability Helpers -/

private theorem integrable_mul_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f ψ : α → ℝ} (hf : Integrable f μ) (hψ : MemLp ψ ⊤ μ) :
    Integrable (fun z => f z * ψ z) μ :=
  ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    (memLp_one_iff_integrable.mpr hf) hψ).integrable le_rfl

private theorem integrable_inner_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {d : ℕ} {w ψ : α → EuclideanSpace ℝ (Fin d)}
    (hw : Integrable w μ) (hψ : MemLp ψ ⊤ μ) :
    Integrable (fun z => ⟪w z, ψ z⟫) μ :=
  ((innerSL ℝ).memLp_of_bilin 1 (memLp_one_iff_integrable.mpr hw) hψ).integrable le_rfl

private theorem integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ z, (f z + g z + h z) ∂μ) = (∫ z, f z ∂μ) + (∫ z, g z ∂μ) + (∫ z, h z ∂μ) := by
  have hfg : Integrable (fun z => f z + g z) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

private theorem integral_add3_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h k : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) :
    (∫ z, (f z + g z + h z - k z) ∂μ) =
      (∫ z, f z ∂μ) + (∫ z, g z ∂μ) + (∫ z, h z ∂μ) - (∫ z, k z ∂μ) := by
  have hfgh : Integrable (fun z => f z + g z + h z) μ := (hf.add hg).add hh
  rw [integral_sub hfgh hk, integral_add3 hf hg hh]

private theorem c1SpaceGrad_memLp_top {d : ℕ} (v : C1PeriodicTest d) (T : ℝ) :
    MemLp (c1SpaceGrad v) ⊤ (cylinderMeasure d T) :=
  MemLp.of_eval_piLp fun i => v.spaceDeriv_memLp_top T i

private theorem c1TimeDeriv_measurable {d : ℕ} (v : C1PeriodicTest d) :
    Measurable v.timeDeriv :=
  ((v.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
    (cylinderSection_measurable d)

private theorem c1SpaceGrad_stronglyMeasurable {d : ℕ} (v : C1PeriodicTest d) :
    StronglyMeasurable (c1SpaceGrad v) :=
  ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (Measurable.of_eval fun _ =>
      ((v.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
        (cylinderSection_measurable d))).stronglyMeasurable

private theorem smoothTorusGrad_memLp_top {d : ℕ} (v : SmoothPeriodic d) :
    MemLp (smoothTorusGrad v) ⊤ (torusMeasure d) :=
  MemLp.of_eval_piLp fun i => v.derivToTorus_memLp_top i

private theorem smoothTorusLaplacian_memLp_top {d : ℕ} (v : SmoothPeriodic d) :
    MemLp (smoothTorusLaplacian v) ⊤ (torusMeasure d) := by
  refine continuous_comp_torusSection_memLp_top (continuous_finsetSum Finset.univ fun i _ => ?_)
  have hpd1 : ContDiff ℝ ∞ (partialDeriv i v) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
      (v.smooth.fderiv_right (by simp))
  exact (hpd1.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem ae_norm_bound_of_memLp_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {ψ : α → E} (hψ : MemLp ψ ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ, ‖ψ z‖ ≤ C := by
  have hlt : eLpNormEssSup ψ μ < ⊤ := eLpNormEssSup_le_eLpNorm_top.trans_lt hψ.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  refine ⟨(C : ℝ), C.coe_nonneg, ?_⟩
  filter_upwards [hC] with z hz
  exact_mod_cast hz

/-! ### Group P2.1 & P2.2: Cylinder Weak Duality and Converse Verification -/

/-- Weak duality on `(0, T) × 𝕋^d` between any `C¹` periodic primal test `v` satisfying
`v(T, ·) ≤ uT` a.e. and any nonnegative finite-action density-flux pair `(m, w)` with initial
density `m0` and terminal density `mT ≥ 0`: `-J_dual(m, w, mT) ≤ J_primal(v)`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §3.1, Proposition 3.2, pp. 9–10,
and §6, proof of Theorem 2.6, pp. 26–27; Gomes, Pimentel & Voskanyan (`GPV`), §1.2.4, pp. 10–11;
Ekeland & Témam (`Ekeland`), Ch. III, §4, Theorem 4.1, pp. 59–61.
Representation note: stated with explicit a.e. finiteness (`hconj_fin`, `hpersp_fin`) and Bochner
integrability hypotheses (`hm_int`, `hw_int`, `hF_int`, `hpersp_int`, `hconj_int`, `hm0_int`,
`hmT_int`, `huTmT_int`) so every integral is genuine and no totalized `0` value enters. -/
theorem cylinder_primal_dual_weak_duality_c1
    {d : ℕ} {T : ℝ}
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {m0 mT uT : UnitAddTorus (Fin d) → ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {w : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (v : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hF_deriv : ∀ z m, 0 ≤ m → HasDerivWithinAt (F z) (f z m) (Ici 0) m)
    (hm_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmT_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ mT x)
    (hvT : ∀ᵐ x ∂torusMeasure d, v.toCylinder (T, x) ≤ uT x)
    (hconj_fin : ∀ᵐ z ∂cylinderMeasure d T,
      conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hpersp_fin : ∀ᵐ z ∂cylinderMeasure d T,
      perspective (hamiltonianLagrangian (H z)) (m z) (w z) < ⊤)
    (hcont : (∫ z, (m z * v.timeDeriv z + ⟪w z, c1SpaceGrad v z⟫)
        ∂cylinderMeasure d T) =
      (∫ x, mT x * v.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d))
    (hm_int : Integrable m (cylinderMeasure d T))
    (hw_int : Integrable w (cylinderMeasure d T))
    (hF_int : Integrable (fun z => F z (m z)) (cylinderMeasure d T))
    (hpersp_int : Integrable
      (fun z => (perspective (hamiltonianLagrangian (H z)) (m z) (w z)).toReal)
      (cylinderMeasure d T))
    (hconj_int : Integrable
      (fun z => (conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
      (cylinderMeasure d T))
    (hm0_int : Integrable m0 (torusMeasure d))
    (hmT_int : Integrable mT (torusMeasure d))
    (huTmT_int : Integrable (fun x => uT x * mT x) (torusMeasure d)) :
    -((∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z) (w z)).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        ∫ x, uT x * mT x ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        ∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d := by
  let _ := hm0_int
  let c_v : ℝ × UnitAddTorus (Fin d) → ℝ := fun z =>
    (conjugate (halfLineExtend (F z))
      ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
  let d_w : ℝ × UnitAddTorus (Fin d) → ℝ := fun z =>
    (perspective (hamiltonianLagrangian (H z)) (m z) (w z)).toReal + F z (m z)
  let q_v : ℝ × UnitAddTorus (Fin d) → ℝ := fun z =>
    m z * v.timeDeriv z + ⟪w z, c1SpaceGrad v z⟫
  have hcont_int : Integrable q_v (cylinderMeasure d T) :=
    (integrable_mul_memLp_top hm_int (v.timeDeriv_memLp_top T)).add
      (integrable_inner_memLp_top hw_int (c1SpaceGrad_memLp_top v T))
  have hdual_int : Integrable d_w (cylinderMeasure d T) := hpersp_int.add hF_int
  have hsum_ae : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ c_v z + d_w z + q_v z := by
    filter_upwards [hm_nonneg, hconj_fin, hpersp_fin] with z hmz hc_fin hp_fin
    have h1 := (coupling_fenchel_defect_nonneg_and_eq_zero_iff
      (hf_mono z) (hF_deriv z) hmz hc_fin).1
    have h2 := hamiltonian_flux_defect_nonneg (H z) hmz (p := c1SpaceGrad v z) hp_fin
    dsimp [c_v, d_w, q_v]
    linarith
  have hint_nonneg := integral_nonneg_of_ae hsum_ae
  rw [integral_add3 hconj_int hdual_int hcont_int] at hint_nonneg
  have hterm_le : (∫ x, mT x * v.toCylinder (T, x) ∂torusMeasure d) ≤
      ∫ x, uT x * mT x ∂torusMeasure d := by
    refine integral_mono_ae (integrable_mul_memLp_top hmT_int (v.slice_memLp_top T)) huTmT_int ?_
    filter_upwards [hmT_nonneg, hvT] with x hmTx hvTx
    nlinarith
  dsimp only [c_v, d_w, q_v] at hint_nonneg
  linarith [hint_nonneg, hcont, hterm_le]

/-- Converse verification theorem on `(0, T) × 𝕋^d`: if `(u, m, mT)` satisfies the potential-MFG
Hamilton–Jacobi and terminal complementarity relations and the weak continuity equation with flux
`w = -m • dH(·, ∇_x u)`, then `(u, (m, w, mT))` has zero duality gap and simultaneously minimizes
the primal functional over `C¹` subterminal competitors and the dual functional over finite-action
transport competitors.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §3.1, Propositions 3.1 & 3.2,
pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–28; Gomes, Pimentel & Voskanyan (`GPV`), §1.2.4,
pp. 10–11.
Representation note: terminal inequality `u(T, ·) ≤ uT` with complementarity `(0 < mT → u(T) = uT)`
matches both classical terminal equality `u(T) = uT` and the relaxed subterminal boundary behavior
of first-order potential MFGs. -/
theorem cylinder_classical_solution_minimizes_primal_and_dual
    {d : ℕ} {T : ℝ}
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m0 mT uT : UnitAddTorus (Fin d) → ℝ}
    {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    (u : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hF_deriv : ∀ z s, 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Ici 0) s)
    (hH_conv : ∀ z, ConvexOn ℝ univ (H z))
    (hH_diff : ∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p)
    (hm_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hmT_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ mT x)
    (huT_comp : ∀ᵐ x ∂torusMeasure d,
      u.toCylinder (T, x) ≤ uT x ∧ (0 < mT x → u.toCylinder (T, x) = uT x))
    (hHJ_comp : ∀ᵐ z ∂cylinderMeasure d T,
      -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧
        (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z)))
    (hconj_u_fin : ∀ᵐ z ∂cylinderMeasure d T,
      conjugate (halfLineExtend (F z))
        ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hcont : ∀ v : C1PeriodicTest d,
      (∫ z, (m z * v.timeDeriv z +
          ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad v z⟫) ∂cylinderMeasure d T) =
        (∫ x, mT x * v.toCylinder (T, x) ∂torusMeasure d) -
          (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d))
    (hm_int : Integrable m (cylinderMeasure d T))
    (hw_int : Integrable (fun z => -m z • dH z (c1SpaceGrad u z)) (cylinderMeasure d T))
    (hF_int : Integrable (fun z => F z (m z)) (cylinderMeasure d T))
    (hpersp_int : Integrable
      (fun z => (perspective (hamiltonianLagrangian (H z)) (m z)
        (-m z • dH z (c1SpaceGrad u z))).toReal)
      (cylinderMeasure d T))
    (hconj_u_int : Integrable
      (fun z => (conjugate (halfLineExtend (F z))
        ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
      (cylinderMeasure d T))
    (hm0_int : Integrable m0 (torusMeasure d))
    (hmT_int : Integrable mT (torusMeasure d))
    (huTmT_int : Integrable (fun x => uT x * mT x) (torusMeasure d)) :
    (((∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        ∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) +
      ((∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z)
          (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        ∫ x, uT x * mT x ∂torusMeasure d) = 0) ∧
    (∀ v : C1PeriodicTest d,
      (∀ᵐ x ∂torusMeasure d, v.toCylinder (T, x) ≤ uT x) →
      (∀ᵐ z ∂cylinderMeasure d T,
        conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ) < ⊤) →
      Integrable (fun z => (conjugate (halfLineExtend (F z))
        ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal)
        (cylinderMeasure d T) →
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-v.timeDeriv z + H z (c1SpaceGrad v z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * v.toCylinder (0, x) ∂torusMeasure d)) ∧
    (∀ (m' : ℝ × UnitAddTorus (Fin d) → ℝ)
        (w' : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
        (mT' : UnitAddTorus (Fin d) → ℝ),
      (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m' z) →
      (∀ᵐ x ∂torusMeasure d, 0 ≤ mT' x) →
      (∀ᵐ z ∂cylinderMeasure d T,
        perspective (hamiltonianLagrangian (H z)) (m' z) (w' z) < ⊤) →
      ((∫ z, (m' z * u.timeDeriv z + ⟪w' z, c1SpaceGrad u z⟫) ∂cylinderMeasure d T) =
        (∫ x, mT' x * u.toCylinder (T, x) ∂torusMeasure d) -
          (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d)) →
      Integrable m' (cylinderMeasure d T) →
      Integrable w' (cylinderMeasure d T) →
      Integrable (fun z => F z (m' z)) (cylinderMeasure d T) →
      Integrable (fun z =>
        (perspective (hamiltonianLagrangian (H z)) (m' z) (w' z)).toReal)
        (cylinderMeasure d T) →
      Integrable mT' (torusMeasure d) →
      Integrable (fun x => uT x * mT' x) (torusMeasure d) →
      (∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z)
          (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z))
          ∂cylinderMeasure d T) +
        (∫ x, uT x * mT x ∂torusMeasure d) ≤
      (∫ z, ((perspective (hamiltonianLagrangian (H z)) (m' z) (w' z)).toReal + F z (m' z))
          ∂cylinderMeasure d T) +
        (∫ x, uT x * mT' x ∂torusMeasure d)) := by
  let c_u : ℝ × UnitAddTorus (Fin d) → ℝ := fun z =>
    (conjugate (halfLineExtend (F z))
      ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
  let d_u : ℝ × UnitAddTorus (Fin d) → ℝ := fun z =>
    (perspective (hamiltonianLagrangian (H z)) (m z)
      (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z)
  let q_u : ℝ × UnitAddTorus (Fin d) → ℝ := fun z =>
    m z * u.timeDeriv z + ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad u z⟫
  have hpersp_u_fin : ∀ᵐ z ∂cylinderMeasure d T,
      perspective (hamiltonianLagrangian (H z)) (m z) (-m z • dH z (c1SpaceGrad u z)) < ⊤ := by
    filter_upwards [hm_nonneg] with z hmz
    exact ((hamiltonian_flux_defect_eq_zero_iff (hH_conv z)
      (hH_diff z (c1SpaceGrad u z)) hmz (-m z • dH z (c1SpaceGrad u z))).1.mpr rfl).1
  have hzero_ae : ∀ᵐ z ∂cylinderMeasure d T, c_u z + d_u z + q_u z = 0 := by
    filter_upwards [hm_nonneg, hHJ_comp, hconj_u_fin] with z hmz hHJ hc_fin
    have hcomp_or : (0 < m z ∧ -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z)) ∨
        (m z = 0 ∧ -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z 0) := by
      rcases hmz.eq_or_lt with hm0 | hm_pos
      · exact Or.inr ⟨hm0.symm, hm0 ▸ hHJ.1⟩
      · exact Or.inl ⟨hm_pos, hHJ.2 hm_pos⟩
    have h1 := (coupling_fenchel_defect_nonneg_and_eq_zero_iff
      (hf_mono z) (hF_deriv z) hmz hc_fin).2.mpr hcomp_or
    have h2 := ((hamiltonian_flux_defect_eq_zero_iff (hH_conv z)
      (hH_diff z (c1SpaceGrad u z)) hmz (-m z • dH z (c1SpaceGrad u z))).1.mpr rfl).2
    dsimp [c_u, d_u, q_u]
    linarith
  have hcont_int : Integrable q_u (cylinderMeasure d T) :=
    (integrable_mul_memLp_top hm_int (u.timeDeriv_memLp_top T)).add
      (integrable_inner_memLp_top hw_int (c1SpaceGrad_memLp_top u T))
  have hdual_int : Integrable d_u (cylinderMeasure d T) := hpersp_int.add hF_int
  have hint_zero : (∫ z, (c_u z + d_u z + q_u z) ∂cylinderMeasure d T) = 0 := by
    rw [integral_congr_ae hzero_ae, integral_zero]
  rw [integral_add3 hconj_u_int hdual_int hcont_int] at hint_zero
  have hterm_eq : (∫ x, mT x * u.toCylinder (T, x) ∂torusMeasure d) =
      ∫ x, uT x * mT x ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [hmT_nonneg, huT_comp] with x hmTx huTx
    rcases hmTx.eq_or_lt with hm0 | hm_pos
    · simp [← hm0]
    · rw [huTx.2 hm_pos, mul_comm]
  dsimp only [c_u, d_u, q_u] at hint_zero
  have hgap :
      ((∫ z, (conjugate (halfLineExtend (F z))
            ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
            ∂cylinderMeasure d T) -
          ∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) +
        ((∫ z, ((perspective (hamiltonianLagrangian (H z)) (m z)
            (-m z • dH z (c1SpaceGrad u z))).toReal + F z (m z))
            ∂cylinderMeasure d T) +
          ∫ x, uT x * mT x ∂torusMeasure d) = 0 := by
    linarith [hint_zero, hcont u, hterm_eq]
  refine ⟨hgap, ?_, ?_⟩
  · intro v hvT hconj_v_fin hconj_v_int
    have hwd := cylinder_primal_dual_weak_duality_c1 v hf_mono hF_deriv hm_nonneg hmT_nonneg hvT
      hconj_v_fin hpersp_u_fin (hcont v) hm_int hw_int hF_int hpersp_int hconj_v_int
      hm0_int hmT_int huTmT_int
    linarith [hgap, hwd]
  · intro m' w' mT' hm'_nonneg hmT'_nonneg hpersp'_fin hcont' hm'_int hw'_int hF'_int
      hpersp'_int hmT'_int huTmT'_int
    have huT_le : ∀ᵐ x ∂torusMeasure d, u.toCylinder (T, x) ≤ uT x :=
      huT_comp.mono fun _ hx => hx.1
    have hwd := cylinder_primal_dual_weak_duality_c1 u hf_mono hF_deriv hm'_nonneg hmT'_nonneg
      huT_le hconj_u_fin hpersp'_fin hcont' hm'_int hw'_int hF'_int hpersp'_int hconj_u_int
      hm0_int hmT'_int huTmT'_int
    linarith [hgap, hwd]

/-! ### Private Helpers for Smooth Primal Euler–Lagrange Complementarity (P2.3) -/

private theorem tendsto_inv_nhdsWithin_zero :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
    Eventually.of_forall fun _ => mem_compl_singleton_iff.mpr (by positivity)⟩

private theorem measurable_caratheodory {α : Type*} [MeasurableSpace α] {d : ℕ}
    {H : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cont : ∀ z, Continuous (H z)) (hH_meas : ∀ p, Measurable (fun z => H z p))
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : StronglyMeasurable g) :
    Measurable (fun z => H z (g z)) := by
  refine measurable_of_tendsto_metrizable (f := fun n z => H z (hg.approx n z)) (fun n => ?_) ?_
  · let s := hg.approx n
    have hsum : (fun z => H z (s z)) =
        fun z => ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun z' => H z' y) z := by
      funext z
      rw [Finset.sum_eq_single (s z)]
      · simp
      · intro y _ hy
        exact indicator_of_notMem (fun hz => hy (Eq.symm hz)) _
      · exact fun hnot => absurd (s.mem_range_self z) hnot
    rw [hsum]
    exact Finset.measurable_fun_sum s.range fun y _ =>
      (hH_meas y).indicator (s.measurableSet_fiber y)
  · rw [tendsto_pi_nhds]
    exact fun z => ((hH_cont z).tendsto (g z)).comp (hg.tendsto_approx z)

private theorem stronglyMeasurable_dH_comp {α : Type*} [MeasurableSpace α] {d : ℕ}
    {H : α → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : α → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hH_diff : ∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p)
    (hH_meas : ∀ p, Measurable (fun z => H z p))
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun z => dH z (g z)) := by
  have hH_cont : ∀ z, Continuous (H z) :=
    fun z => Differentiable.continuous fun p => (hH_diff z p).differentiableAt
  have hcoord : ∀ i : Fin d, Measurable (fun z => (dH z (g z)) i) := by
    intro i
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) z => ((n : ℝ) + 1) * (H z (g z + ((n : ℝ) + 1)⁻¹ • ei) - H z (g z)))
      (fun n => measurable_const.mul
        ((measurable_caratheodory hH_cont hH_meas (hg.add stronglyMeasurable_const)).sub
          (measurable_caratheodory hH_cont hH_meas hg))) ?_
    rw [tendsto_pi_nhds]
    intro z
    have hline : HasDerivAt (fun t : ℝ => g z + t • ei) ei 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add (g z)
    have hH_at : HasFDerivAt (H z) (innerSL ℝ (dH z (g z))) (g z + (0 : ℝ) • ei) := by
      simpa using hH_diff z (g z)
    have hderiv : HasDerivAt (fun t : ℝ => H z (g z + t • ei)) ((dH z (g z)) i) 0 := by
      have hd := hH_at.comp_hasDerivAt 0 hline
      have hinner : ⟪dH z (g z), ei⟫ = (dH z (g z)) i := by simp [ei, PiLp.inner_apply]
      simpa [Function.comp_def, innerSL_apply_apply, hinner] using hd
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp tendsto_inv_nhdsWithin_zero).congr
      fun n => ?_
    dsimp [Function.comp_def]
    simp [inv_inv]
  have hmeas_vec : Measurable (fun z => dH z (g z)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (Measurable.of_eval hcoord)
  exact hmeas_vec.stronglyMeasurable

/-! ### Group P2.3: Smooth Primal Minimizer Euler–Lagrange Complementarity -/

/-- First variation of the smooth primal potential-MFG functional on `(0, T) × 𝕋^d` (with vacuum
complementarity retained): if `u : C1PeriodicTest d` minimizes the primal functional along every
perturbation `u + ε φ` with `φ.VanishesAt T`, then there exists an integrable density `m ≥ 0`
satisfying a.e. Hamilton–Jacobi vacuum complementarity `-∂_t u + H(z, ∇_x u) ≤ f(z, m)` (with
equality where `m > 0`) and the weak continuity equation with drift `-dH(z, ∇_x u)`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §3.1, Proposition 3.1, p. 9
(repaired in the vacuum region `{m = 0}` using §2.2, eq. (2.11) and Remark 2.3, pp. 6–7, where
`(F_z^*)'(α) = 0` yields `α ≤ f(z, 0)` rather than equality `α = f(z, 0)`); Gomes, Pimentel &
Voskanyan (`GPV`), §1.2.4, pp. 10–11.
Representation note: perturbations `u + ε φ` are written directly in terms of `u.timeDeriv +
ε * φ.timeDeriv` and `c1SpaceGrad u + ε • c1SpaceGrad φ` to avoid requiring an algebraic module
structure on `C1PeriodicTest d`, and tests satisfy `φ.VanishesAt T` so no terminal `mT` trace is
needed (`u(T, ·) + ε φ(T, ·) = u(T, ·)` identically). -/
theorem cylinder_smooth_primal_minimizer_euler_lagrange
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f F : (ℝ × UnitAddTorus (Fin d)) → ℝ → ℝ}
    {H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m0 : UnitAddTorus (Fin d) → ℝ}
    (u : C1PeriodicTest d)
    (hf_mono : ∀ z, StrictMonoOn (f z) (Ici 0))
    (hf_cont : ∀ z, ContinuousOn (f z) (Ici 0))
    (hF_zero : ∀ z, F z 0 = 0)
    (hF_deriv : ∀ z s, 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Ici 0) s)
    (hF_meas : ∀ s, 0 ≤ s → Measurable (fun z => F z s))
    (hf_lb : ∃ C0 : ℝ, ∀ᵐ z ∂cylinderMeasure d T, -C0 ≤ f z 0)
    (hf_coercive : ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂cylinderMeasure d T, R ≤ f z M)
    (hH_conv : ∀ z, ConvexOn ℝ univ (H z))
    (hH_diff : ∀ z p, HasFDerivAt (H z) (innerSL ℝ (dH z p)) p)
    (hH_meas : ∀ p, Measurable (fun z => H z p))
    (hH_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ᵐ z ∂cylinderMeasure d T,
      ∀ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R → |H z p| ≤ C ∧ ‖dH z p‖ ≤ C)
    (hm0_int : Integrable m0 (torusMeasure d))
    (hu_min : ∀ (φ : C1PeriodicTest d), φ.VanishesAt T → ∀ ε : ℝ,
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-u.timeDeriv z + H z (c1SpaceGrad u z)) • ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) ≤
      (∫ z, (conjugate (halfLineExtend (F z))
          ((-(u.timeDeriv z + ε * φ.timeDeriv z) +
            H z (c1SpaceGrad u z + ε • c1SpaceGrad φ z)) •
              ContinuousLinearMap.id ℝ ℝ)).toReal
          ∂cylinderMeasure d T) -
        (∫ x, m0 x * (u.toCylinder (0, x) + ε * φ.toCylinder (0, x)) ∂torusMeasure d)) :
    ∃ m : ℝ × UnitAddTorus (Fin d) → ℝ,
      Integrable m (cylinderMeasure d T) ∧
      (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) ∧
      (∀ᵐ z ∂cylinderMeasure d T,
        -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧
          (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z))) ∧
      ∀ φ : C1PeriodicTest d, φ.VanishesAt T →
        (∫ z, (m z * φ.timeDeriv z +
            ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad φ z⟫) ∂cylinderMeasure d T) +
          (∫ x, m0 x * φ.toCylinder (0, x) ∂torusMeasure d) = 0 := by
  classical
  have _ : 0 < T ∧ ∀ z, ConvexOn ℝ univ (H z) := ⟨hT, hH_conv⟩
  obtain ⟨C0, hC0_ae⟩ := hf_lb
  choose M_seq hM_nonneg hM_ae using fun k : ℕ => hf_coercive (k : ℝ)
  choose CH_seq hCH_ae using fun k : ℕ => hH_bdd (k : ℝ)
  let Good : ℝ × UnitAddTorus (Fin d) → Prop := fun z =>
    -C0 ≤ f z 0 ∧
      (∀ k : ℕ, (k : ℝ) ≤ f z (M_seq k)) ∧
      (∀ k : ℕ, ∀ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ (k : ℝ) →
        |H z p| ≤ CH_seq k ∧ ‖dH z p‖ ≤ CH_seq k)
  have hGood_ae : ∀ᵐ z ∂cylinderMeasure d T, Good z :=
    hC0_ae.and ((ae_all_iff.mpr hM_ae).and (ae_all_iff.mpr hCH_ae))
  have hGood_opt : ∀ z, Good z → ∃ M : ℝ → ℝ,
      (∀ s : ℝ, 0 ≤ M s) ∧
      (∀ s : ℝ, conjugate (halfLineExtend (F z)) (s • ContinuousLinearMap.id ℝ ℝ) =
        ((s * M s - F z (M s) : ℝ) : EReal)) ∧
      (∀ s : ℝ, HasDerivAt (fun t =>
        (conjugate (halfLineExtend (F z)) (t • ContinuousLinearMap.id ℝ ℝ)).toReal) (M s) s) ∧
      (∀ s : ℝ, s ≤ f z (M s) ∧ (0 < M s → s = f z (M s))) ∧
      (∀ (k : ℕ) (s : ℝ), s ≤ (k : ℝ) → M s ≤ M_seq k) :=
    fun z hz => halfLine_coercive_optimizer (hf_mono z) (hf_cont z) (hF_deriv z) hM_nonneg hz.2.1
  let M_sel : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ := fun z s =>
    if hz : Good z then Classical.choose (hGood_opt z hz) s else 0
  have hH_cont : ∀ z, Continuous (H z) :=
    fun z => Differentiable.continuous fun p => (hH_diff z p).differentiableAt
  have hu_t_meas : Measurable u.timeDeriv := c1TimeDeriv_measurable u
  have hu_grad_sm : StronglyMeasurable (c1SpaceGrad u) := c1SpaceGrad_stronglyMeasurable u
  let α0 : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => -u.timeDeriv z + H z (c1SpaceGrad u z)
  have hα0_meas : Measurable α0 :=
    hu_t_meas.neg.add (measurable_caratheodory hH_cont hH_meas hu_grad_sm)
  let G_conj : ℝ × UnitAddTorus (Fin d) → ℝ → ℝ := fun z s =>
    (conjugate (halfLineExtend (F z)) (s • ContinuousLinearMap.id ℝ ℝ)).toReal
  let m : ℝ × UnitAddTorus (Fin d) → ℝ := fun z => M_sel z (α0 z)
  have hm_aesm : AEStronglyMeasurable m (cylinderMeasure d T) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) z =>
        ((n : ℝ) + 1) * (G_conj z (α0 z + ((n : ℝ) + 1)⁻¹) - G_conj z (α0 z)))
      (fun n => (measurable_const.mul
        ((measurable_conjugate_halfLineExtend hF_deriv hF_meas (hα0_meas.add measurable_const)).sub
          (measurable_conjugate_halfLineExtend hF_deriv hF_meas hα0_meas))).aestronglyMeasurable)
      ?_
    filter_upwards [hGood_ae] with z hz
    have hspec := Classical.choose_spec (hGood_opt z hz)
    have hM_eq : m z = Classical.choose (hGood_opt z hz) (α0 z) := dite_eq_left hz
    have hderiv : HasDerivAt (G_conj z) (m z) (α0 z) := by
      rw [hM_eq]
      exact hspec.2.2.1 (α0 z)
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp tendsto_inv_nhdsWithin_zero).congr
      fun n => ?_
    dsimp [Function.comp_def]
    simp [inv_inv]
  obtain ⟨Bu_t, _, hBu_t⟩ := ae_norm_bound_of_memLp_top (u.timeDeriv_memLp_top T)
  obtain ⟨Bu_g, _, hBu_g⟩ := ae_norm_bound_of_memLp_top (c1SpaceGrad_memLp_top u T)
  let Ku_g : ℕ := Nat.ceil Bu_g
  let Kα0 : ℕ := Nat.ceil (Bu_t + |CH_seq Ku_g|)
  have hm_nonneg : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := by
    filter_upwards [hGood_ae] with z hz
    dsimp only [m, M_sel]
    rw [dite_eq_left hz]
    exact (Classical.choose_spec (hGood_opt z hz)).1 (α0 z)
  have hm_bdd : ∀ᵐ z ∂cylinderMeasure d T, ‖m z‖ ≤ M_seq Kα0 := by
    filter_upwards [hGood_ae, hBu_t, hBu_g] with z hz hut hug
    have hspec := Classical.choose_spec (hGood_opt z hz)
    have hm_eq : m z = Classical.choose (hGood_opt z hz) (α0 z) := dite_eq_left hz
    have hnn : 0 ≤ m z := hm_eq ▸ hspec.1 (α0 z)
    have hH_le : |H z (c1SpaceGrad u z)| ≤ CH_seq Ku_g :=
      (hz.2.2 Ku_g _ (hug.trans (Nat.le_ceil Bu_g))).1
    have hα_le : α0 z ≤ (Kα0 : ℝ) := by
      have hut' : |u.timeDeriv z| ≤ Bu_t := by simpa [Real.norm_eq_abs] using hut
      have hH' : H z (c1SpaceGrad u z) ≤ |CH_seq Ku_g| :=
        (le_abs_self _).trans (hH_le.trans (le_abs_self _))
      have h3 : α0 z ≤ Bu_t + |CH_seq Ku_g| := by
        dsimp [α0]
        linarith [neg_le_abs (u.timeDeriv z)]
      exact h3.trans (Nat.le_ceil _)
    rw [Real.norm_of_nonneg hnn, hm_eq]
    exact hspec.2.2.2.2 Kα0 (α0 z) hα_le
  have hm_int : Integrable m (cylinderMeasure d T) :=
    (integrable_const (M_seq Kα0)).mono' hm_aesm hm_bdd
  have hm_HJ : ∀ᵐ z ∂cylinderMeasure d T,
      -u.timeDeriv z + H z (c1SpaceGrad u z) ≤ f z (m z) ∧
        (0 < m z → -u.timeDeriv z + H z (c1SpaceGrad u z) = f z (m z)) := by
    filter_upwards [hGood_ae] with z hz
    have hm_eq : m z = Classical.choose (hGood_opt z hz) (α0 z) := dite_eq_left hz
    simpa only [α0, hm_eq] using (Classical.choose_spec (hGood_opt z hz)).2.2.2.1 (α0 z)
  refine ⟨m, hm_int, hm_nonneg, hm_HJ, ?_⟩
  intro φ hφT
  have hφ_t_meas : Measurable φ.timeDeriv := c1TimeDeriv_measurable φ
  have hφ_grad_sm : StronglyMeasurable (c1SpaceGrad φ) := c1SpaceGrad_stronglyMeasurable φ
  obtain ⟨Bφ_t, _, hBφ_t⟩ := ae_norm_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
  obtain ⟨Bφ_g, _, hBφ_g⟩ := ae_norm_bound_of_memLp_top (c1SpaceGrad_memLp_top φ T)
  let α_eps : ℝ → ℝ × UnitAddTorus (Fin d) → ℝ := fun ε z =>
    -(u.timeDeriv z + ε * φ.timeDeriv z) + H z (c1SpaceGrad u z + ε • c1SpaceGrad φ z)
  let F_eps : ℝ → ℝ × UnitAddTorus (Fin d) → ℝ := fun ε z =>
    (conjugate (halfLineExtend (F z)) (α_eps ε z • ContinuousLinearMap.id ℝ ℝ)).toReal
  let F'_eps : ℝ → ℝ × UnitAddTorus (Fin d) → ℝ := fun ε z =>
    M_sel z (α_eps ε z) *
      (-φ.timeDeriv z + ⟪dH z (c1SpaceGrad u z + ε • c1SpaceGrad φ z), c1SpaceGrad φ z⟫)
  have hF_eps_meas : ∀ ε : ℝ, AEStronglyMeasurable (F_eps ε) (cylinderMeasure d T) := fun ε =>
    (measurable_conjugate_halfLineExtend hF_deriv hF_meas
      ((hu_t_meas.add (hφ_t_meas.const_mul ε)).neg.add
        (measurable_caratheodory hH_cont hH_meas
          (hu_grad_sm.add (hφ_grad_sm.const_smul ε))))).aestronglyMeasurable
  have hF0_int : Integrable (F_eps 0) (cylinderMeasure d T) := by
    let B0 : ℝ := ((Bu_t + |CH_seq Ku_g|) + |C0|) * M_seq Kα0
    refine (integrable_const B0).mono' (hF_eps_meas 0) ?_
    filter_upwards [hGood_ae, hBu_t, hBu_g, hm_nonneg, hm_bdd] with z hz hut hug hmnn hmbdd
    have hspec := Classical.choose_spec (hGood_opt z hz)
    have hα0_eq : α_eps 0 z = α0 z := by simp [α_eps, α0]
    have hm_eq : Classical.choose (hGood_opt z hz) (α0 z) = m z :=
      (show m z = Classical.choose (hGood_opt z hz) (α0 z) from dite_eq_left hz).symm
    have hval : F_eps 0 z = α0 z * m z - F z (m z) := by
      dsimp [F_eps]
      rw [hα0_eq, hspec.2.1 (α0 z), hm_eq, EReal.toReal_coe]
    have hF_nonneg : 0 ≤ F_eps 0 z := by
      have hle : ((α0 z * 0 - F z 0 : ℝ) : EReal) ≤
          conjugate (halfLineExtend (F z)) (α0 z • ContinuousLinearMap.id ℝ ℝ) := by
        unfold conjugate halfLineExtend
        exact le_iSup_of_le (0 : ℝ) (by simp)
      rw [hspec.2.1 (α0 z), hm_eq, hF_zero z, EReal.coe_le_coe_iff] at hle
      linarith
    have hF_lb : -|C0| * m z ≤ F z (m z) := by
      have hsupp := halfLine_support
        (halfLine_strictConvex (hf_mono z) (hF_deriv z)).convexOn
        (hF_deriv z) le_rfl hmnn
      rw [hF_zero z] at hsupp
      have hC0 : -|C0| ≤ f z 0 := (neg_le_neg (le_abs_self C0)).trans hz.1
      nlinarith
    have hH_le : |H z (c1SpaceGrad u z)| ≤ CH_seq Ku_g :=
      (hz.2.2 Ku_g _ (hug.trans (Nat.le_ceil Bu_g))).1
    have hα_abs : |α0 z| ≤ Bu_t + |CH_seq Ku_g| := by
      have hut' : |u.timeDeriv z| ≤ Bu_t := by simpa [Real.norm_eq_abs] using hut
      have hH' : |H z (c1SpaceGrad u z)| ≤ |CH_seq Ku_g| := hH_le.trans (le_abs_self _)
      dsimp [α0]
      linarith [abs_add_le (-u.timeDeriv z) (H z (c1SpaceGrad u z)), abs_neg (u.timeDeriv z)]
    have hm_le : m z ≤ M_seq Kα0 := by rwa [Real.norm_of_nonneg hmnn] at hmbdd
    rw [Real.norm_of_nonneg hF_nonneg, hval]
    have hprod1 : α0 z * m z ≤ (Bu_t + |CH_seq Ku_g|) * m z :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hα_abs) hmnn
    have hprod2 : ((Bu_t + |CH_seq Ku_g|) + |C0|) * m z ≤ B0 :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    linarith
  have hF'0_aesm : AEStronglyMeasurable (F'_eps 0) (cylinderMeasure d T) := by
    have heq : F'_eps 0 = fun z =>
        m z * (-φ.timeDeriv z + ⟪dH z (c1SpaceGrad u z), c1SpaceGrad φ z⟫) := by
      funext z
      simp [F'_eps, α_eps, α0, m]
    rw [heq]
    exact hm_aesm.mul ((hφ_t_meas.neg.stronglyMeasurable.add
      ((stronglyMeasurable_dH_comp hH_diff hH_meas hu_grad_sm).inner
        hφ_grad_sm)).aestronglyMeasurable)
  let K_tot_g : ℕ := Nat.ceil (Bu_g + Bφ_g)
  let K_tot_α : ℕ := Nat.ceil (Bu_t + Bφ_t + |CH_seq K_tot_g|)
  let B_deriv : ℝ := M_seq K_tot_α * (Bφ_t + |CH_seq K_tot_g| * Bφ_g)
  have h_bound : ∀ᵐ z ∂cylinderMeasure d T,
      ∀ ε ∈ Icc (-1 : ℝ) 1, ‖F'_eps ε z‖ ≤ B_deriv := by
    filter_upwards [hGood_ae, hBu_t, hBu_g, hBφ_t, hBφ_g] with z hz hut hug hφt hφg ε hε
    have hspec := Classical.choose_spec (hGood_opt z hz)
    have hε_abs : |ε| ≤ 1 := abs_le.mpr hε
    have hp_norm : ‖c1SpaceGrad u z + ε • c1SpaceGrad φ z‖ ≤ (K_tot_g : ℝ) := by
      calc ‖c1SpaceGrad u z + ε • c1SpaceGrad φ z‖
          ≤ ‖c1SpaceGrad u z‖ + ‖ε • c1SpaceGrad φ z‖ := norm_add_le _ _
        _ = ‖c1SpaceGrad u z‖ + |ε| * ‖c1SpaceGrad φ z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Bu_g + 1 * Bφ_g := add_le_add hug
            (mul_le_mul hε_abs hφg (norm_nonneg _) zero_le_one)
        _ ≤ (K_tot_g : ℝ) := by linarith [Nat.le_ceil (Bu_g + Bφ_g)]
    obtain ⟨hH_le, hdH_le⟩ := hz.2.2 K_tot_g _ hp_norm
    have hut_abs : |u.timeDeriv z| ≤ Bu_t := by simpa [Real.norm_eq_abs] using hut
    have hφt_abs : |φ.timeDeriv z| ≤ Bφ_t := by simpa [Real.norm_eq_abs] using hφt
    have hα_le : α_eps ε z ≤ (K_tot_α : ℝ) := by
      have hεφ : |ε * φ.timeDeriv z| ≤ Bφ_t := by
        rw [abs_mul]
        exact (mul_le_mul hε_abs hφt_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hH_le' : H z (c1SpaceGrad u z + ε • c1SpaceGrad φ z) ≤ |CH_seq K_tot_g| :=
        (le_abs_self _).trans (hH_le.trans (le_abs_self _))
      have hsum : α_eps ε z ≤ Bu_t + Bφ_t + |CH_seq K_tot_g| := by
        dsimp [α_eps]
        linarith [neg_le_abs (u.timeDeriv z), neg_le_abs (ε * φ.timeDeriv z)]
      exact hsum.trans (Nat.le_ceil _)
    have hM_eq : M_sel z (α_eps ε z) = Classical.choose (hGood_opt z hz) (α_eps ε z) :=
      dite_eq_left hz
    have hM_nn : 0 ≤ M_sel z (α_eps ε z) := hM_eq ▸ hspec.1 (α_eps ε z)
    have hM_le : M_sel z (α_eps ε z) ≤ M_seq K_tot_α :=
      hM_eq ▸ hspec.2.2.2.2 K_tot_α (α_eps ε z) hα_le
    have hfactor_le :
        |-φ.timeDeriv z + ⟪dH z (c1SpaceGrad u z + ε • c1SpaceGrad φ z), c1SpaceGrad φ z⟫| ≤
          Bφ_t + |CH_seq K_tot_g| * Bφ_g := by
      have hcs : |⟪dH z (c1SpaceGrad u z + ε • c1SpaceGrad φ z), c1SpaceGrad φ z⟫| ≤
          |CH_seq K_tot_g| * Bφ_g :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hdH_le.trans (le_abs_self _)) hφg (norm_nonneg _) (abs_nonneg _))
      linarith [abs_add_le (-φ.timeDeriv z)
        ⟪dH z (c1SpaceGrad u z + ε • c1SpaceGrad φ z), c1SpaceGrad φ z⟫, abs_neg (φ.timeDeriv z)]
    rw [Real.norm_eq_abs]
    dsimp only [F'_eps, B_deriv]
    rw [abs_mul, abs_of_nonneg hM_nn]
    exact mul_le_mul hM_le hfactor_le (abs_nonneg _) (hM_nonneg K_tot_α)
  have h_diff : ∀ᵐ z ∂cylinderMeasure d T,
      ∀ ε ∈ Icc (-1 : ℝ) 1, HasDerivAt (F_eps · z) (F'_eps ε z) ε := by
    filter_upwards [hGood_ae] with z hz ε _
    have hspec := Classical.choose_spec (hGood_opt z hz)
    have hline : HasDerivAt
        (fun t : ℝ => c1SpaceGrad u z + t • c1SpaceGrad φ z) (c1SpaceGrad φ z) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (c1SpaceGrad φ z)).const_add (c1SpaceGrad u z)
    have hH_deriv : HasDerivAt
        (fun t : ℝ => H z (c1SpaceGrad u z + t • c1SpaceGrad φ z))
        ⟪dH z (c1SpaceGrad u z + ε • c1SpaceGrad φ z), c1SpaceGrad φ z⟫ ε := by
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hH_diff z (c1SpaceGrad u z + ε • c1SpaceGrad φ z)).comp_hasDerivAt ε hline
    have ht_deriv : HasDerivAt
        (fun t : ℝ => -(u.timeDeriv z + t * φ.timeDeriv z)) (-φ.timeDeriv z) ε := by
      have hd := (hasDerivAt_neg (u.timeDeriv z + ε * φ.timeDeriv z)).comp ε
        ((hasDerivAt_const ε (u.timeDeriv z)).add ((hasDerivAt_id ε).mul_const (φ.timeDeriv z)))
      simpa only [Function.comp_def, Pi.add_apply, id_eq, zero_add, one_mul, neg_one_mul] using hd
    have hα_deriv : HasDerivAt (fun t : ℝ => α_eps t z)
        (-φ.timeDeriv z + ⟪dH z (c1SpaceGrad u z + ε • c1SpaceGrad φ z), c1SpaceGrad φ z⟫) ε :=
      ht_deriv.add hH_deriv
    have hG_deriv : HasDerivAt (G_conj z) (M_sel z (α_eps ε z)) (α_eps ε z) := by
      have hM_eq : M_sel z (α_eps ε z) = Classical.choose (hGood_opt z hz) (α_eps ε z) :=
        dite_eq_left hz
      rw [hM_eq]
      exact hspec.2.2.1 (α_eps ε z)
    exact hG_deriv.comp ε hα_deriv
  obtain ⟨_, hInt_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall hF_eps_meas) hF0_int hF'0_aesm h_bound
    (integrable_const B_deriv) h_diff
  have hm0u_int : Integrable (fun x => m0 x * u.toCylinder (0, x)) (torusMeasure d) :=
    integrable_mul_memLp_top hm0_int (u.slice_memLp_top 0)
  have hm0φ_int : Integrable (fun x => m0 x * φ.toCylinder (0, x)) (torusMeasure d) :=
    integrable_mul_memLp_top hm0_int (φ.slice_memLp_top 0)
  have hbdry_eq : ∀ ε : ℝ,
      (∫ x, m0 x * (u.toCylinder (0, x) + ε * φ.toCylinder (0, x)) ∂torusMeasure d) =
        (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d) +
          ε * (∫ x, m0 x * φ.toCylinder (0, x) ∂torusMeasure d) := by
    intro ε
    have hlin : (fun x => m0 x * (u.toCylinder (0, x) + ε * φ.toCylinder (0, x))) =
        fun x => m0 x * u.toCylinder (0, x) + ε * (m0 x * φ.toCylinder (0, x)) := by
      funext x
      ring
    rw [hlin, integral_add hm0u_int (hm0φ_int.const_mul ε), integral_const_mul]
  have hbdry_deriv : HasDerivAt
      (fun ε : ℝ => ∫ x, m0 x * (u.toCylinder (0, x) + ε * φ.toCylinder (0, x)) ∂torusMeasure d)
      (∫ x, m0 x * φ.toCylinder (0, x) ∂torusMeasure d) 0 := by
    simp_rw [hbdry_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ x, m0 x * φ.toCylinder (0, x) ∂torusMeasure d)).const_add
      (∫ x, m0 x * u.toCylinder (0, x) ∂torusMeasure d)
  have hmin : IsLocalMin
      (fun ε : ℝ => (∫ z, F_eps ε z ∂cylinderMeasure d T) -
        ∫ x, m0 x * (u.toCylinder (0, x) + ε * φ.toCylinder (0, x)) ∂torusMeasure d) 0 :=
    IsMinOn.isLocalMin (s := univ) (fun ε _ => by simpa [F_eps, α_eps] using hu_min φ hφT ε)
      univ_mem
  have hstat := hmin.hasDerivAt_eq_zero (hInt_deriv.sub hbdry_deriv)
  have hneg_eq : (fun z => m z * φ.timeDeriv z +
        ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad φ z⟫) =
      fun z => -F'_eps 0 z := by
    funext z
    dsimp [F'_eps]
    have hα0_eq : α_eps 0 z = α0 z := by simp [α_eps, α0]
    rw [hα0_eq]
    change m z * φ.timeDeriv z + ⟪-m z • dH z (c1SpaceGrad u z), c1SpaceGrad φ z⟫ =
      -(m z * (-φ.timeDeriv z +
        ⟪dH z (c1SpaceGrad u z + (0 : ℝ) • c1SpaceGrad φ z), c1SpaceGrad φ z⟫))
    simp only [zero_smul, add_zero, real_inner_smul_left]
    ring
  rw [hneg_eq, integral_neg]
  linarith [hstat]

/-! ### Group P2.4: Stationary Torus Potential-MFG Saddle-Point Optimality -/

private theorem torus_stationary_weak_duality
    {d : ℕ} (ν : ℝ)
    {f F : UnitAddTorus (Fin d) → ℝ → ℝ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {m' : UnitAddTorus (Fin d) → ℝ}
    {w' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (v : SmoothPeriodic d) (μ : ℝ)
    (hf_mono : ∀ x, StrictMonoOn (f x) (Ici 0))
    (hF_deriv : ∀ x s, 0 ≤ s → HasDerivWithinAt (F x) (f x s) (Ici 0) s)
    (hm'_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ m' x)
    (hm'_mass : (∫ x, m' x ∂torusMeasure d) = 1)
    (hconj_fin : ∀ᵐ x ∂torusMeasure d,
      conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
          ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hpersp'_fin : ∀ᵐ x ∂torusMeasure d,
      perspective (hamiltonianLagrangian (H x)) (m' x) (w' x) < ⊤)
    (hfp' : (∫ x, (ν * m' x * smoothTorusLaplacian v x +
        ⟪w' x, smoothTorusGrad v x⟫) ∂torusMeasure d) = 0)
    (hm'_int : Integrable m' (torusMeasure d))
    (hw'_int : Integrable w' (torusMeasure d))
    (hF'_int : Integrable (fun x => F x (m' x)) (torusMeasure d))
    (hpersp'_int : Integrable
      (fun x => (perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal)
      (torusMeasure d))
    (hconj_int : Integrable
      (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
          ContinuousLinearMap.id ℝ ℝ)).toReal)
      (torusMeasure d)) :
    -(∫ x, ((perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal + F x (m' x))
        ∂torusMeasure d) ≤
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - μ := by
  let c_v : UnitAddTorus (Fin d) → ℝ := fun x =>
    (conjugate (halfLineExtend (F x))
      ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
        ContinuousLinearMap.id ℝ ℝ)).toReal
  let d_w : UnitAddTorus (Fin d) → ℝ := fun x =>
    (perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal + F x (m' x)
  let q_v : UnitAddTorus (Fin d) → ℝ := fun x =>
    ν * m' x * smoothTorusLaplacian v x + ⟪w' x, smoothTorusGrad v x⟫
  have hlap_int : Integrable (fun x => ν * m' x * smoothTorusLaplacian v x) (torusMeasure d) := by
    simpa [mul_assoc] using
      (integrable_mul_memLp_top hm'_int (smoothTorusLaplacian_memLp_top v)).const_mul ν
  have hfp_int : Integrable q_v (torusMeasure d) :=
    hlap_int.add (integrable_inner_memLp_top hw'_int (smoothTorusGrad_memLp_top v))
  have hdual_int : Integrable d_w (torusMeasure d) := hpersp'_int.add hF'_int
  have hμm_int : Integrable (fun x => μ * m' x) (torusMeasure d) := hm'_int.const_mul μ
  have hsum_ae : ∀ᵐ x ∂torusMeasure d, 0 ≤ c_v x + d_w x + q_v x - μ * m' x := by
    filter_upwards [hm'_nonneg, hconj_fin, hpersp'_fin] with x hmx hc_fin hp_fin
    have h1 := (coupling_fenchel_defect_nonneg_and_eq_zero_iff
      (hf_mono x) (hF_deriv x) hmx hc_fin).1
    have h2 := hamiltonian_flux_defect_nonneg (H x) hmx (p := smoothTorusGrad v x) hp_fin
    dsimp [c_v, d_w, q_v]
    linarith
  have hint_nonneg := integral_nonneg_of_ae hsum_ae
  rw [integral_add3_sub hconj_int hdual_int hfp_int hμm_int, integral_const_mul] at hint_nonneg
  dsimp only [c_v, d_w, q_v] at hint_nonneg
  rw [hfp', hm'_mass, mul_one] at hint_nonneg
  linarith

/-- Stationary/ergodic potential-MFG variational characterization on `𝕋^d` (covering both
first-order `ν = 0` and second-order viscous `ν > 0`): weak duality holds between `(v, μ)` and
unit-mass stationary Fokker–Planck pairs `(m, w)`, and any complementarity solution `(u, lam, m)`
with flux `w = -m • dH(·, ∇ u)` achieves zero duality gap and minimizes both functionals.

Sources: Gomes, Pimentel & Voskanyan (`GPV`), §1.2.4, pp. 9–10, and §4.3.2, pp. 63–66.
Representation note: no sign restriction on `ν : ℝ` is needed because the viscous pairings
`ν * m * Δ v` in the Hamilton–Jacobi source and weak Fokker–Planck identity cancel identically
upon integration. -/
theorem torus_stationary_potential_mfg_saddle_point
    {d : ℕ} (ν : ℝ)
    {f F : UnitAddTorus (Fin d) → ℝ → ℝ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {dH : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m : UnitAddTorus (Fin d) → ℝ}
    (u : SmoothPeriodic d) (lam : ℝ)
    (hf_mono : ∀ x, StrictMonoOn (f x) (Ici 0))
    (hF_deriv : ∀ x s, 0 ≤ s → HasDerivWithinAt (F x) (f x s) (Ici 0) s)
    (hH_conv : ∀ x, ConvexOn ℝ univ (H x))
    (hH_diff : ∀ x p, HasFDerivAt (H x) (innerSL ℝ (dH x p)) p)
    (hm_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ m x)
    (hm_mass : (∫ x, m x ∂torusMeasure d) = 1)
    (hHJ_comp : ∀ᵐ x ∂torusMeasure d,
      -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam ≤ f x (m x) ∧
        (0 < m x →
          -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam = f x (m x)))
    (hconj_u_fin : ∀ᵐ x ∂torusMeasure d,
      conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (hfp : ∀ v : SmoothPeriodic d,
      (∫ x, (ν * m x * smoothTorusLaplacian v x +
          ⟪-m x • dH x (smoothTorusGrad u x), smoothTorusGrad v x⟫) ∂torusMeasure d) = 0)
    (hm_int : Integrable m (torusMeasure d))
    (hw_int : Integrable (fun x => -m x • dH x (smoothTorusGrad u x)) (torusMeasure d))
    (hF_int : Integrable (fun x => F x (m x)) (torusMeasure d))
    (hpersp_int : Integrable
      (fun x => (perspective (hamiltonianLagrangian (H x)) (m x)
        (-m x • dH x (smoothTorusGrad u x))).toReal)
      (torusMeasure d))
    (hconj_u_int : Integrable
      (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
          ContinuousLinearMap.id ℝ ℝ)).toReal)
      (torusMeasure d)) :
    (((∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam) +
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) = 0) ∧
    (∀ (v : SmoothPeriodic d) (μ : ℝ),
      (∀ᵐ x ∂torusMeasure d,
        conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ) < ⊤) →
      Integrable (fun x => (conjugate (halfLineExtend (F x))
        ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
          ContinuousLinearMap.id ℝ ℝ)).toReal) (torusMeasure d) →
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam ≤
      (∫ x, (conjugate (halfLineExtend (F x))
          ((-ν * smoothTorusLaplacian v x + H x (smoothTorusGrad v x) + μ) •
            ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - μ) ∧
    (∀ (m' : UnitAddTorus (Fin d) → ℝ)
        (w' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ᵐ x ∂torusMeasure d, 0 ≤ m' x) →
      (∫ x, m' x ∂torusMeasure d) = 1 →
      (∀ᵐ x ∂torusMeasure d,
        perspective (hamiltonianLagrangian (H x)) (m' x) (w' x) < ⊤) →
      ((∫ x, (ν * m' x * smoothTorusLaplacian u x +
          ⟪w' x, smoothTorusGrad u x⟫) ∂torusMeasure d) = 0) →
      Integrable m' (torusMeasure d) →
      Integrable w' (torusMeasure d) →
      Integrable (fun x => F x (m' x)) (torusMeasure d) →
      Integrable (fun x =>
        (perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal)
        (torusMeasure d) →
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
          (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) ≤
      (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m' x) (w' x)).toReal + F x (m' x))
          ∂torusMeasure d)) := by
  let c_u : UnitAddTorus (Fin d) → ℝ := fun x =>
    (conjugate (halfLineExtend (F x))
      ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
        ContinuousLinearMap.id ℝ ℝ)).toReal
  let d_u : UnitAddTorus (Fin d) → ℝ := fun x =>
    (perspective (hamiltonianLagrangian (H x)) (m x)
      (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)
  let q_u : UnitAddTorus (Fin d) → ℝ := fun x =>
    ν * m x * smoothTorusLaplacian u x +
      ⟪-m x • dH x (smoothTorusGrad u x), smoothTorusGrad u x⟫
  have hpersp_u_fin : ∀ᵐ x ∂torusMeasure d,
      perspective (hamiltonianLagrangian (H x)) (m x) (-m x • dH x (smoothTorusGrad u x)) < ⊤ := by
    filter_upwards [hm_nonneg] with x hmx
    exact ((hamiltonian_flux_defect_eq_zero_iff (hH_conv x)
      (hH_diff x (smoothTorusGrad u x)) hmx (-m x • dH x (smoothTorusGrad u x))).1.mpr rfl).1
  have hzero_ae : ∀ᵐ x ∂torusMeasure d, c_u x + d_u x + q_u x - lam * m x = 0 := by
    filter_upwards [hm_nonneg, hHJ_comp, hconj_u_fin] with x hmx hHJ hc_fin
    have hcomp_or :
        (0 < m x ∧ -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam = f x (m x)) ∨
          (m x = 0 ∧ -ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam ≤ f x 0) := by
      rcases hmx.eq_or_lt with hm0 | hm_pos
      · exact Or.inr ⟨hm0.symm, hm0 ▸ hHJ.1⟩
      · exact Or.inl ⟨hm_pos, hHJ.2 hm_pos⟩
    have h1 := (coupling_fenchel_defect_nonneg_and_eq_zero_iff
      (hf_mono x) (hF_deriv x) hmx hc_fin).2.mpr hcomp_or
    have h2 := ((hamiltonian_flux_defect_eq_zero_iff (hH_conv x)
      (hH_diff x (smoothTorusGrad u x)) hmx (-m x • dH x (smoothTorusGrad u x))).1.mpr rfl).2
    dsimp [c_u, d_u, q_u]
    linarith
  have hlap_int : Integrable (fun x => ν * m x * smoothTorusLaplacian u x) (torusMeasure d) := by
    simpa [mul_assoc] using
      (integrable_mul_memLp_top hm_int (smoothTorusLaplacian_memLp_top u)).const_mul ν
  have hfp_int : Integrable q_u (torusMeasure d) :=
    hlap_int.add (integrable_inner_memLp_top hw_int (smoothTorusGrad_memLp_top u))
  have hdual_int : Integrable d_u (torusMeasure d) := hpersp_int.add hF_int
  have hlamm_int : Integrable (fun x => lam * m x) (torusMeasure d) := hm_int.const_mul lam
  have hint_zero : (∫ x, (c_u x + d_u x + q_u x - lam * m x) ∂torusMeasure d) = 0 := by
    rw [integral_congr_ae hzero_ae, integral_zero]
  rw [integral_add3_sub hconj_u_int hdual_int hfp_int hlamm_int, integral_const_mul] at hint_zero
  dsimp only [c_u, d_u, q_u] at hint_zero
  rw [hfp u, hm_mass, mul_one] at hint_zero
  have hgap :
      ((∫ x, (conjugate (halfLineExtend (F x))
            ((-ν * smoothTorusLaplacian u x + H x (smoothTorusGrad u x) + lam) •
              ContinuousLinearMap.id ℝ ℝ)).toReal ∂torusMeasure d) - lam) +
        (∫ x, ((perspective (hamiltonianLagrangian (H x)) (m x)
            (-m x • dH x (smoothTorusGrad u x))).toReal + F x (m x)) ∂torusMeasure d) = 0 := by
    linarith [hint_zero]
  refine ⟨hgap, ?_, ?_⟩
  · intro v μ hconj_v_fin hconj_v_int
    have hwd := torus_stationary_weak_duality ν v μ hf_mono hF_deriv hm_nonneg hm_mass
      hconj_v_fin hpersp_u_fin (hfp v) hm_int hw_int hF_int hpersp_int hconj_v_int
    linarith [hgap, hwd]
  · intro m' w' hm'_nonneg hm'_mass hpersp'_fin hfp' hm'_int hw'_int hF'_int hpersp'_int
    have hwd := torus_stationary_weak_duality ν u lam hf_mono hF_deriv hm'_nonneg hm'_mass
      hconj_u_fin hpersp'_fin hfp' hm'_int hw'_int hF'_int hpersp'_int hconj_u_int
    linarith [hgap, hwd]

end MFG.Potential
