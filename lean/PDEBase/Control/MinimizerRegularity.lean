/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.FirstVariation
import PDEBase.Control.PeriodicActionMinimizers

/-!
# Regularity and Speed Bound for Fixed-Endpoint Action Minimizers

This file formalizes Definition 7.1 (`chapter-weakkam.tex`, lines 102–109), Theorem D.6
(`appendix-minimizers.tex`, lines 210–241), and Lemma 7.2 (`chapter-weakkam.tex`, lines 111–145)
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, for a periodic Tonelli
Lagrangian `IsPeriodicTonelli L θ` (`PDEBase.Control.PeriodicActionCompactness`).

## Proof outline

1. **Legendre inversion (`velOfMom`, `hamOfTonelli`):** Uniform convexity `θ I ≤ D²_{vv} L ≤ θ⁻¹ I`
   implies that `v ↦ DvL L y v` is strongly monotone and bijective on `ℝⁿ`, and by Mathlib's
   inverse function theorem (`ContDiffAt.to_localInverse`), `(y, p) ↦ velOfMom L y p` is `C¹`.
   Its Legendre transform `hamOfTonelli L y p = ⟪p, velOfMom L y p⟫ - L y (velOfMom L y p)`
   equals `⨆ v, (⟪p, v⟫ - L y v)` with `D_p H = velOfMom L` and `D_x H = -D_x L (·, velOfMom L)`.
2. **Inner variation (Erdmann / Du Bois–Reymond) → `ω ∈ L^∞`:** Because `IsPeriodicTonelli L θ`
   does not assume a global growth bound on `D_x L(y, v)` in `v`, we first perform a time
   reparametrization `σ_ε(u) = u + ε φ(u)` (`φ ∈ C_c¹(0, T)`). Changing variables eliminates
   `D_x L`, `hL.quadratic_bounds` and `hL.fderiv_growth` dominate the `ε`-derivative by
   `C(1 + ‖ω‖²) ∈ L¹`, and `AnalysisBase.Sobolev.interval_weak_derivative_zero_constant` shows
   that `⟪DvL L (γ, ω), ω⟫ - L(γ, ω)` is a.e. constant, whence `ω` is essentially bounded.
3. **Outer variation and `C²` bootstrap (Theorem D.6):** Since `(γ, ω)` stays in a compact set,
   the outer variation `ω + ε φ' e` gives the integrated Euler–Lagrange equation, and
   `scalar_du_bois_reymond` (`FirstVariation.lean`) produces a continuous momentum `P` with
   `DvL L (γ, ω) = P` a.e. Inverting via `velOfMom L` shows `ω = velOfMom L (γ, P)` a.e., so
   `γ ∈ C¹([0, T])`, hence `P ∈ C¹([0, T])`, hence `γ' = velOfMom L (γ, P) ∈ C¹([0, T])`, i.e.,
   `γ ∈ C²([0, T])`, solving Euler–Lagrange, Hamilton's system, and conserving energy.
4. **Speed bound (Lemma 7.2):** Comparing the action of `γ` with the straight line bounds the
   mean square speed, hence the energy at some `t₀ ∈ [0, T]`, and conservation of energy bounds
   `‖γ'(t)‖` uniformly on `[0, T]` by a constant depending only on `L`, `θ`, `T`, and a bound `D`
   on `‖x₁ - x₀‖`. `PDEBase.Control.MinimizerSpeedBoundTorus` bounds `‖x₁ - x₀‖` for every
   minimizer, which removes `D`.

The proofs use the private `IsLiftMinimizer`, minimality among paths with the same endpoint in
`ℝⁿ`, which every `IsActionMinimizer` satisfies under `IsPeriodicTonelli L θ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

/-! ### Item 1: Definition 7.1 (Fixed-endpoint action minimizer) -/

/-- Shifting the starting point of a path by a lattice vector shifts the path by it. -/
private lemma path_sub_lattice {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ)
    (ω : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    path (x - WithLp.toLp 2 (fun i => (k i : ℝ))) 0 ω s =
      path x 0 ω s - WithLp.toLp 2 (fun i => (k i : ℝ)) := by
  unfold path; abel

/-- The action of a periodic Lagrangian does not change when the starting point of the path is
shifted by a lattice vector. -/
private lemma lagAction_sub_lattice {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ)
    (ω : ℝ → EuclideanSpace ℝ (Fin n)) :
    lagAction L T (x - WithLp.toLp 2 (fun i => (k i : ℝ))) ω = lagAction L T x ω := by
  unfold lagAction
  congr 1
  funext s
  rw [path_sub_lattice]
  have h := hL.periodic (ω s) k (path x 0 ω s - WithLp.toLp 2 (fun i => (k i : ℝ)))
  simp only [sub_add_cancel] at h
  exact h.symm

/-- A minimizer of the initial-cost problem (as in `exists_minimizer_initialCost`, Theorem D.1)
is an `IsActionMinimizer`: it minimizes the action among paths from `x₀` that end at the same
point of the torus. A competitor ending at `x₁ + k` is a competitor of the initial-cost problem
from `x₀ - k`, with the same action and the same initial cost, by the periodicity of `L` and
`g`. -/
theorem isActionMinimizer_of_initialCost {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ)
    {T : ℝ} (hT : 0 < T) {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgper : AnalysisBase.Domains.IsPeriodic g)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : Admissible 2 T 0 ω) (hend : path x₀ 0 ω T = x₁)
    (hopt : ∀ (x : EuclideanSpace ℝ (Fin n)) (ω' : ℝ → EuclideanSpace ℝ (Fin n)),
      Admissible 2 T 0 ω' → path x 0 ω' T = x₁ →
        lagAction L T x₀ ω + g x₀ ≤ lagAction L T x ω' + g x) :
    IsActionMinimizer L T x₀ ω := by
  refine ⟨hT, hω, intervalIntegrable_lag_path hL hT.le hω x₀, fun ω' hω' _ ⟨k, hk⟩ => ?_⟩
  set e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (k i : ℝ)) with he
  have hend' : path (x₀ - e) 0 ω' T = x₁ := by
    rw [he, path_sub_lattice, ← he, hk, hend, add_sub_cancel_right]
  have h := hopt (x₀ - e) ω' hω' hend'
  rw [he, lagAction_sub_lattice hL] at h
  have hg := hgper k (x₀ - e)
  rw [sub_add_cancel] at hg
  rw [← he, ← hg] at h
  linarith

/-- The minimality used in the proofs below: among velocities in `L²(0, T)` whose path ends at the
same point of `ℝⁿ`. It follows from `IsActionMinimizer` under `IsPeriodicTonelli L θ`, where
every action integrand of an `L²` velocity is integrable. -/
private def IsLiftMinimizer {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Admissible 2 T 0 ω ∧
    ∀ ω' : ℝ → EuclideanSpace ℝ (Fin n),
      Admissible 2 T 0 ω' → path x₀ 0 ω' T = path x₀ 0 ω T →
        lagAction L T x₀ ω ≤ lagAction L T x₀ ω'

private lemma isLiftMinimizer_of_isActionMinimizer {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hmin : IsActionMinimizer L T x₀ ω) :
    IsLiftMinimizer L T x₀ ω := by
  obtain ⟨hT, hω, _, hopt⟩ := hmin
  refine ⟨hω, fun ω' hω' hend => hopt ω' hω' (intervalIntegrable_lag_path hL hT.le hω' x₀)
    ⟨0, ?_⟩⟩
  rw [hend]
  simp
  rfl

/-! ### Velocity–momentum inversion and Hamiltonian of a periodic Tonelli Lagrangian -/

private lemma isSmooth_of_periodicTonelli {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    IsSmooth L (fun _ _ => (0 : ℝ)) where
  L_contDiff := hL.contDiff.of_le (by norm_num)
  c_diff := fun _ => differentiable_const _
  c_grad_cont := by simpa [gradient] using continuous_const

private lemma DvL_strong_mono {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    θ * ‖v₂ - v₁‖ ^ 2 ≤ inner ℝ (DvL L y v₂ - DvL L y v₁) (v₂ - v₁) := by
  have h1 := hL.taylor_lower y v₁ (v₂ - v₁)
  have h2 := hL.taylor_lower y v₂ (v₁ - v₂)
  simp only [add_sub_cancel] at h1 h2
  have hfd1 : fderiv ℝ (L y) v₁ (v₂ - v₁) = inner ℝ (DvL L y v₁) (v₂ - v₁) := by
    unfold DvL; rw [inner_gradient_left]
  have hfd2 : fderiv ℝ (L y) v₂ (v₁ - v₂) = -inner ℝ (DvL L y v₂) (v₂ - v₁) := by
    unfold DvL
    rw [inner_gradient_left, show v₁ - v₂ = -(v₂ - v₁) by abel, map_neg]
  rw [hfd1] at h1
  rw [hfd2, norm_sub_rev] at h2
  rw [inner_sub_left]
  linarith

private lemma existsUnique_DvL_eq {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y p : EuclideanSpace ℝ (Fin n)) :
    ∃! v : EuclideanSpace ℝ (Fin n), DvL L y v = p := by
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  -- Minimize f(v) = L y v - ⟪p, v⟫ on a large closed ball
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun v => L y v - inner ℝ p v
  have hf_cont : Continuous f :=
    (hL.contDiff_right y).continuous.sub (innerSL ℝ p).continuous
  let R : ℝ := 4 * (‖p‖ + 2 * K + 1) / θ + 1
  have hR_pos : 0 < R := by positivity
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn hne hf_cont.continuousOn
  have hout : ∀ v : EuclideanSpace ℝ (Fin n), R < ‖v‖ → f 0 < f v := by
    intro v hv
    have hL0 : L y 0 ≤ K := by simpa using (hK y 0).2
    have hLv : θ / 4 * ‖v‖ ^ 2 - K ≤ L y v := (hK y v).1
    have hcs : inner ℝ p v ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
    have h1 : ‖p‖ + 2 * K + 1 < θ / 4 * ‖v‖ := by
      have hA : θ / 4 * (4 * (‖p‖ + 2 * K + 1) / θ) = ‖p‖ + 2 * K + 1 := by
        field_simp [ne_of_gt hθ]
      have hlt : 4 * (‖p‖ + 2 * K + 1) / θ < ‖v‖ := by dsimp [R] at hv; linarith
      have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < θ / 4)
      linarith
    have hv1 : 1 ≤ ‖v‖ := by
      dsimp [R] at hv
      have hnn : 0 ≤ 4 * (‖p‖ + 2 * K + 1) / θ := by positivity
      linarith
    have h2 : (‖p‖ + 2 * K + 1) * ‖v‖ < θ / 4 * ‖v‖ ^ 2 := by nlinarith
    dsimp only [f]
    simp only [inner_zero_right, sub_zero]
    nlinarith
  have hv₀_glob : IsMinOn f Set.univ v₀ := by
    intro v _
    by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · exact hv₀_min hv
    · have hgt : R < ‖v‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      exact (hv₀_min (Metric.mem_closedBall_self hR_pos.le)).trans (hout v hgt).le
  have hfd_zero : fderiv ℝ f v₀ = 0 :=
    (hv₀_glob.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hfd_f : HasFDerivAt f (fderiv ℝ (L y) v₀ - innerSL ℝ p) v₀ :=
    ((hL.contDiff_right y).differentiable (by norm_num) v₀).hasFDerivAt.sub
      (innerSL ℝ p).hasFDerivAt
  have hDvL : DvL L y v₀ = p := by
    have heq : fderiv ℝ (L y) v₀ = innerSL ℝ p := sub_eq_zero.mp (hfd_f.fderiv.symm.trans hfd_zero)
    unfold DvL gradient
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply p
  refine ⟨v₀, hDvL, fun v hv => ?_⟩
  have hmono := DvL_strong_mono hL y v₀ v
  rw [hv, hDvL, sub_self, inner_zero_left] at hmono
  have hsq : ‖v - v₀‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v - v₀‖]
  have h0 : ‖v - v₀‖ = 0 := by nlinarith [norm_nonneg (v - v₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma DvL_velOfMom {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y p : EuclideanSpace ℝ (Fin n)) :
    DvL L y (velOfMom L y p) = p := by
  classical
  have hex : ∃ v, DvL L y v = p := (existsUnique_DvL_eq hL y p).exists
  unfold velOfMom
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma velOfMom_DvL {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y v : EuclideanSpace ℝ (Fin n)) :
    velOfMom L y (DvL L y v) = v :=
  (existsUnique_DvL_eq hL y (DvL L y v)).unique (DvL_velOfMom hL y (DvL L y v)) rfl

/-- `hamOfTonelli L y p` equals the Legendre transform `⨆ v, (⟪p, v⟫ - L y v)`. -/
theorem hamOfTonelli_eq_iSup {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y p : EuclideanSpace ℝ (Fin n)) :
    hamOfTonelli L y p = ⨆ v : EuclideanSpace ℝ (Fin n), (inner ℝ p v - L y v) := by
  let v₀ := velOfMom L y p
  have hmax : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ p v - L y v ≤ inner ℝ p v₀ - L y v₀ := by
    intro v
    have htan := hL.tangent_le y v v₀
    have hfd : fderiv ℝ (L y) v₀ (v - v₀) = inner ℝ p (v - v₀) := by
      have : DvL L y v₀ = p := DvL_velOfMom hL y p
      rw [← this]; unfold DvL; rw [inner_gradient_left]
    rw [hfd, inner_sub_right] at htan
    linarith
  have hbdd : BddAbove (Set.range fun v : EuclideanSpace ℝ (Fin n) => inner ℝ p v - L y v) :=
    ⟨inner ℝ p v₀ - L y v₀, by rintro _ ⟨v, rfl⟩; exact hmax v⟩
  unfold hamOfTonelli
  apply le_antisymm
  · exact le_ciSup hbdd v₀
  · exact ciSup_le hmax

private lemma contDiff_DvL_of_periodicTonelli {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => DvL L z.1 z.2) := by
  have hs := isSmooth_of_periodicTonelli hL
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => DvL L z.1 z.2) =
      fun z => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (Function.uncurry L) z).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) := by
    funext z; unfold DvL gradient; rw [hs.fderiv_right]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    ((hL.contDiff.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const)

private lemma contDiff_DxL_of_periodicTonelli {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => DxL L z.1 z.2) := by
  have hs := isSmooth_of_periodicTonelli hL
  have heq : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => DxL L z.1 z.2) =
      fun z => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (Function.uncurry L) z).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) := by
    funext z; unfold DxL gradient; rw [hs.fderiv_left]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    ((hL.contDiff.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const)

/-- **`C¹` regularity of the inverse velocity map** (used in Theorem D.6,
`appendix-minimizers.tex`, lines 222–231): under `IsPeriodicTonelli L θ`,
`(y, p) ↦ velOfMom L y p` is `C¹` on `ℝⁿ × ℝⁿ`. -/
theorem contDiff_velOfMom {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ContDiff ℝ 1 (Function.uncurry (velOfMom L)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : E × E → E × E := fun z => (z.1, DvL L z.1 z.2)
  let Ψ : E × E → E × E := fun z => (z.1, velOfMom L z.1 z.2)
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_fst.prodMk (contDiff_DvL_of_periodicTonelli hL)
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun ⟨y, v⟩ => Prod.ext rfl (velOfMom_DvL hL y v)
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun ⟨y, p⟩ => Prod.ext rfl (DvL_velOfMom hL y p)
  -- Show Ψ is ContDiffAt ℝ 1 at every (y, p) via Mathlib's inverse function theorem
  have hΨ_cd : ContDiff ℝ 1 Ψ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨y, p⟩
    let v := velOfMom L y p
    have hv : DvL L y v = p := DvL_velOfMom hL y p
    let DΦ := fderiv ℝ Φ (y, v)
    have hDΦ : HasFDerivAt Φ DΦ (y, v) := (hΦ_cd.differentiable one_ne_zero (y, v)).hasFDerivAt
    -- DΦ is injective: if DΦ (dy, dv) = 0 then dy = 0 and D_v(DvL) dv = 0, so dv = 0 by hess_lower
    have hDΦ_inj : Function.Injective DΦ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨dy, dv⟩ hzero
      have hfst : (DΦ (dy, dv)).1 = dy := by
        have h1 : HasFDerivAt (fun z : E × E => (Φ z).1)
            (ContinuousLinearMap.fst ℝ E E) (y, v) := hasFDerivAt_fst
        have h2 : HasFDerivAt (fun z : E × E => (Φ z).1)
            ((ContinuousLinearMap.fst ℝ E E).comp DΦ) (y, v) := by
          change HasFDerivAt (ContinuousLinearMap.fst ℝ E E ∘ Φ) _ (y, v)
          exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp (y, v) hDΦ
        have heq := h2.unique h1
        exact congrArg (fun f => f (dy, dv)) heq
      have hdy : dy = 0 := by rw [← hfst, hzero]; rfl
      subst hdy
      have hsnd : (DΦ (0, dv)).2 = fderiv ℝ (DvL L y) v dv := by
        have h1 : HasFDerivAt (fun w : E => (Φ (y, w)).2)
            ((ContinuousLinearMap.snd ℝ E E).comp (DΦ.comp (ContinuousLinearMap.inr ℝ E E))) v :=
          ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp (y, v) hDΦ).comp v
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) y v)
        exact congrArg (fun f => f dv) h1.fderiv.symm
      have hDv : fderiv ℝ (DvL L y) v dv = 0 := by
        rw [← hsnd, hzero]; rfl
      -- Inner product ⟪fderiv (DvL L y) v dv, dv⟫ = fderiv (fderiv (L y)) v dv dv ≥ θ ‖dv‖²
      have hhess : inner ℝ (fderiv ℝ (DvL L y) v dv) dv = fderiv ℝ (fderiv ℝ (L y)) v dv dv := by
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (L y)) v :=
          ((hL.contDiff_right y).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
        have hcomp : HasFDerivAt (DvL L y)
            ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
              (fderiv ℝ (fderiv ℝ (L y)) v)) v :=
          (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp v
            hdiff_fd.hasFDerivAt
        rw [hcomp.fderiv]
        simp only [ContinuousLinearMap.comp_apply]
        exact InnerProductSpace.toDual_symm_apply
      have hlow := hL.hess_lower y v dv
      rw [← hhess, hDv, inner_zero_left] at hlow
      have hθ := hL.theta_pos
      have hsq : ‖dv‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖dv‖]
      have hdv0 : ‖dv‖ = 0 := by nlinarith [norm_nonneg dv]
      exact Prod.ext rfl (norm_eq_zero.mp hdv0)
    let eDΦ : (E × E) ≃L[ℝ] (E × E) :=
      (LinearEquiv.ofInjectiveEndo DΦ.toLinearMap hDΦ_inj).toContinuousLinearEquiv
    have hDΦ_eq : HasFDerivAt Φ (eDΦ : (E × E) →L[ℝ] (E × E)) (y, v) := by
      convert hDΦ using 1
      exact ContinuousLinearMap.ext fun _ => rfl
    have hcd_at : ContDiffAt ℝ 1 Φ (y, v) := hΦ_cd.contDiffAt
    have hloc_cd := hcd_at.to_localInverse hDΦ_eq one_ne_zero
    -- Since Φ is globally inverted by Ψ, Ψ agrees with localInverse near Φ (y, v) = (y, p)
    have hloc_eq : Ψ =ᶠ[𝓝 (y, p)] hcd_at.localInverse hDΦ_eq one_ne_zero := by
      have hopen := (hcd_at.toOpenPartialHomeomorph Φ hDΦ_eq one_ne_zero).open_target
      have hmem : (y, p) ∈ (hcd_at.toOpenPartialHomeomorph Φ hDΦ_eq one_ne_zero).target := by
        have := hcd_at.image_mem_toOpenPartialHomeomorph_target hDΦ_eq one_ne_zero
        simpa only [Φ, hv] using this
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hright : Φ ((hcd_at.toOpenPartialHomeomorph Φ hDΦ_eq one_ne_zero).symm z) = z :=
        (hcd_at.toOpenPartialHomeomorph Φ hDΦ_eq one_ne_zero).right_inv hz
      have hleft : Ψ (Φ ((hcd_at.toOpenPartialHomeomorph Φ hDΦ_eq one_ne_zero).symm z)) =
          (hcd_at.toOpenPartialHomeomorph Φ hDΦ_eq one_ne_zero).symm z := hΨΦ _
      change Ψ z = (hcd_at.toOpenPartialHomeomorph Φ hDΦ_eq one_ne_zero).symm z
      rw [← hleft, hright]
    have hcd_yp : ContDiffAt ℝ 1 (hcd_at.localInverse hDΦ_eq one_ne_zero) (y, p) := by
      simpa only [Φ, hv] using hloc_cd
    exact hcd_yp.congr_of_eventuallyEq hloc_eq
  exact contDiff_snd.comp hΨ_cd

private lemma hasFDerivAt_hamOfTonelli {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (Function.uncurry (hamOfTonelli L))
      ((innerSL ℝ (-DxL L y (velOfMom L y p))).comp (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ (velOfMom L y p)).comp (ContinuousLinearMap.snd ℝ _ _)) (y, p) := by
  let E := EuclideanSpace ℝ (Fin n)
  let v := velOfMom L y p
  have hv : DvL L y v = p := DvL_velOfMom hL y p
  have hs := isSmooth_of_periodicTonelli hL
  have hv_cd : ContDiff ℝ 1 (Function.uncurry (velOfMom L)) := contDiff_velOfMom hL
  have hv_diff : HasFDerivAt (Function.uncurry (velOfMom L))
      (fderiv ℝ (Function.uncurry (velOfMom L)) (y, p)) (y, p) :=
    (hv_cd.differentiable one_ne_zero (y, p)).hasFDerivAt
  have h1 : HasFDerivAt (fun z : E × E => inner ℝ z.2 (velOfMom L z.1 z.2))
      ((innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ E E) +
        (innerSL ℝ p).comp (fderiv ℝ (Function.uncurry (velOfMom L)) (y, p))) (y, p) := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := (y, p))).inner ℝ hv_diff
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dy, dp⟩ => ?_)
    simp [real_inner_comm, v]
    ring
  have h2 : HasFDerivAt (fun z : E × E => L z.1 (velOfMom L z.1 z.2))
      ((fderiv ℝ (Function.uncurry L) (y, v)).comp
        ((ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ (Function.uncurry (velOfMom L)) (y, p))))
      (y, p) := by
    change HasFDerivAt (Function.uncurry L ∘ fun z : E × E => (z.1, velOfMom L z.1 z.2)) _ (y, p)
    exact (hs.hasFDerivAt_uncurry (y, v)).comp (y, p)
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := (y, p))).prodMk hv_diff)
  have hsub := h1.sub h2
  refine hsub.congr_fderiv (ContinuousLinearMap.ext fun ⟨dy, dp⟩ => ?_)
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, innerSL_apply_apply, inner_neg_left]
  rw [hs.fderiv_uncurry_apply y v dy (fderiv ℝ (Function.uncurry (velOfMom L)) (y, p) (dy, dp)), hv]
  ring

private lemma DvL_hamOfTonelli {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y p : EuclideanSpace ℝ (Fin n)) :
    DvL (hamOfTonelli L) y p = velOfMom L y p := by
  have h := (hasFDerivAt_hamOfTonelli hL y p).comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) y p)
  have hfd : fderiv ℝ (hamOfTonelli L y) p = innerSL ℝ (velOfMom L y p) := by
    change fderiv ℝ (Function.uncurry (hamOfTonelli L) ∘ Prod.mk y) p = _
    rw [h.fderiv]
    exact ContinuousLinearMap.ext fun dp => by simp
  unfold DvL gradient
  rw [hfd]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _

private lemma DxL_hamOfTonelli {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (y p : EuclideanSpace ℝ (Fin n)) :
    DxL (hamOfTonelli L) y p = -DxL L y (velOfMom L y p) := by
  have h := (hasFDerivAt_hamOfTonelli hL y p).comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y p)
  have hfd : fderiv ℝ (fun z => hamOfTonelli L z p) y =
      innerSL ℝ (-DxL L y (velOfMom L y p)) := by
    change fderiv ℝ (Function.uncurry (hamOfTonelli L) ∘ fun z => (z, p)) y = _
    rw [h.fderiv]
    exact ContinuousLinearMap.ext fun dy => by simp
  unfold DxL gradient
  rw [hfd]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply _

/-! ### Inner variation (Erdmann / Du Bois–Reymond): essential boundedness of `ω` -/

private lemma inner_variation_energy_const {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLiftMinimizer L T x₀ ω) :
    ∃ E₀ : ℝ, ∀ᵐ u ∂volume.restrict (Set.Ioc 0 T),
      inner ℝ (DvL L (path x₀ 0 ω u) (ω u)) (ω u) - L (path x₀ 0 ω u) (ω u) = E₀ := by
  let γ := path x₀ 0 ω
  have hs := isSmooth_of_periodicTonelli hL
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  obtain ⟨Cf, hCf_pos, hCf⟩ := hL.fderiv_growth
  have hθ := hL.theta_pos
  have hω := hmin.1
  have hω_int : IntegrableOn ω (Set.Ioc 0 T) volume :=
    admissible_integrableOn (by norm_num) hω
  have hω_sq : IntegrableOn (fun u => ‖ω u‖ ^ 2) (Set.Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (intervalIntegrable_sq hT.le hω)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_path_Icc (by norm_num) hT.le hω x₀
  -- Energy function E(u) = ⟪DvL(γ u, ω u), ω u⟫ - L(γ u, ω u) is integrable on (0, T]
  let Efn : ℝ → ℝ := fun u => inner ℝ (DvL L (γ u) (ω u)) (ω u) - L (γ u) (ω u)
  have hEfn_asm : AEStronglyMeasurable Efn (volume.restrict (Set.Ioc 0 T)) := by
    have hγm : AEStronglyMeasurable γ (volume.restrict (Set.Ioc 0 T)) :=
      (hγ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hDv : AEStronglyMeasurable (fun u => DvL L (γ u) (ω u)) (volume.restrict (Set.Ioc 0 T)) :=
      hs.continuous_DvL.comp_aestronglyMeasurable (hγm.prodMk hω_int.aestronglyMeasurable)
    have hLm : AEStronglyMeasurable (fun u => L (γ u) (ω u)) (volume.restrict (Set.Ioc 0 T)) :=
      hL.continuous_L.comp_aestronglyMeasurable (hγm.prodMk hω_int.aestronglyMeasurable)
    exact (hDv.inner hω_int.aestronglyMeasurable).sub hLm
  have hEfn_bound : ∀ y v : EuclideanSpace ℝ (Fin n),
      |inner ℝ (DvL L y v) v - L y v| ≤ (2 * Cf + θ⁻¹ + 1) * ‖v‖ ^ 2 + (Cf + K) := by
    intro y v
    have h1 : |inner ℝ (DvL L y v) v| ≤ Cf * (1 + ‖v‖) * ‖v‖ := by
      have hDv : ‖DvL L y v‖ ≤ Cf * (1 + ‖v‖) := by
        unfold DvL; rw [norm_gradient_eq]; exact hCf y v
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hDv (norm_nonneg v))
    have h2 : |L y v| ≤ θ⁻¹ * ‖v‖ ^ 2 + K := by
      rw [abs_le]
      have hnn : 0 ≤ θ / 4 * ‖v‖ ^ 2 := by positivity
      have hnn2 : 0 ≤ θ⁻¹ * ‖v‖ ^ 2 := by positivity
      exact ⟨by linarith [(hK y v).1], (hK y v).2⟩
    have hv_le : ‖v‖ ≤ ‖v‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖v‖ - 1)]
    calc |inner ℝ (DvL L y v) v - L y v|
        ≤ |inner ℝ (DvL L y v) v| + |L y v| := abs_sub _ _
      _ ≤ Cf * (1 + ‖v‖) * ‖v‖ + (θ⁻¹ * ‖v‖ ^ 2 + K) := add_le_add h1 h2
      _ ≤ (2 * Cf + θ⁻¹ + 1) * ‖v‖ ^ 2 + (Cf + K) := by nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
  have hEfn_int : IntegrableOn Efn (Set.Ioc 0 T) volume := by
    refine ((hω_sq.const_mul (2 * Cf + θ⁻¹ + 1)).add
      (integrableOn_const (C := Cf + K) (by simp))).mono' hEfn_asm
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact hEfn_bound (γ u) (ω u)
  -- Show ∫₀ᵀ Efn u * deriv φ u = 0 for every φ ∈ C_c¹(0, T)
  have hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
      ∫ u in (0 : ℝ)..T, Efn u * deriv φ u = 0 := by
    intro φ hφ hcs hsupp
    have hφ'_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
    obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hφ'_cont.continuousOn
    have hMφ_nn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0 ⟨le_rfl, hT.le⟩)
    let δ : ℝ := 1 / (2 * (Mφ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hφ_zero_out : ∀ u, u ∉ Set.Ioo 0 T → φ u = 0 := fun u hu =>
      image_eq_zero_of_notMem_tsupport fun hmem => hu (hsupp hmem)
    have hφ'_zero_out : ∀ u, u ∉ Set.Ioo 0 T → deriv φ u = 0 := fun u hu => by
      have hnot : u ∉ tsupport φ := fun hmem => hu (hsupp hmem)
      have hev : φ =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      rw [hev.deriv_eq, deriv_const]
    have hφ'_bdd : ∀ u, |deriv φ u| ≤ Mφ := fun u => by
      by_cases hu : u ∈ Set.Ioo 0 T
      · simpa [Real.norm_eq_abs] using hMφ u ⟨hu.1.le, hu.2.le⟩
      · rw [hφ'_zero_out u hu, abs_zero]; exact hMφ_nn
    -- For |ε| < δ, σ ε u = u + ε * φ u is a C¹ diffeomorphism fixing [0, T]
    let σ : ℝ → ℝ → ℝ := fun ε u => u + ε * φ u
    let σ' : ℝ → ℝ → ℝ := fun ε u => 1 + ε * deriv φ u
    have hσ_deriv : ∀ ε u, HasDerivAt (σ ε) (σ' ε u) u := fun ε u => by
      have h1 := ((hφ.differentiable one_ne_zero u).hasDerivAt).const_mul ε
      exact (hasDerivAt_id u).add h1
    have hσ'_bounds : ∀ ε, |ε| ≤ δ → ∀ u, (1 / 2 : ℝ) ≤ σ' ε u ∧ σ' ε u ≤ 3 / 2 := by
      intro ε hε u
      have h1 : |ε * deriv φ u| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |ε| * |deriv φ u| ≤ δ * Mφ := mul_le_mul hε (hφ'_bdd u) (abs_nonneg _) hδ_pos.le
          _ ≤ δ * (Mφ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
          _ = 1 / 2 := by dsimp [δ]; field_simp [show Mφ + 1 ≠ 0 by positivity]
      have h2 := abs_le.mp h1
      dsimp only [σ']
      exact ⟨by linarith, by linarith⟩
    -- Reparametrized action functional J(ε) = ∫₀ᵀ σ'(ε, u) * L(γ u, (σ'(ε, u))⁻¹ • ω u) du
    let F : ℝ → ℝ → ℝ := fun ε u => σ' ε u * L (γ u) ((σ' ε u)⁻¹ • ω u)
    let J : ℝ → ℝ := fun ε => ∫ u in (0 : ℝ)..T, F ε u
    have hJ_ge : ∀ ε, |ε| ≤ δ → J 0 ≤ J ε := by
      intro ε hε
      have hσ_mono : StrictMono (σ ε) :=
        strictMono_of_deriv_pos fun u => by
          rw [(hσ_deriv ε u).deriv]; linarith [(hσ'_bounds ε hε u).1]
      have hσ_cont : Continuous (σ ε) := continuous_id.add (continuous_const.mul hφ.continuous)
      have hσ_0 : σ ε 0 = 0 := by simp [σ, hφ_zero_out 0 (by simp)]
      have hσ_T : σ ε T = T := by simp [σ, hφ_zero_out T (by simp)]
      have hσ_bij : Function.Bijective (σ ε) := by
        refine ⟨hσ_mono.injective, fun s => ?_⟩
        have hlo : ∃ a, σ ε a ≤ s := ⟨min s 0, by
          simp [σ, hφ_zero_out (min s 0) (fun h => by linarith [h.1, min_le_right s 0])]⟩
        have hhi : ∃ b, s ≤ σ ε b := ⟨max s T, by
          simp [σ, hφ_zero_out (max s T) (fun h => by linarith [h.2, le_max_right s T])]⟩
        obtain ⟨a, ha⟩ := hlo
        obtain ⟨b, hb⟩ := hhi
        by_cases hab : a ≤ b
        · exact intermediate_value_Icc hab hσ_cont.continuousOn ⟨ha, hb⟩ |>.imp fun u hu => hu.2
        · have : s ≤ σ ε a := hb.trans (hσ_mono (lt_of_not_ge hab)).le
          exact ⟨a, le_antisymm ha this⟩
      let η : ℝ → ℝ := Function.invFun (σ ε)
      have hη_σ : ∀ u, η (σ ε u) = u := Function.leftInverse_invFun hσ_bij.1
      have hσ_η : ∀ s, σ ε (η s) = s := Function.rightInverse_invFun hσ_bij.2
      have hσ_img : ∀ u ∈ Set.Icc (0 : ℝ) T, σ ε '' Set.Ioc 0 u = Set.Ioc 0 (σ ε u) := by
        intro u hu
        ext s
        simp only [Set.mem_image, Set.mem_Ioc]
        constructor
        · rintro ⟨r, ⟨hr0, hru⟩, rfl⟩
          exact ⟨hσ_0 ▸ hσ_mono hr0, hσ_mono.monotone hru⟩
        · intro ⟨hs0, hsu⟩
          refine ⟨η s, ⟨?_, ?_⟩, hσ_η s⟩
          · by_contra hle
            have := hσ_mono.monotone (not_lt.mp hle)
            rw [hσ_η, hσ_0] at this; linarith
          · by_contra hgt
            have := hσ_mono (not_le.mp hgt)
            rw [hσ_η] at this; linarith
      let ωε : ℝ → EuclideanSpace ℝ (Fin n) := fun s => (σ' ε (η s))⁻¹ • ω (η s)
      have hη_cont : Continuous η := by
        let hhomeo : Homeomorph ℝ ℝ := (hσ_mono.orderIsoOfSurjective (σ ε) hσ_bij.2).toHomeomorph
        have : η = hhomeo.symm := funext fun s =>
          hσ_bij.1 ((hσ_η s).trans (hhomeo.apply_symm_apply s).symm)
        rw [this]; exact hhomeo.symm.continuous
      have hη_meas : Measurable η := hη_cont.measurable
      have hωε_adm : Admissible 2 T 0 ωε := by
        unfold Admissible
        have hω_meas : AEStronglyMeasurable ω (volume.restrict (Set.Ioc 0 T)) :=
          hω.aestronglyMeasurable
        have hη_qmp : MeasureTheory.QuasiMeasurePreserving η (volume.restrict (Set.Ioc 0 T))
            (volume.restrict (Set.Ioc 0 T)) := by
          refine ⟨hη_meas, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
          have hpre : η ⁻¹' s ∩ Set.Ioc 0 T = σ ε '' (s ∩ Set.Ioc 0 T) := by
            ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
            constructor
            · rintro ⟨hrs, hr0, hrT⟩
              refine ⟨η r, ⟨hrs, ?_, ?_⟩, hσ_η r⟩
              · by_contra h
                have := hσ_mono.monotone (not_lt.mp h); rw [hσ_η, hσ_0] at this; linarith
              · by_contra h
                have := hσ_mono (not_le.mp h); rw [hσ_η, hσ_T] at this; linarith
            · rintro ⟨u, ⟨hus, hu0, huT⟩, rfl⟩
              exact ⟨by rwa [hη_σ], hσ_0 ▸ hσ_mono hu0, hσ_T ▸ hσ_mono.monotone huT⟩
          rw [Measure.map_apply hη_meas hs, Measure.restrict_apply (hη_meas hs), hpre]
          rw [Measure.restrict_apply hs] at hs0
          have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
            (f := σ ε) (s := s ∩ Set.Ioc 0 T) (hs.inter measurableSet_Ioc)
            (fun u _ => (hσ_deriv ε u).hasDerivWithinAt)
            hσ_mono.injective.injOn (fun _ => (1 : ENNReal))
          simp only [MeasureTheory.setLIntegral_one, mul_one] at h1
          rw [h1]
          exact MeasureTheory.setLIntegral_measure_zero (s ∩ Set.Ioc 0 T) _ hs0
        have hωε_asm : AEStronglyMeasurable ωε (volume.restrict (Set.Ioc 0 T)) := by
          have hc : Continuous (fun s => (σ' ε (η s))⁻¹) :=
            (continuous_const.add (continuous_const.mul (hφ'_cont.comp hη_cont))).inv₀
              fun s => by
                have hpos := (hσ'_bounds ε hε (η s)).1
                dsimp only [σ'] at hpos
                change 1 + ε * deriv φ (η s) ≠ 0
                linarith
          exact hc.aestronglyMeasurable.smul (hω_meas.comp_quasiMeasurePreserving hη_qmp)
        rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
          (by norm_num) (by norm_num) hωε_asm]
        have hIoc_eq : σ ε '' Set.Ioc 0 T = Set.Ioc 0 T := by
          rw [hσ_img T ⟨hT.le, le_rfl⟩, hσ_T]
        have hlint := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
          (f := σ ε) (s := Set.Ioc 0 T) measurableSet_Ioc
          (fun u _ => (hσ_deriv ε u).hasDerivWithinAt)
          hσ_mono.injective.injOn (fun s => ‖ωε s‖ₑ ^ (2 : ℝ))
        rw [hIoc_eq] at hlint
        rw [show (ENNReal.ofReal 2).toReal = (2 : ℝ) by norm_num]
        rw [hlint]
        have hbound_lint : ∫⁻ u in Set.Ioc 0 T, ENNReal.ofReal |σ' ε u| * ‖ωε (σ ε u)‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal 2 * ∫⁻ u in Set.Ioc 0 T, ‖ω u‖ₑ ^ (2 : ℝ) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono_ae (Eventually.of_forall fun u => ?_)
          have hpos : 0 < σ' ε u := by linarith [(hσ'_bounds ε hε u).1]
          have hge : (1 / 2 : ℝ) ≤ σ' ε u := (hσ'_bounds ε hε u).1
          simp only [ωε, hη_σ, enorm_smul, Real.enorm_eq_ofReal_abs, abs_inv, abs_of_pos hpos]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos), ← ENNReal.ofReal_mul hpos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_two, inv_pow]
          have h1 : σ' ε u * ((σ' ε u) ^ 2)⁻¹ = (σ' ε u)⁻¹ := by field_simp [ne_of_gt hpos]
          rw [h1, inv_le_comm₀ hpos (by norm_num)]
          linarith
        have hω_lt : ∫⁻ u in Set.Ioc 0 T, ‖ω u‖ₑ ^ (2 : ℝ) < ⊤ := by
          have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
            hω.aestronglyMeasurable).mp hω.eLpNorm_lt_top
          simpa [show (ENNReal.ofReal 2).toReal = (2 : ℝ) by norm_num] using this
        exact lt_of_le_of_lt hbound_lint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_lt)
      -- Path identity: path x₀ 0 ωε (σ ε u) = path x₀ 0 ω u for all u ∈ [0, T]
      have hpath_eq : ∀ u ∈ Set.Icc (0 : ℝ) T, path x₀ 0 ωε (σ ε u) = γ u := by
        intro u hu
        unfold path γ
        congr 1
        have hσu_nn : 0 ≤ σ ε u := hσ_0 ▸ hσ_mono.monotone hu.1
        rw [intervalIntegral.integral_of_le hσu_nn, intervalIntegral.integral_of_le hu.1,
          ← hσ_img u hu]
        rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
          (fun r _ => (hσ_deriv ε r).hasDerivWithinAt) hσ_mono.injective.injOn ωε]
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        have hpos : 0 < σ' ε r := by linarith [(hσ'_bounds ε hε r).1]
        simp only [ωε, hη_σ, abs_of_pos hpos, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
      have hend_eq : path x₀ 0 ωε T = path x₀ 0 ω T := by
        nth_rw 1 [← hσ_T]; exact hpath_eq T ⟨hT.le, le_rfl⟩
      have hact_eq : lagAction L T x₀ ωε = J ε := by
        unfold lagAction J
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
        have hIoc_eq : σ ε '' Set.Ioc 0 T = Set.Ioc 0 T := by
          rw [hσ_img T ⟨hT.le, le_rfl⟩, hσ_T]
        nth_rw 1 [← hIoc_eq]
        rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
          (fun r _ => (hσ_deriv ε r).hasDerivWithinAt) hσ_mono.injective.injOn
          (fun s => L (path x₀ 0 ωε s) (ωε s))]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        have hpos : 0 < σ' ε r := by linarith [(hσ'_bounds ε hε r).1]
        simp only [F, ωε, hη_σ, abs_of_pos hpos, smul_eq_mul,
          hpath_eq r ⟨hr.1.le, hr.2⟩]
      have hJ0 : J 0 = lagAction L T x₀ ω := by
        unfold J F lagAction γ
        simp [σ']
      rw [hJ0, ← hact_eq]
      exact hmin.2 ωε hωε_adm hend_eq
    -- Differentiate J at ε = 0 via dominated convergence
    let F' : ℝ → ℝ → ℝ := fun ε u =>
      deriv φ u * (L (γ u) ((σ' ε u)⁻¹ • ω u) -
        (σ' ε u)⁻¹ * inner ℝ (DvL L (γ u) ((σ' ε u)⁻¹ • ω u)) (ω u))
    have hF_diff : ∀ u ∈ Set.Ioc (0 : ℝ) T, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (fun e => F e u) (F' ε u) ε := by
      intro u _ ε hε_ball
      have hε : |ε| ≤ δ := (by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball : |ε| < δ).le
      have hpos : 0 < σ' ε u := by linarith [(hσ'_bounds ε hε u).1]
      have hσ'_d : HasDerivAt (fun e => σ' e u) (deriv φ u) ε :=
        (((hasDerivAt_id' ε).mul_const (deriv φ u)).const_add (1 : ℝ)).congr_deriv (by ring)
      have hinv_d : HasDerivAt (fun e => (σ' e u)⁻¹) (-(deriv φ u) / (σ' ε u) ^ 2) ε := by
        have h := hσ'_d.inv (ne_of_gt hpos)
        exact h.congr_deriv (by ring)
      have hvel_d : HasDerivAt (fun e => (σ' e u)⁻¹ • ω u)
          ((-(deriv φ u) / (σ' ε u) ^ 2) • ω u) ε := hinv_d.smul_const (ω u)
      have hL_d : HasDerivAt (fun e => L (γ u) ((σ' e u)⁻¹ • ω u))
          (inner ℝ (DvL L (γ u) ((σ' ε u)⁻¹ • ω u)) ((-(deriv φ u) / (σ' ε u) ^ 2) • ω u)) ε := by
        have h := (hs.differentiableAt_right (γ u) ((σ' ε u)⁻¹ • ω u)).hasFDerivAt.comp_hasDerivAt
          ε hvel_d
        exact h.congr_deriv (by unfold DvL; rw [inner_gradient_left])
      have hmul := hσ'_d.mul hL_d
      refine hmul.congr_deriv ?_
      dsimp only [F']
      rw [inner_smul_right]
      field_simp [ne_of_gt hpos]
      ring
    let B : ℝ := Mφ * (4 * θ⁻¹ + 6 * Cf + K + 1)
    let bound : ℝ → ℝ := fun u => B * (‖ω u‖ ^ 2 + 1)
    have hF'_bound : ∀ u ∈ Set.Ioc (0 : ℝ) T, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
        ‖F' ε u‖ ≤ bound u := by
      intro u _ ε hε_ball
      have hε : |ε| ≤ δ := (by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball : |ε| < δ).le
      have hlo : (1 / 2 : ℝ) ≤ σ' ε u := (hσ'_bounds ε hε u).1
      have hpos : 0 < σ' ε u := by linarith
      have hinv_le : (σ' ε u)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hpos (by norm_num)]; linarith
      have hnorm_v : ‖(σ' ε u)⁻¹ • ω u‖ ≤ 2 * ‖ω u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
        exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      have hL_abs : |L (γ u) ((σ' ε u)⁻¹ • ω u)| ≤ 4 * θ⁻¹ * ‖ω u‖ ^ 2 + K := by
        rw [abs_le]
        have h1 := (hK (γ u) ((σ' ε u)⁻¹ • ω u)).1
        have h2 := (hK (γ u) ((σ' ε u)⁻¹ • ω u)).2
        have hsq : ‖(σ' ε u)⁻¹ • ω u‖ ^ 2 ≤ 4 * ‖ω u‖ ^ 2 := by
          have hm := mul_le_mul hnorm_v hnorm_v (norm_nonneg _) (by positivity)
          linarith [sq ‖(σ' ε u)⁻¹ • ω u‖, sq ‖ω u‖]
        have hnn1 : 0 ≤ θ / 4 * ‖(σ' ε u)⁻¹ • ω u‖ ^ 2 := by positivity
        have hnn2 : 0 ≤ 4 * θ⁻¹ * ‖ω u‖ ^ 2 := by positivity
        have hmul_θ : θ⁻¹ * ‖(σ' ε u)⁻¹ • ω u‖ ^ 2 ≤ θ⁻¹ * (4 * ‖ω u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hθ.le)
        exact ⟨by linarith, by linarith⟩
      have hDv_le : ‖DvL L (γ u) ((σ' ε u)⁻¹ • ω u)‖ ≤ Cf * (1 + 2 * ‖ω u‖) := by
        have h1 : ‖DvL L (γ u) ((σ' ε u)⁻¹ • ω u)‖ ≤ Cf * (1 + ‖(σ' ε u)⁻¹ • ω u‖) := by
          unfold DvL; rw [norm_gradient_eq]; exact hCf _ _
        have h2 : Cf * (1 + ‖(σ' ε u)⁻¹ • ω u‖) ≤ Cf * (1 + 2 * ‖ω u‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hCf_pos
        exact h1.trans h2
      have hterm2 : |(σ' ε u)⁻¹ * inner ℝ (DvL L (γ u) ((σ' ε u)⁻¹ • ω u)) (ω u)| ≤
          2 * Cf * (1 + 2 * ‖ω u‖) * ‖ω u‖ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        have hcs := abs_real_inner_le_norm (DvL L (γ u) ((σ' ε u)⁻¹ • ω u)) (ω u)
        have hmul1 : |inner ℝ (DvL L (γ u) ((σ' ε u)⁻¹ • ω u)) (ω u)| ≤
            Cf * (1 + 2 * ‖ω u‖) * ‖ω u‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hDv_le (norm_nonneg _))
        have hmul2 := mul_le_mul hinv_le hmul1 (abs_nonneg _) (by positivity)
        linarith
      have hv_le : ‖ω u‖ ≤ ‖ω u‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖ω u‖ - 1)]
      rw [Real.norm_eq_abs]
      dsimp only [F', bound, B]
      rw [abs_mul]
      have hsum : |L (γ u) ((σ' ε u)⁻¹ • ω u) -
            (σ' ε u)⁻¹ * inner ℝ (DvL L (γ u) ((σ' ε u)⁻¹ • ω u)) (ω u)| ≤
          (4 * θ⁻¹ + 6 * Cf + K + 1) * (‖ω u‖ ^ 2 + 1) := by
        have htri := abs_sub (L (γ u) ((σ' ε u)⁻¹ • ω u))
          ((σ' ε u)⁻¹ * inner ℝ (DvL L (γ u) ((σ' ε u)⁻¹ • ω u)) (ω u))
        have hpoly : 2 * Cf * (1 + 2 * ‖ω u‖) * ‖ω u‖ ≤ 6 * Cf * (‖ω u‖ ^ 2 + 1) := by
          have h1 : 2 * Cf * ‖ω u‖ ≤ 2 * Cf * (‖ω u‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hv_le (by positivity)
          have h2 : 4 * Cf * ‖ω u‖ ^ 2 ≤ 4 * Cf * (‖ω u‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have h4θ : 4 * θ⁻¹ * ‖ω u‖ ^ 2 ≤ 4 * θ⁻¹ * (‖ω u‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hK1 : K ≤ (K + 1) * (‖ω u‖ ^ 2 + 1) := by
          have : 0 ≤ (K + 1) * ‖ω u‖ ^ 2 := by positivity
          linarith
        linarith
      have h1 := mul_le_mul (hφ'_bdd u) hsum (abs_nonneg _) hMφ_nn
      linarith
    have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (F ε) (volume.restrict (Set.uIoc 0 T)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε_ball
      rw [Set.uIoc_of_le hT.le]
      have hγm : AEStronglyMeasurable γ (volume.restrict (Set.Ioc 0 T)) :=
        (hγ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hσ'_cont : Continuous (σ' ε) := continuous_const.add (continuous_const.mul hφ'_cont)
      have hε : |ε| ≤ δ := (by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball : |ε| < δ).le
      have hinv_cont : Continuous (fun u => (σ' ε u)⁻¹) :=
        hσ'_cont.inv₀ fun u => by linarith [(hσ'_bounds ε hε u).1]
      have hvel_m : AEStronglyMeasurable (fun u => (σ' ε u)⁻¹ • ω u)
          (volume.restrict (Set.Ioc 0 T)) :=
        hinv_cont.aestronglyMeasurable.smul hω_int.aestronglyMeasurable
      exact hσ'_cont.aestronglyMeasurable.mul
        (hL.continuous_L.comp_aestronglyMeasurable (hγm.prodMk hvel_m))
    have hF0_int : IntervalIntegrable (F 0) volume 0 T := by
      have heq : F 0 = fun u => L (γ u) (ω u) := by funext u; simp [F, σ']
      rw [heq]
      exact intervalIntegrable_lag_path hL hT.le hω x₀
    have hF'0_eq : F' 0 = fun u => -(Efn u * deriv φ u) := by
      funext u; simp [F', Efn, σ']; ring
    have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc 0 T)) := by
      rw [Set.uIoc_of_le hT.le, hF'0_eq]
      exact (hEfn_asm.mul hφ'_cont.aestronglyMeasurable).neg
    have hbound_int : IntervalIntegrable bound volume 0 T :=
      ((intervalIntegrable_sq hT.le hω).add intervalIntegrable_const).const_mul B
    have hderiv_J := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hF_meas hF0_int hF'0_meas
      (Eventually.of_forall fun u hu ε hε => hF'_bound u (by rwa [Set.uIoc_of_le hT.le] at hu) ε hε)
      hbound_int
      (Eventually.of_forall fun u hu ε hε =>
        hF_diff u (by rwa [Set.uIoc_of_le hT.le] at hu) ε hε)).2
    have hmin_J : IsLocalMin J 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
      exact hJ_ge ε (by simpa [Metric.mem_ball, Real.dist_eq] using hε : |ε| < δ).le
    have h0 : ∫ u in (0 : ℝ)..T, F' 0 u = 0 := hderiv_J.deriv.symm.trans hmin_J.deriv_eq_zero
    rw [hF'0_eq, intervalIntegral.integral_neg] at h0
    linarith
  have hEfn_loc : LocallyIntegrableOn Efn (Set.Ioo 0 T) volume :=
    (hEfn_int.mono_set Set.Ioo_subset_Ioc_self).locallyIntegrableOn
  obtain ⟨E₀, hE₀⟩ := AnalysisBase.Sobolev.interval_weak_derivative_zero_constant hT hEfn_loc hweak
  refine ⟨E₀, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hE₀
  exact hE₀

private lemma ae_norm_le_of_isActionMinimizer {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLiftMinimizer L T x₀ ω) :
    ∃ Mω : ℝ, 0 ≤ Mω ∧ ∀ᵐ u ∂volume.restrict (Set.Ioc 0 T), ‖ω u‖ ≤ Mω := by
  obtain ⟨E₀, hE₀⟩ := inner_variation_energy_const hL hT hmin
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  refine ⟨Real.sqrt (2 * (max E₀ 0 + K) / θ), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hE₀] with u hu
  have hlow := hL.taylor_lower (path x₀ 0 ω u) (ω u) (-(ω u))
  simp only [add_neg_cancel, norm_neg] at hlow
  have hfd : fderiv ℝ (L (path x₀ 0 ω u)) (ω u) (-(ω u)) =
      -inner ℝ (DvL L (path x₀ 0 ω u) (ω u)) (ω u) := by
    unfold DvL; rw [inner_gradient_left, map_neg]
  rw [hfd] at hlow
  have hL0 : L (path x₀ 0 ω u) 0 ≤ K := by simpa using (hK (path x₀ 0 ω u) 0).2
  have hsq : ‖ω u‖ ^ 2 ≤ 2 * (max E₀ 0 + K) / θ := by
    rw [le_div_iff₀ hθ]
    have hE : E₀ ≤ max E₀ 0 := le_max_left E₀ 0
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-! ### Outer variation + du Bois–Reymond → continuous momentum -/

private lemma outer_variation_isLocalMin {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLiftMinimizer L T x₀ ω)
    (e : EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Set.Ioo 0 T) :
    IsLocalMin (fun ε => ∫ u in (0 : ℝ)..T,
      L (path x₀ 0 ω u + (ε * φ u) • e) (ω u + (ε * deriv φ u) • e)) 0 := by
  have hω := hmin.1
  have hω_int : IntegrableOn ω (Set.Ioc 0 T) volume := admissible_integrableOn (by norm_num) hω
  have hφ'_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
  obtain ⟨Mφ1, hMφ1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hφ'_cont.continuousOn
  have hφ_0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsupp h).1.ne' rfl
  have hφ_T : φ T = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsupp h).2.ne rfl
  refine Eventually.of_forall fun ε => ?_
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun u => (ε * deriv φ u) • e
  have hcont_ψ : Continuous ψ := (continuous_const.mul hφ'_cont).smul continuous_const
  have hψ_memLp : MemLp ψ (ENNReal.ofReal 2) (volume.restrict (Set.Ioc 0 T)) :=
    MemLp.of_bound hcont_ψ.aestronglyMeasurable (|ε| * Mφ1 * ‖e‖)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
        dsimp only [ψ]
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have h1 : |deriv φ u| ≤ Mφ1 := by
          simpa [Real.norm_eq_abs] using hMφ1 u ⟨hu.1.le, hu.2⟩
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg ε)) (norm_nonneg e))
  let ωε : ℝ → EuclideanSpace ℝ (Fin n) := fun u => ω u + ψ u
  have hωε_adm : Admissible 2 T 0 ωε := MemLp.add hω hψ_memLp
  have hpath_ε : ∀ u ∈ Set.Icc (0 : ℝ) T,
      path x₀ 0 ωε u = path x₀ 0 ω u + (ε * φ u) • e := fun u hu => by
    unfold path ωε
    have h1 : IntervalIntegrable ψ volume 0 u := hcont_ψ.intervalIntegrable 0 u
    have h2 : IntervalIntegrable ω volume 0 u :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hω_int).mono_set
        (by rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc le_rfl hu.2)
    rw [intervalIntegral.integral_add h2 h1]
    have hftc : ∫ s in (0 : ℝ)..u, ψ s = (ε * φ u) • e := by
      dsimp only [ψ]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hφ.differentiable one_ne_zero s).hasDerivAt)
          (hφ'_cont.intervalIntegrable 0 u), hφ_0, sub_zero]
    rw [hftc]; abel
  have hend_ε : path x₀ 0 ωε T = path x₀ 0 ω T := by
    rw [hpath_ε T ⟨hT.le, le_rfl⟩, hφ_T]; simp
  have hle := hmin.2 ωε hωε_adm hend_ε
  unfold lagAction at hle
  have heq0 : (∫ u in (0 : ℝ)..T,
      L (path x₀ 0 ω u + (0 * φ u) • e) (ω u + (0 * deriv φ u) • e)) =
      ∫ u in (0 : ℝ)..T, L (path x₀ 0 ω u) (ω u) :=
    intervalIntegral.integral_congr fun u _ => by simp
  have heqε : (∫ u in (0 : ℝ)..T,
      L (path x₀ 0 ω u + (ε * φ u) • e) (ω u + (ε * deriv φ u) • e)) =
      ∫ u in (0 : ℝ)..T, L (path x₀ 0 ωε u) (ωε u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le hT.le] at hu
      simp [hpath_ε u hu, ωε, ψ]
  linarith

private lemma outer_variation_weak {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLiftMinimizer L T x₀ ω)
    {Mω Mγ : ℝ} (hMω_nn : 0 ≤ Mω) (hMγ_nn : 0 ≤ Mγ)
    (hω_bdd : ∀ᵐ u ∂volume.restrict (Set.Ioc 0 T), ‖ω u‖ ≤ Mω)
    (hMγ : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖path x₀ 0 ω u‖ ≤ Mγ)
    (e : EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (_hcs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Set.Ioo 0 T) :
    ∫ u in Set.Ioc 0 T,
      (φ u * inner ℝ (DxL L (path x₀ 0 ω u) (ω u)) e +
        deriv φ u * inner ℝ (DvL L (path x₀ 0 ω u) (ω u)) e) = 0 := by
  let γ := path x₀ 0 ω
  have hs := isSmooth_of_periodicTonelli hL
  have hω := hmin.1
  have hω_int : IntegrableOn ω (Set.Ioc 0 T) volume := admissible_integrableOn (by norm_num) hω
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_path_Icc (by norm_num) hT.le hω x₀
  have hγm : AEStronglyMeasurable γ (volume.restrict (Set.Ioc 0 T)) :=
    (hγ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hDx_asm : AEStronglyMeasurable (fun u => DxL L (γ u) (ω u))
      (volume.restrict (Set.Ioc 0 T)) :=
    hs.continuous_DxL.comp_aestronglyMeasurable (hγm.prodMk hω_int.aestronglyMeasurable)
  have hDv_asm : AEStronglyMeasurable (fun u => DvL L (γ u) (ω u))
      (volume.restrict (Set.Ioc 0 T)) :=
    hs.continuous_DvL.comp_aestronglyMeasurable (hγm.prodMk hω_int.aestronglyMeasurable)
  have hφ'_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ).2
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨Mφ1, hMφ1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hφ'_cont.continuousOn
  have hMφ0_nn : 0 ≤ Mφ0 := (norm_nonneg _).trans (hMφ0 0 ⟨le_rfl, hT.le⟩)
  have hMφ1_nn : 0 ≤ Mφ1 := (norm_nonneg _).trans (hMφ1 0 ⟨le_rfl, hT.le⟩)
  have hφ_0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsupp h).1.ne' rfl
  have hφ_T : φ T = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsupp h).2.ne rfl
  let F : ℝ → ℝ → ℝ := fun ε u => L (γ u + (ε * φ u) • e) (ω u + (ε * deriv φ u) • e)
  let F' : ℝ → ℝ → ℝ := fun ε u =>
    φ u * inner ℝ (DxL L (γ u + (ε * φ u) • e) (ω u + (ε * deriv φ u) • e)) e +
    deriv φ u * inner ℝ (DvL L (γ u + (ε * φ u) • e) (ω u + (ε * deriv φ u) • e)) e
  let Rx : ℝ := Mγ + Mφ0 * ‖e‖
  let Rv : ℝ := Mω + Mφ1 * ‖e‖
  have hbox_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rx ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rv) :=
    (isCompact_closedBall 0 Rx).prod (isCompact_closedBall 0 Rv)
  obtain ⟨Cx, hCx⟩ := hbox_comp.exists_bound_of_continuousOn hs.continuous_DxL.continuousOn
  obtain ⟨Cv, hCv⟩ := hbox_comp.exists_bound_of_continuousOn hs.continuous_DvL.continuousOn
  have hCx_nn : 0 ≤ Cx := (norm_nonneg _).trans
    (hCx (0, 0) ⟨Metric.mem_closedBall_self (by positivity),
      Metric.mem_closedBall_self (by positivity)⟩)
  have hCv_nn : 0 ≤ Cv := (norm_nonneg _).trans
    (hCv (0, 0) ⟨Metric.mem_closedBall_self (by positivity),
      Metric.mem_closedBall_self (by positivity)⟩)
  have hF_diff : ∀ u, ∀ ε, HasDerivAt (fun a => F a u) (F' ε u) ε := by
    intro u ε
    have hd1 : HasDerivAt (fun a => γ u + (a * φ u) • e) (φ u • e) ε := by
      have h := ((hasDerivAt_id ε).mul_const (φ u)).smul_const e |>.const_add (γ u)
      simpa using h
    have hd2 : HasDerivAt (fun a => ω u + (a * deriv φ u) • e) (deriv φ u • e) ε := by
      have h := ((hasDerivAt_id ε).mul_const (deriv φ u)).smul_const e |>.const_add (ω u)
      simpa using h
    have hcomp := (hs.hasFDerivAt_uncurry
      (γ u + (ε * φ u) • e, ω u + (ε * deriv φ u) • e)).comp_hasDerivAt ε (hd1.prodMk hd2)
    refine hcomp.congr_deriv ?_
    rw [hs.fderiv_uncurry_apply, inner_smul_right, inner_smul_right]
  have hF'_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 T → ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖F' ε u‖ ≤ Mφ0 * Cx * ‖e‖ + Mφ1 * Cv * ‖e‖ := by
    have hae : ∀ᵐ u ∂volume, u ∈ Set.Ioc 0 T → ‖ω u‖ ≤ Mω :=
      (ae_restrict_iff' measurableSet_Ioc).mp hω_bdd
    filter_upwards [hae] with u hu_ω hu ε hε
    rw [Set.uIoc_of_le hT.le] at hu
    have hε1 : |ε| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hε : |ε| < 1).le
    have hφ0_u : |φ u| ≤ Mφ0 := by simpa [Real.norm_eq_abs] using hMφ0 u ⟨hu.1.le, hu.2⟩
    have hφ1_u : |deriv φ u| ≤ Mφ1 := by simpa [Real.norm_eq_abs] using hMφ1 u ⟨hu.1.le, hu.2⟩
    have hmem : (γ u + (ε * φ u) • e, ω u + (ε * deriv φ u) • e) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rx ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rv := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := norm_add_le (γ u) ((ε * φ u) • e)
        rw [norm_smul, Real.norm_eq_abs, abs_mul] at h1
        have h2 : |ε| * |φ u| ≤ Mφ0 := by nlinarith [abs_nonneg ε, abs_nonneg (φ u)]
        have h3 := hMγ u ⟨hu.1.le, hu.2⟩
        dsimp [Rx]; nlinarith [norm_nonneg e]
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := norm_add_le (ω u) ((ε * deriv φ u) • e)
        rw [norm_smul, Real.norm_eq_abs, abs_mul] at h1
        have h2 : |ε| * |deriv φ u| ≤ Mφ1 := by nlinarith [abs_nonneg ε, abs_nonneg (deriv φ u)]
        have h3 := hu_ω hu
        dsimp [Rv]; nlinarith [norm_nonneg e]
    rw [Real.norm_eq_abs]
    dsimp only [F']
    have h1 : |φ u * inner ℝ (DxL L (γ u + (ε * φ u) • e) (ω u + (ε * deriv φ u) • e)) e| ≤
        Mφ0 * Cx * ‖e‖ := by
      rw [abs_mul]
      have hcs := (abs_real_inner_le_norm _ e).trans
        (mul_le_mul_of_nonneg_right (hCx _ hmem) (norm_nonneg e))
      calc |φ u| * |inner ℝ _ e| ≤ Mφ0 * (Cx * ‖e‖) :=
            mul_le_mul hφ0_u hcs (abs_nonneg _) hMφ0_nn
        _ = Mφ0 * Cx * ‖e‖ := by ring
    have h2 : |deriv φ u * inner ℝ (DvL L (γ u + (ε * φ u) • e) (ω u + (ε * deriv φ u) • e)) e| ≤
        Mφ1 * Cv * ‖e‖ := by
      rw [abs_mul]
      have hcs := (abs_real_inner_le_norm _ e).trans
        (mul_le_mul_of_nonneg_right (hCv _ hmem) (norm_nonneg e))
      calc |deriv φ u| * |inner ℝ _ e| ≤ Mφ1 * (Cv * ‖e‖) :=
            mul_le_mul hφ1_u hcs (abs_nonneg _) hMφ1_nn
        _ = Mφ1 * Cv * ‖e‖ := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.uIoc 0 T)) :=
    Eventually.of_forall fun ε => by
      rw [Set.uIoc_of_le hT.le]
      have h1 : AEStronglyMeasurable (fun u => γ u + (ε * φ u) • e)
          (volume.restrict (Set.Ioc 0 T)) :=
        hγm.add ((continuous_const.mul hφ.continuous).smul continuous_const).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun u => ω u + (ε * deriv φ u) • e)
          (volume.restrict (Set.Ioc 0 T)) :=
        hω_int.aestronglyMeasurable.add
          ((continuous_const.mul hφ'_cont).smul continuous_const).aestronglyMeasurable
      exact hL.continuous_L.comp_aestronglyMeasurable (h1.prodMk h2)
  have hF0_int : IntervalIntegrable (F 0) volume 0 T := by
    have : F 0 = fun u => L (γ u) (ω u) := by funext u; simp [F]
    rw [this]; exact intervalIntegrable_lag_path hL hT.le hω x₀
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT.le]
    have : F' 0 = fun u => φ u * inner ℝ (DxL L (γ u) (ω u)) e +
        deriv φ u * inner ℝ (DvL L (γ u) (ω u)) e := by funext u; simp [F']
    rw [this]
    exact (hφ.continuous.aestronglyMeasurable.mul (hDx_asm.inner aestronglyMeasurable_const)).add
      (hφ'_cont.aestronglyMeasurable.mul (hDv_asm.inner aestronglyMeasurable_const))
  have hderiv_J := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos) hF_meas hF0_int hF'0_meas hF'_bound
    intervalIntegrable_const
    (Eventually.of_forall fun u _ ε _ => hF_diff u ε)).2
  have hmin_J : IsLocalMin (fun ε => ∫ u in (0 : ℝ)..T, F ε u) 0 :=
    outer_variation_isLocalMin hT hmin e φ hφ hsupp
  have h0 := hderiv_J.deriv.symm.trans hmin_J.deriv_eq_zero
  rw [intervalIntegral.integral_of_le hT.le] at h0
  dsimp only [F'] at h0
  simpa only [zero_mul, zero_smul, add_zero] using h0

private lemma momentum_exists_fixedEndpoints {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLiftMinimizer L T x₀ ω) :
    ∃ P : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn P (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T,
        P t = P (T / 2) + ∫ u in (T / 2)..t, DxL L (path x₀ 0 ω u) (ω u)) ∧
      (∀ᵐ u ∂volume.restrict (Set.Ioc 0 T), DvL L (path x₀ 0 ω u) (ω u) = P u) := by
  let γ := path x₀ 0 ω
  have hs := isSmooth_of_periodicTonelli hL
  have hω := hmin.1
  have hω_int : IntegrableOn ω (Set.Ioc 0 T) volume := admissible_integrableOn (by norm_num) hω
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_path_Icc (by norm_num) hT.le hω x₀
  obtain ⟨Mω, hMω_nn, hω_bdd⟩ := ae_norm_le_of_isActionMinimizer hL hT hmin
  obtain ⟨Mγ, hMγ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hγ_cont
  have hMγ_nn : 0 ≤ Mγ := (norm_nonneg _).trans (hMγ 0 ⟨le_rfl, hT.le⟩)
  -- Integrability of DxL(γ, ω) and DvL(γ, ω) on (0, T] from essential boundedness of ω
  have hγm : AEStronglyMeasurable γ (volume.restrict (Set.Ioc 0 T)) :=
    (hγ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hDx_asm : AEStronglyMeasurable (fun u => DxL L (γ u) (ω u))
      (volume.restrict (Set.Ioc 0 T)) :=
    hs.continuous_DxL.comp_aestronglyMeasurable (hγm.prodMk hω_int.aestronglyMeasurable)
  have hDv_asm : AEStronglyMeasurable (fun u => DvL L (γ u) (ω u))
      (volume.restrict (Set.Ioc 0 T)) :=
    hs.continuous_DvL.comp_aestronglyMeasurable (hγm.prodMk hω_int.aestronglyMeasurable)
  have hK0_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Mγ ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Mω) :=
    (isCompact_closedBall 0 Mγ).prod (isCompact_closedBall 0 Mω)
  obtain ⟨BDx, hBDx⟩ := hK0_comp.exists_bound_of_continuousOn hs.continuous_DxL.continuousOn
  obtain ⟨BDv, hBDv⟩ := hK0_comp.exists_bound_of_continuousOn hs.continuous_DvL.continuousOn
  have hDx_int : IntegrableOn (fun u => DxL L (γ u) (ω u)) (Set.Ioc 0 T) volume := by
    refine (integrableOn_const (C := BDx) (by simp)).mono' hDx_asm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hω_bdd] with u hu hωu
    exact hBDx (γ u, ω u)
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hMγ u ⟨hu.1.le, hu.2⟩,
       by simpa [Metric.mem_closedBall, dist_zero_right] using hωu⟩
  have hDv_int : IntegrableOn (fun u => DvL L (γ u) (ω u)) (Set.Ioc 0 T) volume := by
    refine (integrableOn_const (C := BDv) (by simp)).mono' hDv_asm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hω_bdd] with u hu hωu
    exact hBDv (γ u, ω u)
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hMγ u ⟨hu.1.le, hu.2⟩,
       by simpa [Metric.mem_closedBall, dist_zero_right] using hωu⟩
  have hEL := outer_variation_weak hL hT hmin hMω_nn hMγ_nn hω_bdd hMγ
  -- Apply scalar_du_bois_reymond coordinatewise
  have hcoord : ∀ i : Fin n, ∃ ci : ℝ, ∀ᵐ u ∂volume.restrict (Set.Ioc 0 T),
      (DvL L (γ u) (ω u)) i - ∫ y in (T / 2)..u, (DxL L (γ y) (ω y)) i = ci := by
    intro i
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hi_apply : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ v ei = v i := fun v => by
      simp [ei, PiLp.inner_apply]
    have hi_apply' : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ ei v = v i := fun v => by
      rw [real_inner_comm]; exact hi_apply v
    have ha_int : IntegrableOn (fun u => (DxL L (γ u) (ω u)) i) (Set.Ioc 0 T) volume := by
      have : (fun u => (DxL L (γ u) (ω u)) i) = fun u => inner ℝ ei (DxL L (γ u) (ω u)) :=
        funext fun u => (hi_apply' _).symm
      rw [this]; exact (innerSL ℝ ei).integrable_comp hDx_int
    have hb_int : IntegrableOn (fun u => (DvL L (γ u) (ω u)) i) (Set.Ioc 0 T) volume := by
      have : (fun u => (DvL L (γ u) (ω u)) i) = fun u => inner ℝ ei (DvL L (γ u) (ω u)) :=
        funext fun u => (hi_apply' _).symm
      rw [this]; exact (innerSL ℝ ei).integrable_comp hDv_int
    have hEL_i : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
        ∫ u in Set.Ioc 0 T,
          (φ u * (DxL L (γ u) (ω u)) i + deriv φ u * (DvL L (γ u) (ω u)) i) = 0 := by
      intro φ hφ hcs hsupp
      simpa only [hi_apply] using hEL ei φ hφ hcs hsupp
    simpa only [zero_add] using scalar_du_bois_reymond hT ha_int hb_int hEL_i
  choose cvec hcvec using hcoord
  let P₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 cvec
  let P : ℝ → EuclideanSpace ℝ (Fin n) := fun t => P₀ + ∫ u in (T / 2)..t, DxL L (γ u) (ω u)
  have hDx_ii : IntervalIntegrable (fun u => DxL L (γ u) (ω u)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hDx_int
  have hP_cont : ContinuousOn P (Set.Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (a := T / 2) (b₁ := 0) (b₂ := T)
      hDx_ii (by rw [Set.uIcc_of_le hT.le]; exact ⟨by linarith, by linarith⟩)
    rw [Set.uIcc_of_le hT.le] at h1
    exact continuousOn_const.add h1
  have hP_mid : P (T / 2) = P₀ := by simp [P]
  refine ⟨P, hP_cont, fun t _ => by rw [hP_mid], ?_⟩
  have hae_all : ∀ᵐ u ∂volume.restrict (Set.Ioc 0 T),
      ∀ i : Fin n, (DvL L (γ u) (ω u)) i - ∫ y in (T / 2)..u, (DxL L (γ y) (ω y)) i = cvec i :=
    ae_all_iff.mpr hcvec
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_all] with u hu hi
  ext i
  have hproj : (∫ y in (T / 2)..u, DxL L (γ y) (ω y)) i =
      ∫ y in (T / 2)..u, (DxL L (γ y) (ω y)) i := by
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hii_sub : IntervalIntegrable (fun y => DxL L (γ y) (ω y)) volume (T / 2) u :=
      hDx_ii.mono_set (by
        rw [Set.uIcc_of_le hT.le]
        exact Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hu.1.le, hu.2⟩)
    have h1 := (innerSL ℝ ei).intervalIntegral_comp_comm hii_sub
    simpa [ei, PiLp.inner_apply] using h1.symm
  have hPi : P u i = cvec i + ∫ y in (T / 2)..u, (DxL L (γ y) (ω y)) i := by
    simp only [P, P₀, PiLp.add_apply, hproj]
  linarith [hi i]

/-! ### Item 2: Theorem D.6 (`C²` regularity, Euler–Lagrange, Hamilton's ODE, energy) -/

private lemma hasDerivWithinAt_primitive_Icc {n : ℕ} {T a : ℝ} (hT : 0 < T) (ha : a ∈ Set.Icc 0 T)
    {G : ℝ → EuclideanSpace ℝ (Fin n)} (hG : ContinuousOn G (Set.Icc 0 T))
    (C₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s => C₀ + ∫ u in a..s, G u) (G t) (Set.Icc 0 T) t := by
  have hii : IntervalIntegrable G volume a t :=
    (hG.mono (Set.uIcc_subset_Icc ha ht)).intervalIntegrable
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := Icc_mem_nhdsGE hT
    have hmemI : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ioi (0 : ℝ)] 0 :=
      nhdsWithin_mono _ Set.Ioi_subset_Ici_self hmem
    have hmeas : StronglyMeasurableAtFilter G (𝓝[Set.Ioi (0 : ℝ)] 0) volume :=
      (hG.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 0).filter_mono
        (nhdsWithin_le_of_mem hmemI)
    have hcont : ContinuousWithinAt G (Set.Ioi (0 : ℝ)) 0 :=
      ((hG 0 ht).mono_of_mem_nhdsWithin hmem).mono Set.Ioi_subset_Ici_self
    have h1 := (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0) (t := Set.Ioi 0)
      hii hmeas hcont).const_add C₀
    exact h1.mono Set.Icc_subset_Ici_self
  · rcases ht.2.eq_or_lt with htT_eq | htT
    · subst htT_eq
      -- Substitute r = t - s so s ∈ Iic t ↔ r ∈ Ici 0
      let Grev : ℝ → EuclideanSpace ℝ (Fin n) := fun r => G (t - r)
      have hGrev_cont : ContinuousOn Grev (Set.Icc 0 t) :=
        hG.comp (continuous_const.sub continuous_id).continuousOn
          (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      have hmem : Set.Icc (0 : ℝ) t ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := Icc_mem_nhdsGE hT
      have hmemI : Set.Icc (0 : ℝ) t ∈ 𝓝[Set.Ioi (0 : ℝ)] 0 :=
        nhdsWithin_mono _ Set.Ioi_subset_Ici_self hmem
      have hmeas : StronglyMeasurableAtFilter Grev (𝓝[Set.Ioi (0 : ℝ)] 0) volume :=
        (hGrev_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 0).filter_mono
          (nhdsWithin_le_of_mem hmemI)
      have hcont : ContinuousWithinAt Grev (Set.Ioi (0 : ℝ)) 0 :=
        ((hGrev_cont 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin hmem).mono Set.Ioi_subset_Ici_self
      have hrev_hd : HasDerivWithinAt (fun r => ∫ v in (0 : ℝ)..r, Grev v) (G t)
          (Set.Ici (0 : ℝ)) 0 := by
        simpa only [Grev, sub_zero] using
          intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0) (t := Set.Ioi 0)
            IntervalIntegrable.refl hmeas hcont
      have hsub_hd : HasDerivWithinAt (fun s => t - s) (-1 : ℝ) (Set.Icc (0 : ℝ) t) t :=
        (((hasDerivAt_const t t).sub (hasDerivAt_id' t)).congr_deriv (by ring)).hasDerivWithinAt
      have hrev_hd' : HasDerivWithinAt (fun r => ∫ v in (0 : ℝ)..r, Grev v) (G t)
          (Set.Ici (0 : ℝ)) (t - t) := by
        simpa only [sub_self] using hrev_hd
      have hcomp := (HasDerivWithinAt.scomp t hrev_hd' hsub_hd
        (fun s hs => Set.mem_Ici.mpr (sub_nonneg.mpr hs.2))).neg
      have hcomp' : HasDerivWithinAt
          (fun s => (C₀ + ∫ u in a..t, G u) - ∫ v in (0 : ℝ)..(t - s), Grev v)
          (G t) (Set.Icc (0 : ℝ) t) t := by
        have h1 : HasDerivWithinAt
            (fun s => (C₀ + ∫ u in a..t, G u) + -∫ v in (0 : ℝ)..(t - s), Grev v)
            (G t) (Set.Icc (0 : ℝ) t) t := by
          simpa only [Function.comp_apply, Pi.neg_apply, neg_smul, one_smul, neg_neg] using
            hcomp.const_add (C₀ + ∫ u in a..t, G u)
        exact h1.congr (fun s _ => (sub_eq_add_neg _ _).symm) (sub_eq_add_neg _ _).symm
      refine hcomp'.congr (fun s hs => ?_) (by simp)
      have hi1 : IntervalIntegrable G volume a s :=
        (hG.mono (Set.uIcc_subset_Icc ha hs)).intervalIntegrable
      have hi2 : IntervalIntegrable G volume s t :=
        (hG.mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hrev_eq : ∫ v in (0 : ℝ)..(t - s), Grev v = ∫ u in s..t, G u := by
        simp [Grev]
      rw [hrev_eq, ← hadd]
      abel
    · have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht0 htT
      have hmeas : StronglyMeasurableAtFilter G (𝓝 t) volume := by
        have h : StronglyMeasurableAtFilter G (𝓝[Set.Icc 0 T] t) volume :=
          hG.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
        rwa [nhdsWithin_eq_nhds.mpr hmem] at h
      have hcont : ContinuousAt G t := (hG t ht).continuousAt hmem
      exact ((intervalIntegral.integral_hasDerivAt_right hii hmeas hcont).const_add
        C₀).hasDerivWithinAt

private lemma contDiffOn_one_of_hasDerivWithinAt {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (g t) (Set.Icc 0 T) t) :
    ContDiffOn ℝ 1 f (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T, derivWithin f (Set.Icc 0 T) t = g t := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hderiv_eq : ∀ t ∈ Set.Icc 0 T, derivWithin f (Set.Icc 0 T) t = g t := fun t ht =>
    (hd t ht).derivWithin (huniq t ht)
  refine ⟨?_, hderiv_eq⟩
  rw [contDiffOn_one_iff_derivWithin huniq]
  exact ⟨fun t ht => (hd t ht).differentiableWithinAt, hg.congr hderiv_eq⟩

/-- **Theorem D.6** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: regularity of minimizing paths`, `appendix-minimizers.tex`, lines 210–241; also
`chapter-weakkam.tex`, lines 121–142):
under `IsPeriodicTonelli L θ`, for `T > 0` and any action minimizer `ω` (Definition 7.1),
the path `γ = path x₀ 0 ω` is `C²` on `[0, T]`, `ω = γ'` a.e. on `(0, T]`, the momentum
`P(t) = DvL L (γ t) (γ' t)` is `C¹` on `[0, T]`, `(γ, P)` satisfies the Euler–Lagrange equation
and Hamilton's system at every `t ∈ [0, T]`, and the energy `t ↦ H(γ t, P t)` is constant on
`[0, T]`. -/
theorem minimizer_regularity {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hmin : IsActionMinimizer L T x₀ ω) :
    let γ := path x₀ 0 ω
    let H := hamOfTonelli L
    ∃ P : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 2 γ (Set.Icc 0 T) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc 0 T),
        ω t = derivWithin γ (Set.Icc 0 T) t) ∧
      ContDiffOn ℝ 1 P (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, P t = DvL L (γ t) (derivWithin γ (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin P (Set.Icc 0 T) t = DxL L (γ t) (derivWithin γ (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin γ (Set.Icc 0 T) t = DvL H (γ t) (P t) ∧
        derivWithin P (Set.Icc 0 T) t = -DxL H (γ t) (P t)) ∧
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, H (γ t₁) (P t₁) = H (γ t₂) (P t₂)) := by
  intro γ H
  replace hmin := isLiftMinimizer_of_isActionMinimizer hL hmin
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hω := hmin.1
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_path_Icc (by norm_num) hT.le hω x₀
  obtain ⟨P, hP_cont, hP_int, hP_ae⟩ := momentum_exists_fixedEndpoints hL hT hmin
  -- Continuous velocity vCont(t) = velOfMom L (γ t) (P t) agrees with ω a.e. on (0, T]
  let vCont : ℝ → EuclideanSpace ℝ (Fin n) := fun t => velOfMom L (γ t) (P t)
  have hv_cd : ContDiff ℝ 1 (Function.uncurry (velOfMom L)) := contDiff_velOfMom hL
  have hvCont_cont : ContinuousOn vCont (Set.Icc 0 T) :=
    hv_cd.continuous.comp_continuousOn (hγ_cont.prodMk hP_cont)
  have hω_eq_vCont : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), ω t = vCont t := by
    filter_upwards [hP_ae] with t ht
    dsimp only [vCont]
    rw [← ht, velOfMom_DvL hL]
  -- γ(t) = x₀ + ∫₀ᵗ vCont(u) du on [0, T], so γ ∈ C¹([0, T]) with γ' = vCont
  have hγ_eq_prim : ∀ t ∈ Set.Icc 0 T, γ t = x₀ + ∫ u in (0 : ℝ)..t, vCont u := by
    intro t ht
    unfold γ path
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_ae measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hω_eq_vCont))
  have hγ_hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (vCont t) (Set.Icc 0 T) t := fun t ht =>
    (hasDerivWithinAt_primitive_Icc hT ⟨le_rfl, hT.le⟩ hvCont_cont x₀ t ht).congr
      hγ_eq_prim (hγ_eq_prim t ht)
  obtain ⟨hγ_c1, hγ_deriv⟩ := contDiffOn_one_of_hasDerivWithinAt hT hvCont_cont hγ_hd
  -- P(t) = P(T/2) + ∫_{T/2}^t DxL(γ u, vCont u) du, so P ∈ C¹([0, T]) with P' = DxL(γ, γ')
  have hP_eq_prim : ∀ t ∈ Set.Icc 0 T,
      P t = P (T / 2) + ∫ u in (T / 2)..t, DxL L (γ u) (vCont u) := by
    intro t ht
    rw [hP_int t ht]
    congr 1
    have hsub : Set.uIoc (T / 2) t ⊆ Set.Ioc 0 T := by
      rcases le_total (T / 2) t with hle | hle
      · rw [Set.uIoc_of_le hle]; exact Set.Ioc_subset_Ioc (by linarith) ht.2
      · rw [Set.uIoc_of_ge hle]; exact Set.Ioc_subset_Ioc ht.1 (by linarith)
    have hae_sub : ∀ᵐ u ∂volume, u ∈ Set.uIoc (T / 2) t →
        DxL L (γ u) (ω u) = DxL L (γ u) (vCont u) := by
      have := (ae_restrict_iff' measurableSet_Ioc).mp hω_eq_vCont
      filter_upwards [this] with u hu hu_mem
      rw [hu (hsub hu_mem)]
    exact intervalIntegral.integral_congr_ae hae_sub
  have hDx_cont : ContinuousOn (fun u => DxL L (γ u) (vCont u)) (Set.Icc 0 T) :=
    (contDiff_DxL_of_periodicTonelli hL).continuous.comp_continuousOn (hγ_cont.prodMk hvCont_cont)
  have hP_hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt P (DxL L (γ t) (vCont t)) (Set.Icc 0 T) t :=
    fun t ht => (hasDerivWithinAt_primitive_Icc hT ⟨by linarith, by linarith⟩ hDx_cont
      (P (T / 2)) t ht).congr hP_eq_prim (hP_eq_prim t ht)
  obtain ⟨hP_c1, hP_deriv⟩ := contDiffOn_one_of_hasDerivWithinAt hT hDx_cont hP_hd
  -- Bootstrap: vCont = velOfMom L (γ, P) is C¹ on [0, T], hence γ ∈ C²([0, T])
  have hvCont_c1 : ContDiffOn ℝ 1 vCont (Set.Icc 0 T) :=
    hv_cd.comp_contDiffOn (hγ_c1.prodMk hP_c1)
  have hγ_c2 : ContDiffOn ℝ 2 γ (Set.Icc 0 T) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin huniq]
    exact ⟨fun t ht => (hγ_hd t ht).differentiableWithinAt,
      by simp, hvCont_c1.congr hγ_deriv⟩
  -- Momentum relation, Euler–Lagrange, and Hamilton's system
  have hP_mom : ∀ t ∈ Set.Icc 0 T, P t = DvL L (γ t) (derivWithin γ (Set.Icc 0 T) t) :=
    fun t ht => by rw [hγ_deriv t ht]; exact (DvL_velOfMom hL (γ t) (P t)).symm
  have hEL_eq : ∀ t ∈ Set.Icc 0 T,
      derivWithin P (Set.Icc 0 T) t = DxL L (γ t) (derivWithin γ (Set.Icc 0 T) t) :=
    fun t ht => by rw [hγ_deriv t ht, hP_deriv t ht]
  have hHam_sys : ∀ t ∈ Set.Icc 0 T,
      derivWithin γ (Set.Icc 0 T) t = DvL H (γ t) (P t) ∧
      derivWithin P (Set.Icc 0 T) t = -DxL H (γ t) (P t) := fun t ht => by
    refine ⟨?_, ?_⟩
    · rw [hγ_deriv t ht, DvL_hamOfTonelli hL]
    · rw [hP_deriv t ht, DxL_hamOfTonelli hL, neg_neg]
  -- Conservation of energy on [0, T]
  have hE_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s => H (γ s) (P s)) 0 (Set.Icc 0 T) t := by
    intro t ht
    have hcomp := (hasFDerivAt_hamOfTonelli hL (γ t) (P t)).comp_hasDerivWithinAt t
      ((hγ_hd t ht).prodMk (hP_hd t ht))
    refine hcomp.congr_deriv ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      inner_neg_left]
    change -inner ℝ (DxL L (γ t) (vCont t)) (vCont t) +
        inner ℝ (vCont t) (DxL L (γ t) (vCont t)) = 0
    rw [real_inner_comm (DxL L (γ t) (vCont t)) (vCont t)]
    ring
  have hE_const : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, H (γ t₁) (P t₁) = H (γ t₂) (P t₂) := by
    intro t₁ ht₁ t₂ ht₂
    exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hE_deriv t ht).differentiableWithinAt)
      (fun t ht => by
        have hd := (hE_deriv t ht).hasFDerivWithinAt.fderivWithin (huniq t ht)
        rw [hd]; ext; simp)
      ht₁ ht₂
  refine ⟨P, hγ_c2, ?_, hP_c1, hP_mom, hEL_eq, hHam_sys, hE_const⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hω_eq_vCont] with t ht hωt
  rw [hωt, hγ_deriv t ⟨ht.1.le, ht.2⟩]

/-- **Corollary of Theorem D.1 and Theorem D.6** (`appendix-minimizers.tex`, lines 50–53 and
210–241): the minimizer of the initial-cost problem returned by `exists_minimizer_initialCost`
is `C²` on `[0, T]` and solves the Euler–Lagrange equation, Hamilton's system, and conserves
energy. -/
theorem exists_minimizer_initialCost_regularity {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    (x₁ : EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n) → ℝ} {Kg : NNReal}
    (hg : LipschitzWith Kg g) (hgper : AnalysisBase.Domains.IsPeriodic g) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n))
      (P : ℝ → EuclideanSpace ℝ (Fin n)),
      Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (ω' : ℝ → EuclideanSpace ℝ (Fin n)),
        Admissible 2 T 0 ω' → path x 0 ω' T = x₁ →
          lagAction L T x₀ ω + g x₀ ≤ lagAction L T x ω' + g x) ∧
      ContDiffOn ℝ 2 (path x₀ 0 ω) (Set.Icc 0 T) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc 0 T),
        ω t = derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t) ∧
      ContDiffOn ℝ 1 P (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T,
        P t = DvL L (path x₀ 0 ω t) (derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin P (Set.Icc 0 T) t =
          DxL L (path x₀ 0 ω t) (derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t)) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t = DvL (hamOfTonelli L) (path x₀ 0 ω t) (P t) ∧
        derivWithin P (Set.Icc 0 T) t = -DxL (hamOfTonelli L) (path x₀ 0 ω t) (P t)) ∧
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        hamOfTonelli L (path x₀ 0 ω t₁) (P t₁) = hamOfTonelli L (path x₀ 0 ω t₂) (P t₂)) := by
  obtain ⟨x₀, ω, hω, hend, hopt⟩ := exists_minimizer_initialCost hL hT x₁ hg hgper
  have hmin := isActionMinimizer_of_initialCost hL hT hgper hω hend hopt
  obtain ⟨P, hreg⟩ := minimizer_regularity hL hT hmin
  exact ⟨x₀, ω, P, hω, hend, hopt, hreg⟩

/-! ### Item 3: Lemma 7.2 (Uniform speed bound for minimizers) -/

/-- **Lemma 7.2 with a bound on the displacement** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 111–145): under `IsPeriodicTonelli L θ`, for any
`T > 0` and `D ≥ 0`, there exists a constant `C > 0` depending only on `L`, `θ`, `T`, and `D` such
that every action minimizer `ω` on `[0, T]` with `‖path x₀ 0 ω T - x₀‖ ≤ D` has speed bounded by
`C` at every `t ∈ [0, T]`. The book's lemma assumes no bound on the displacement:
`minimizer_displacement_bound` bounds it for every minimizer, and `minimizer_speed_bound_torus`
(in `PDEBase.Control.MinimizerSpeedBoundTorus`) is the book's lemma. -/
theorem minimizer_speed_bound {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T D : ℝ} (hT : 0 < T) (_hD : 0 ≤ D) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)),
      IsActionMinimizer L T x₀ ω → ‖path x₀ 0 ω T - x₀‖ ≤ D →
        ∀ t ∈ Set.Icc 0 T, ‖derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t‖ ≤ C := by
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  let Savg : ℝ := (4 / θ) * (θ⁻¹ * (D / T) ^ 2 + 2 * K)
  let Emax : ℝ := (θ⁻¹ / 2) * Savg + K
  let C : ℝ := Real.sqrt (2 * (Emax + K) / θ) + 1
  refine ⟨C, by positivity, fun x₀ ω hmin hdist t ht => ?_⟩
  let γ := path x₀ 0 ω
  let γ' := derivWithin γ (Set.Icc 0 T)
  obtain ⟨P, hγ_c2, hω_ae, _, hP_mom, _, _, hE_const⟩ := minimizer_regularity hL hT hmin
  replace hmin := isLiftMinimizer_of_isActionMinimizer hL hmin
  -- Step 1: Bound ∫₀ᵀ ‖γ'(s)‖² ds by comparing with the straight line
  have hact_le : lagAction L T x₀ ω ≤ (θ⁻¹ * (D / T) ^ 2 + K) * T := by
    let x₁ := path x₀ 0 ω T
    have hstr := hmin.2 (straightVelocity T x₀ x₁) (straight_admissible hT x₀ x₁)
      (straight_endpoint hT x₀ x₁)
    have hval := value_le_straight hL (fun y v => (hK y v).2) hT x₀ x₁
    have hstr_le : lagAction L T x₀ (straightVelocity T x₀ x₁) ≤
        (θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 + K) * T := by
      have hωs := straight_admissible hT x₀ x₁
      have h := intervalIntegral.integral_mono_on hT.le
        (intervalIntegrable_lag_path hL hT.le hωs x₀)
        (intervalIntegrable_const (c := θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 + K)) fun s _ => by
          have h2 := (hK (path x₀ 0 (straightVelocity T x₀ x₁) s) (straightVelocity T x₀ x₁ s)).2
          have e : ‖straightVelocity T x₀ x₁ s‖ = ‖x₁ - x₀‖ / T := by
            simp only [straightVelocity, norm_smul, Real.norm_eq_abs,
              abs_of_pos (one_div_pos.mpr hT)]
            field_simp [ne_of_gt hT]
          rw [e] at h2; exact h2
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      unfold lagAction; linarith
    have hd_sq : (‖x₁ - x₀‖ / T) ^ 2 ≤ (D / T) ^ 2 := by
      gcongr
    have h1 : θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 ≤ θ⁻¹ * (D / T) ^ 2 := by gcongr
    nlinarith
  have hcoerc := coercive hL (fun y v => (hK y v).1) hT.le hmin.1 x₀
  have hint_eq : (∫ s in (0 : ℝ)..T, ‖γ' s‖ ^ 2) = ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hω_ae] with s hs hsmem
    rw [hs hsmem]
  have hint_le : ∫ s in (0 : ℝ)..T, ‖γ' s‖ ^ 2 ≤ Savg * T := by
    rw [hint_eq]
    have h1 : θ / 4 * ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 ≤ (θ⁻¹ * (D / T) ^ 2 + 2 * K) * T := by
      linarith
    have h2 : Savg * T = (4 / θ) * ((θ⁻¹ * (D / T) ^ 2 + 2 * K) * T) := by dsimp [Savg]; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / θ)
    have h4 : (4 / θ) * (θ / 4 * ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2) = ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 := by
      field_simp [ne_of_gt hθ]
    linarith
  -- Step 2: By continuity of ‖γ'‖² on [0, T], there exists t₀ ∈ [0, T] with ‖γ'(t₀)‖² ≤ Savg
  have hγ'_cont : ContinuousOn γ' (Set.Icc 0 T) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mp (hγ_c2.of_le (by norm_num))).2
  have hsq_cont : ContinuousOn (fun s => ‖γ' s‖ ^ 2) (Set.Icc 0 T) :=
    (hγ'_cont.norm).pow 2
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMinOn ⟨0, le_rfl, hT.le⟩ hsq_cont
  have ht₀_le : ‖γ' t₀‖ ^ 2 ≤ Savg := by
    have hlb : ‖γ' t₀‖ ^ 2 * T ≤ ∫ s in (0 : ℝ)..T, ‖γ' s‖ ^ 2 := by
      have h := intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
        (hsq_cont.intervalIntegrable_of_Icc (μ := volume) hT.le) fun s hs => ht₀_min hs
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      linarith
    nlinarith
  -- Step 3: Energy bounds at t₀ and t give ‖γ'(t)‖ ≤ C
  have hE_eq : ∀ s ∈ Set.Icc 0 T,
      hamOfTonelli L (γ s) (P s) = inner ℝ (DvL L (γ s) (γ' s)) (γ' s) - L (γ s) (γ' s) := by
    intro s hs
    unfold hamOfTonelli
    rw [hP_mom s hs, velOfMom_DvL hL]
  have hE_t₀ : hamOfTonelli L (γ t₀) (P t₀) ≤ Emax := by
    rw [hE_eq t₀ ht₀_mem]
    have hup := hL.taylor_upper (γ t₀) (γ' t₀) (-(γ' t₀))
    simp only [add_neg_cancel, norm_neg] at hup
    have hfd : fderiv ℝ (L (γ t₀)) (γ' t₀) (-(γ' t₀)) =
        -inner ℝ (DvL L (γ t₀) (γ' t₀)) (γ' t₀) := by
      unfold DvL; rw [inner_gradient_left, map_neg]
    rw [hfd] at hup
    have hL0 : -K ≤ L (γ t₀) 0 := by
      have h1 := (hK (γ t₀) 0).1
      simpa using h1
    dsimp [Emax]
    nlinarith [inv_pos.mpr hθ]
  have hE_t : θ / 2 * ‖γ' t‖ ^ 2 - K ≤ hamOfTonelli L (γ t) (P t) := by
    rw [hE_eq t ht]
    have hlow := hL.taylor_lower (γ t) (γ' t) (-(γ' t))
    simp only [add_neg_cancel, norm_neg] at hlow
    have hfd : fderiv ℝ (L (γ t)) (γ' t) (-(γ' t)) =
        -inner ℝ (DvL L (γ t) (γ' t)) (γ' t) := by
      unfold DvL; rw [inner_gradient_left, map_neg]
    rw [hfd] at hlow
    have hL0 : L (γ t) 0 ≤ K := by simpa using (hK (γ t) 0).2
    linarith
  have hsq_t : ‖γ' t‖ ^ 2 ≤ 2 * (Emax + K) / θ := by
    rw [le_div_iff₀ hθ]
    have hc := hE_const t ht t₀ ht₀_mem
    linarith
  have hle_sqrt : ‖γ' t‖ ≤ Real.sqrt (2 * (Emax + K) / θ) := Real.le_sqrt_of_sq_le hsq_t
  dsimp [C]
  linarith

end PDEBase.Control
