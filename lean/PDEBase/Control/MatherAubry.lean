/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MatherCalibration
import PDEBase.Control.AubryLagrangian
import PDEBase.HamiltonJacobi.AubrySet.Compact

/-!
# The projected Mather set is contained in the projected Aubry set (Theorem 7.45)

Helper file for `PDEBase.Control.MatherMeasures`: formalizes Theorem 7.45 (`thm: Mather subset
Aubry`, `chapter-weakkam.tex`, lines 1970–1976) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications*: `projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c` at `c = H̄(0)`.

## Proof outline (Poincaré recurrence repair of `TRAN-THM-7-45-ALPHA-LIMIT`)

Rather than taking an `α`-limit point of an orbit and checking membership of an arbitrary `α`-limit
point in `projectedMatherSet L`, we apply Poincaré recurrence directly on `(𝕋ⁿ × ℝⁿ, μ)` for each
Mather measure `μ` under the time-`1` flow map `Φ₁`:
1. Since `μ` is `Φ₁`-invariant and finite, `Φ₁` is conservative, so `μ`-almost every `q` is
   Poincaré-recurrent (`∀ U ∈ 𝓝 q, ∃ᶠ m in atTop, Φ₁^[m] q ∈ U`). Because `𝕋ⁿ × ℝⁿ` is
   second-countable, `μ`-a.e. point also lies in `spt μ`, so the recurrent points in `spt μ` are
   dense in `spt μ`.
2. For any recurrent point `q ∈ spt μ`, `(y, v) := torusPhaseLift n q` lies in `matherSet L`, so
   its forward Euler–Lagrange orbit `γ` is calibrated by a continuous periodic cell solution `u`.
   Recurrence yields `m ≥ 2` with `[γ m]` arbitrarily close to `[y]` in `𝕋ⁿ`. Translating `γ` by
   an integer vector gives a curve from `y + (-k)` to `y' ∈ B(y, τ)` of action `u y' - u y ≤ Ku τ`,
   and closing it with a straight segment of duration `τ` gives a loop at `y` of duration
   `m + τ > 1`
   and action `< ε`. Combined with calibration-type lower bounds `0 ≤ r` on loop actions, this
   shows `IsGLB (loopActionValues L c 1 y) 0`, hence `y ∈ projectedAubrySet (hamOfTonelli L) c`.
3. Passing to the closure `matherSetTorus L` via compactness/closedness of
   `torusQuotient n '' projectedAubrySet (hamOfTonelli L) c` yields
   `projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c`.

## Main declarations

* `PDEBase.Control.projectedMatherSet_subset_projectedAubrySet_aux`: Theorem 7.45.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

private lemma torusEulerLagrangeFlow_iterate (hL : IsPeriodicTonelli L θ) (m : ℕ)
    (q : TorusPhase n) :
    (torusEulerLagrangeFlow L 1)^[m] q = torusEulerLagrangeFlow L (m : ℝ) q := by
  induction m with
  | zero =>
    simp [torusEulerLagrangeFlow_zero hL q]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_comm (m : ℝ) 1,
      torusEulerLagrangeFlow_add hL 1 (m : ℝ) q]

private lemma isActionCurve_eulerLagrange (hL : IsPeriodicTonelli L θ) (γ : ℝ → Euc n)
    (hγ : IsEulerLagrangeCurve L γ) {t : ℝ} (ht : 0 < t) :
    IsActionCurve L γ (deriv γ) 0 t where
  lt := ht
  int_vel := (hγ.1.continuous_deriv le_rfl).intervalIntegrable 0 t
  int_lag := (hL.contDiff.continuous.comp
    (hγ.1.continuous.prodMk (hγ.1.continuous_deriv le_rfl))).intervalIntegrable 0 t
  eq_int s _ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun σ _ => (hγ.1.differentiable one_ne_zero σ).hasDerivAt)
      ((hγ.1.continuous_deriv le_rfl).intervalIntegrable 0 s)
    rw [h]
    abel

/-- **Theorem 7.45** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Mather subset Aubry`, `chapter-weakkam.tex`, lines 1970–1976): for a periodic Tonelli
Lagrangian `L` and `c = H̄(0)`, `projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c`. -/
theorem projectedMatherSet_subset_projectedAubrySet_aux (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c := by
  obtain ⟨u, hu_cont, hu_per, hu⟩ := id hc
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Ku, hKu⟩ := hH.exists_lipschitz_of_subsolution 0 c hu_cont
    (by simpa only [zero_add] using hu.1)
  have hu_sub : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨Ku, hKu⟩, hu_per, by simpa only [zero_add] using hu.1⟩
  obtain ⟨_, hinv_A, hcomp_A⟩ := projectedAubrySet_nonempty_compact_aux hH
    (convexOn_hamOfTonelli hL) hc
  let A_T : Set (UnitAddTorus (Fin n)) := torusQuotient n '' projectedAubrySet (hamOfTonelli L) c
  have hA_T_closed : IsClosed A_T := hcomp_A.isClosed
  let S : Set (TorusPhase n) := Prod.fst ⁻¹' A_T
  have hS_closed : IsClosed S := hA_T_closed.preimage continuous_fst
  obtain ⟨M, hM⟩ := exists_bound_L_ball hL 1
  have hsupp_sub : ∀ μ : ProbabilityMeasure (TorusPhase n), IsMatherMeasure L μ →
      (μ : Measure (TorusPhase n)).support ⊆ S := by
    intro μ hμ
    let f : TorusPhase n → TorusPhase n := torusEulerLagrangeFlow L 1
    have hf_mp : MeasurePreserving f (μ : Measure (TorusPhase n)) (μ : Measure (TorusPhase n)) :=
      hμ.1 1
    have hf_cons : Conservative f (μ : Measure (TorusPhase n)) := hf_mp.conservative
    have hae_rec : ∀ᵐ q ∂(μ : Measure (TorusPhase n)),
        ∀ s ∈ 𝓝 q, ∃ᶠ m in atTop, f^[m] q ∈ s :=
      hf_cons.ae_frequently_mem_of_mem_nhds
    let Rec : Set (TorusPhase n) := {q | ∀ s ∈ 𝓝 q, ∃ᶠ m in atTop, f^[m] q ∈ s}
    have hrec_sub : (μ : Measure (TorusPhase n)).support ∩ Rec ⊆ S := by
      rintro q ⟨hq_supp, hq_rec⟩
      let z : Euc n × Euc n := torusPhaseLift n q
      let y : Euc n := z.1
      have hqz : torusPhaseProj n z = q := by
        apply Prod.ext
        · funext i
          change (torusQuotient n (torusSection n q.1)) i = q.1 i
          exact congrFun ((cellEquiv n).symm_apply_apply q.1) i
        · rfl
      have hq1_eq : q.1 = torusQuotient n y := (congrArg Prod.fst hqz).symm
      have hz_mather : z ∈ matherSet L := by
        change torusPhaseProj n z ∈ matherSetTorus L
        rw [hqz]
        exact subset_closure (Set.mem_iUnion.2 ⟨μ, Set.mem_iUnion.2 ⟨hμ, hq_supp⟩⟩)
      have hy_loops : y ∈ projectedAubrySetByLoops L c 1 := by
        change IsGLB (loopActionValues L c 1 y) 0
        refine ⟨fun r hr => ?_, fun b hb => ?_⟩
        · obtain ⟨t, ω, k, _, hact, hstart, hend, rfl⟩ := exists_curve_of_mem_loop zero_lt_one hr
          have hsub := hact.sub_le hL hu_sub
          rw [hstart, hend, hu_per k y] at hsub
          linarith
        · by_contra hb_not
          have hb_pos : 0 < b := lt_of_not_ge hb_not
          let D : ℝ := (Ku : ℝ) + |M + c| + 1
          have hD_pos : 0 < D := by positivity
          let τ : ℝ := min 1 ((b / 2) / D)
          have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos (half_pos hb_pos) hD_pos)
          have hτ_le_one : τ ≤ 1 := min_le_left _ _
          have hτ_le_div : τ ≤ (b / 2) / D := min_le_right _ _
          let V : Set (UnitAddTorus (Fin n)) := torusQuotient n '' Metric.ball y τ
          have hV_open : IsOpen V :=
            (AnalysisBase.Sobolev.TorusDensity.torusQuotient_isOpenQuotientMap n).isOpenMap _
              Metric.isOpen_ball
          have hV_mem : q.1 ∈ V := by
            rw [hq1_eq]
            exact ⟨y, Metric.mem_ball_self hτ_pos, rfl⟩
          let U : Set (TorusPhase n) := Prod.fst ⁻¹' V
          have hU_nhds : U ∈ 𝓝 q := (hV_open.preimage continuous_fst).mem_nhds hV_mem
          obtain ⟨m, hmU, hm2⟩ := ((hq_rec U hU_nhds).and_eventually (eventually_ge_atTop 2)).exists
          obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
          have hflow_eq : ∀ s : ℝ, eulerLagrangeFlow L s z = (γ s, deriv γ s) :=
            eulerLagrangeFlow_eq hL hγ hγ0 hγd0
          have hfm_eq : f^[m] q = torusPhaseProj n (γ (m : ℝ), deriv γ (m : ℝ)) := by
            change (torusEulerLagrangeFlow L 1)^[m] q = _
            rw [torusEulerLagrangeFlow_iterate hL m q, ← hqz,
                torusEulerLagrangeFlow_proj hL (m : ℝ) z,
              hflow_eq (m : ℝ)]
          have hfm1 : torusQuotient n (γ (m : ℝ)) ∈ V := by
            have hmem : (f^[m] q).1 ∈ V := hmU
            rwa [hfm_eq] at hmem
          obtain ⟨y', hy'_ball, hy'_q⟩ := hfm1
          obtain ⟨k, hk⟩ := (torusQuotient_eq_iff (γ (m : ℝ)) y').1 hy'_q.symm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hγ_act : IsActionCurve L γ (deriv γ) 0 (m : ℝ) :=
            isActionCurve_eulerLagrange hL γ hγ hm_pos
          have hγ1_act := hγ_act.add_lattice hL (-k)
          have hγ1_start : (fun s => γ s + latticeVec (-k)) 0 = y + latticeVec (-k) := by
            dsimp only
            rw [hγ0]
          have hγ1_end : (fun s => γ s + latticeVec (-k)) (m : ℝ) = y' := by
            simp [hk, latticeVec_neg]
          obtain ⟨γ', ω', hγ', hγ'0, hγ'end, hγ'_act⟩ :=
            exists_loop_of_curve_add_segment hL hγ1_act hγ1_start hγ1_end hτ_pos c
          have hcal := isCalibrated_matherSet_aux hL hu_cont hu_per hu hz_mather hm_pos.le
          simp_rw [hflow_eq] at hcal
          rw [hγ0] at hcal
          have hact_main : actionOf L c (fun s => γ s + latticeVec (-k)) (deriv γ) 0 (m : ℝ) =
              u y' - u y := by
            rw [IsActionCurve.actionOf_add_lattice hL c (-k)]
            change ∫ s in (0 : ℝ)..(m : ℝ), (L (γ s) (deriv γ s) + c) = u y' - u y
            rw [← hcal, hk, hu_per k y']
          have hdist_yy' : dist y' y < τ := hy'_ball
          have hlip_diff : u y' - u y ≤ (Ku : ℝ) * τ := by
            have h1 : dist (u y') (u y) ≤ (Ku : ℝ) * dist y' y := hKu.dist_le_mul y' y
            rw [Real.dist_eq] at h1
            have h2 : u y' - u y ≤ |u y' - u y| := le_abs_self _
            have h3 : (Ku : ℝ) * dist y' y ≤ (Ku : ℝ) * τ :=
              mul_le_mul_of_nonneg_left hdist_yy'.le Ku.coe_nonneg
            linarith
          have hseg_le : actionOf L c
              (fun s => y' + ((s - (m : ℝ)) / τ) • (y - y'))
              (fun _ => (1 / τ) • (y - y')) (m : ℝ) ((m : ℝ) + τ) ≤ τ * (M + c) :=
            actionOf_segment_le hL hM y' y hτ_pos
              (by simpa [dist_eq_norm, norm_sub_rev] using hdist_yy'.le) (m : ℝ)
          have hloop_mem : actionOf L c γ' ω' 0 ((m : ℝ) + τ) ∈ loopActionValues L c 1 y :=
            mem_loop_of_curve hγ' (by
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
              linarith) hγ'0 hγ'end
          have hloop_lt : actionOf L c γ' ω' 0 ((m : ℝ) + τ) < b := by
            have hmc : M + c ≤ |M + c| + 1 := by linarith [le_abs_self (M + c)]
            calc actionOf L c γ' ω' 0 ((m : ℝ) + τ)
                = u y' - u y + actionOf L c
                    (fun s => y' + ((s - (m : ℝ)) / τ) • (y - y'))
                    (fun _ => (1 / τ) • (y - y')) (m : ℝ) ((m : ℝ) + τ) := by
                  rw [hγ'_act, hact_main]
              _ ≤ (Ku : ℝ) * τ + τ * (M + c) := add_le_add hlip_diff hseg_le
              _ ≤ (Ku : ℝ) * τ + τ * (|M + c| + 1) := by gcongr
              _ = D * τ := by simp [D]; ring
              _ ≤ D * ((b / 2) / D) := by gcongr
              _ = b / 2 := by field_simp [hD_pos.ne']
              _ < b := half_lt_self hb_pos
          exact absurd (hb hloop_mem) (not_le_of_gt hloop_lt)
      have hy_aubry : y ∈ projectedAubrySet (hamOfTonelli L) c := by
        rwa [← mem_projectedAubrySet_iff_loops hL hc zero_lt_one]
      change q.1 ∈ A_T
      rw [hq1_eq]
      exact ⟨y, hy_aubry, rfl⟩
    have hdense : (μ : Measure (TorusPhase n)).support ⊆
        closure ((μ : Measure (TorusPhase n)).support ∩ Rec) := by
      intro q₀ hq₀
      rw [_root_.mem_closure_iff]
      intro U hU_open hq₀U
      have hpos : 0 < (μ : Measure (TorusPhase n)) U := by
        obtain ⟨u₀, hu₀_pos, hu₀_sub⟩ :=
          (hq₀.and_eventually
            (eventually_smallSets.2 ⟨U, hU_open.mem_nhds hq₀U, fun _ h => h⟩)).exists
        exact lt_of_lt_of_le hu₀_pos (measure_mono hu₀_sub)
      have hcompl1 : (μ : Measure (TorusPhase n)) (μ : Measure (TorusPhase n)).supportᶜ = 0 :=
        Measure.measure_compl_support
      have hcompl2 : (μ : Measure (TorusPhase n)) Recᶜ = 0 := ae_iff.1 hae_rec
      have hcompl_tot :
          (μ : Measure (TorusPhase n)) ((μ : Measure (TorusPhase n)).support ∩ Rec)ᶜ = 0 := by
        rw [compl_inter]
        exact measure_union_null hcompl1 hcompl2
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hU_sub : U ⊆ ((μ : Measure (TorusPhase n)).support ∩ Rec)ᶜ := by
        intro q hqU hqIR
        exact Set.eq_empty_iff_forall_notMem.1 hempty q ⟨hqU, hqIR⟩
      have hzero : (μ : Measure (TorusPhase n)) U ≤ 0 :=
        (measure_mono hU_sub).trans hcompl_tot.le
      exact (not_le_of_gt hpos) hzero
    exact hdense.trans (closure_minimal hrec_sub hS_closed)
  have hmather_sub : matherSetTorus L ⊆ S := by
    unfold matherSetTorus
    refine closure_minimal ?_ hS_closed
    intro q hq
    simp only [mem_iUnion] at hq
    obtain ⟨μ, hμ, hq_supp⟩ := hq
    exact hsupp_sub μ hμ hq_supp
  intro x hx
  obtain ⟨⟨x', v⟩, hzv, hxx'⟩ := hx
  dsimp only at hxx'
  rw [hxx'] at hzv
  have hq_mem : torusPhaseProj n (x, v) ∈ matherSetTorus L := hzv
  have hq_S : (torusPhaseProj n (x, v)).1 ∈ A_T := hmather_sub hq_mem
  have hx_pre : x ∈ torusQuotient n ⁻¹' A_T := hq_S
  rwa [hinv_A] at hx_pre

end PDEBase.Control

end
