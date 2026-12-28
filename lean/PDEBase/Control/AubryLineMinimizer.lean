/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLineBasic
import PDEBase.HamiltonJacobi.AubrySet.Compact

/-!
# Calibrated lines: minimizers of loops are Euler–Lagrange curves

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.46 and 7.47 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 2009–2097).

The book takes a sequence of `C²` curves `γ_k` of small action, loops at `y` of duration going to
infinity, which are orbits of the Euler–Lagrange flow. Here such curves are minimizers of the action
with a Lipschitz periodic initial cost that keeps the starting point near `y + ℤⁿ`
(`PDEBase.Control.exists_eulerLagrange_loop`). A solution of Hamilton's system on `[0, T]` that
starts as an Euler–Lagrange curve agrees with it on `[0, T]` by uniqueness for the ODE, the
vector field being Lipschitz where the momentum is bounded
(`PDEBase.Control.exists_eulerLagrangeCurve_of_hamilton`).

## Main declarations

* `PDEBase.Control.exists_lipschitzOn_elField`
* `PDEBase.Control.exists_eulerLagrangeCurve_of_hamilton`
* `PDEBase.Control.exists_eulerLagrange_loop`
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- Hamilton's vector field is Lipschitz where the momentum is bounded. -/
lemma exists_lipschitzOn_elField (hL : IsPeriodicTonelli L θ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (elField L) (Set.univ ×ˢ closedBall (0 : Euc n) R) := by
  have hF : ContDiff ℝ 1 (elField L) := contDiff_elField hL
  have hper : ∀ (k : Fin n → ℤ) (y v : Euc n),
      fderiv ℝ (elField L) (y + latVec k, v) = fderiv ℝ (elField L) (y, v) := by
    intro k y v
    have h1 : (fun z : Euc n × Euc n => elField L (z + (latVec k, 0))) = elField L := by
      funext ⟨a, b⟩
      simpa using elField_periodic hL k (a, b)
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := elField L) (x := (y, v)) (latVec k, (0 : Euc n))
    rw [h1] at h2
    simpa using h2.symm
  obtain ⟨M, hM⟩ := exists_bound_periodic_prod (hF.continuous_fderiv one_ne_zero) hper R
  refine ⟨M.toNNReal, ?_⟩
  refine (convex_univ.prod (convex_closedBall _ _)).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z _ => (hF.differentiable one_ne_zero) z) (fun z hz => ?_)
  have hz2 : ‖z.2‖ ≤ R := by simpa using hz.2
  have := hM z.1 z.2 hz2
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact this.trans (Real.le_coe_toNNReal M)

/-- **A solution of Hamilton's system on `[0, T]` is an Euler–Lagrange curve there**: if `(γ, P)`
solves the Euler–Lagrange equation and has constant energy on `[0, T]`, the Euler–Lagrange curve
with
the same initial data agrees with `γ` on `[0, T]`. -/
lemma exists_eulerLagrangeCurve_of_hamilton (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    {γ P : ℝ → Euc n} (hγ : ContDiffOn ℝ 1 γ (Icc 0 T)) (hP : ContDiffOn ℝ 1 P (Icc 0 T))
    (hP_eq : ∀ t ∈ Icc (0 : ℝ) T, P t = DvL L (γ t) (derivWithin γ (Icc 0 T) t))
    (hP' : ∀ t ∈ Icc (0 : ℝ) T, derivWithin P (Icc 0 T) t =
      DxL L (γ t) (derivWithin γ (Icc 0 T) t))
    (hE : ∀ t ∈ Icc (0 : ℝ) T, hamOfTonelli L (γ t) (P t) = hamOfTonelli L (γ 0) (P 0)) :
    ∃ ζ : ℝ → Euc n, IsEulerLagrangeCurve L ζ ∧ ∀ t ∈ Icc (0 : ℝ) T, ζ t = γ t := by
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  set v₀ := derivWithin γ (Icc 0 T) 0 with hv₀
  obtain ⟨ζ, ⟨hζ, hζ0, hζ'0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL (γ 0, v₀)
  simp only at hζ0 hζ'0
  set c₀ := hamOfTonelli L (γ 0) (P 0) with hc₀
  obtain ⟨R, -, hR⟩ := exists_bound_of_energy_le hL c₀
  obtain ⟨K, hK⟩ := exists_lipschitzOn_elField hL R
  have hd := hasDerivAt_momentumCurve hL hζ
  have hζP : ∀ t, ‖DvL L (ζ t) (deriv ζ t)‖ ≤ R := by
    intro t
    apply hR
    rw [energy_const_of_isEulerLagrangeCurve hL hζ t 0, hζ0, hζ'0]
    have := hP_eq 0 h0T
    rw [← hv₀] at this
    rw [← this]
  have hel : ∀ t ∈ Icc (0 : ℝ) T, elField L (γ t, P t) =
      (derivWithin γ (Icc 0 T) t, derivWithin P (Icc 0 T) t) := by
    intro t ht
    have hv : velOfMom L (γ t) (P t) = derivWithin γ (Icc 0 T) t := by
      rw [hP_eq t ht]
      exact velOfMom_DvL' hL _ _
    simp only [elField]
    rw [hv, hP' t ht]
  have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ => elField L)
    (s := fun _ => Set.univ ×ˢ closedBall (0 : Euc n) R) (K := K) (a := 0) (b := T)
    (f := fun t => (ζ t, DvL L (ζ t) (deriv ζ t))) (g := fun t => (γ t, P t))
    (fun _ _ => hK)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => ⟨mem_univ _, by simpa using hζP t⟩)
    (hγ.continuousOn.prodMk hP.continuousOn)
    (fun t ht => by
      have hγd : HasDerivWithinAt γ (derivWithin γ (Icc 0 T) t) (Icc 0 T) t :=
        (hγ.differentiableOn one_ne_zero t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
      have hPd : HasDerivWithinAt P (derivWithin P (Icc 0 T) t) (Icc 0 T) t :=
        (hP.differentiableOn one_ne_zero t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
      have := (hγd.prodMk hPd).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
      rwa [← hel t ⟨ht.1, ht.2.le⟩] at this)
    (fun t ht => by
      refine ⟨mem_univ _, ?_⟩
      have h := hE t ⟨ht.1, ht.2.le⟩
      have : ‖P t‖ ≤ R := by
        apply hR
        rw [h]
      simpa using this)
    (by
      rw [hζ0, hζ'0, hP_eq 0 h0T])
  refine ⟨ζ, hζ, fun t ht => ?_⟩
  have := key ht
  exact congrArg Prod.fst this

/-- The distance to `y + ℤⁿ` is `ℤⁿ`-periodic. -/
lemma isPeriodic_infDist_baseLattice (y : Euc n) :
    IsPeriodic (fun x : Euc n => infDist x (baseLattice y)) := by
  intro k x
  have himg : (fun z : Euc n => z + latticeVec k) '' baseLattice y = baseLattice y := by
    ext w
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m + k, by simp [latticeVec_add', add_assoc]⟩
    · rintro ⟨m, rfl⟩
      refine ⟨y + latticeVec (m - k), ⟨m - k, rfl⟩, ?_⟩
      have : latticeVec (m - k) + latticeVec k = latticeVec m := by
        rw [← latticeVec_add']; simp
      simp only
      rw [add_assoc, this]
  have hiso : Isometry (fun z : Euc n => z + latticeVec k) :=
    Isometry.of_dist_eq fun a b => dist_add_right a b _
  have := infDist_image (x := x) (t := baseLattice y) hiso
  rw [himg] at this
  exact this

/-- **Euler–Lagrange loops of small action** (the sequence `γ_k` of Tran's proof of Proposition
7.46,
`chapter-weakkam.tex`, lines 2013–2022, as orbits of the Euler–Lagrange flow): for `y` in the
projected Aubry set, `T > 0` and `ε > 0` there is an Euler–Lagrange curve `ζ` that starts within `ε`
of `y + ℤⁿ`, reaches `y` at a time `T' > T`, and has action `< ε` on `[0, T']`. It is the minimizer
of the action over the curves that end at `y` in time `T'`, with the initial cost
`(K + 1) dist(·, y + ℤⁿ)`, `K` a Lipschitz constant of the subsolutions, which is at most the action
of a loop of duration `T'` and action `< ε / 2` (Theorem 7.42). -/
theorem exists_eulerLagrange_loop (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {y : Euc n}
    (hy : y ∈ projectedAubrySet (hamOfTonelli L) c) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ (ζ : ℝ → Euc n) (T' : ℝ) (m : Fin n → ℤ), IsEulerLagrangeCurve L ζ ∧ T < T' ∧
      ζ T' = y ∧ ‖ζ 0 - (y + latticeVec m)‖ < ε ∧
      ∫ s in (0 : ℝ)..T', (L (ζ s) (deriv ζ s) + c) < ε := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨K, hKsub, hKS⟩ := exists_metric_lipschitz hL hc
  -- a loop of small action
  have hy' : y ∈ projectedAubrySetByLoops L c T := by
    exact projectedAubrySet_subset_projectedAubrySetByLoops hL hc hT hy
  obtain ⟨r, hr, hr0, hrε⟩ := hy'.exists_between (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨t, ω, k, hTt, hcurve, hstart, hend, hact⟩ := exists_curve_of_mem_loop hT hr
  have ht0 : 0 < t := hT.trans hTt
  set γ₀ : ℝ → Euc n := path y t ω with hγ₀
  set x : Euc n := y + latticeVec k with hx
  have hadm : Admissible 2 t 0 ω := memLp_two_of_isActionCurve hL hcurve
  have hpath : ∀ s ∈ Icc (0 : ℝ) t, path x 0 ω s = γ₀ s := by
    intro s hs
    have := hcurve.eq_int s hs
    rw [hstart] at this
    simp only [path, hx]
    exact this.symm
  have hpath_t : path x 0 ω t = y := by
    rw [hpath t ⟨ht0.le, le_rfl⟩]; exact hend
  -- the initial cost
  set g : Euc n → ℝ := fun z => ((K : ℝ) + 1) * infDist z (baseLattice y) with hg
  have hg_lip : LipschitzWith (K + 1) g := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := (lipschitz_infDist_pt (baseLattice y)).dist_le_mul a b
    simp only [hg, Real.dist_eq] at h1 ⊢
    have h2 : |((K : ℝ) + 1) * (infDist a (baseLattice y) - infDist b (baseLattice y))| ≤
        ((K : ℝ) + 1) * dist a b := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using h1) (by positivity)
    push_cast
    convert h2 using 2
    ring
  have hg_per : IsPeriodic g := fun k z => by
    simp only [hg]; exact congrArg _ (isPeriodic_infDist_baseLattice y k z)
  obtain ⟨x₀, ω₀, P, hadm₀, hend₀, hmin, hC2, hωae, hP1, hPeq, hPd, -, hen⟩ :=
    exists_minimizer_initialCost_regularity hL ht0 y hg_lip hg_per
  set γ := path x₀ 0 ω₀ with hγ
  have hγ1 : ContDiffOn ℝ 1 γ (Icc 0 t) := hC2.of_le (by norm_num)
  have hen' : ∀ s ∈ Icc (0 : ℝ) t, hamOfTonelli L (γ s) (P s) = hamOfTonelli L (γ 0) (P 0) :=
    fun s hs => hen s hs 0 ⟨le_rfl, ht0.le⟩
  obtain ⟨ζ, hζ, hζγ⟩ := exists_eulerLagrangeCurve_of_hamilton hL ht0 hγ1 hP1 hPeq hPd hen'
  have hζ0 : ζ 0 = x₀ := by rw [hζγ 0 ⟨le_rfl, ht0.le⟩]; simp [hγ, path]
  have hζt : ζ t = y := by rw [hζγ t ⟨ht0.le, le_rfl⟩]; exact hend₀
  have hζc : Continuous fun s => L (ζ s) (deriv ζ s) :=
    hL.continuous_L.comp (hζ.1.continuous.prodMk (hζ.1.continuous_deriv le_rfl))
  -- the action of the minimizer is the action of the Euler–Lagrange curve
  have hlag : lagAction L t x₀ ω₀ = ∫ s in (0 : ℝ)..t, L (ζ s) (deriv ζ s) := by
    unfold lagAction
    apply intervalIntegral.integral_congr_ae
    have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) t →
        ω₀ s = derivWithin γ (Icc 0 t) s :=
      (ae_restrict_iff' measurableSet_Ioc).1 hωae
    have h2 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
      simpa using (Set.countable_singleton t).ae_notMem volume
    filter_upwards [h1, h2] with s hs1 hs2 hs
    rw [Set.uIoc_of_le ht0.le] at hs
    have hst : s < t := lt_of_le_of_ne hs.2 hs2
    have hmem : Icc (0 : ℝ) t ∈ 𝓝 s := Icc_mem_nhds hs.1 hst
    have hev : ζ =ᶠ[𝓝 s] γ := Filter.eventually_of_mem hmem fun u hu => hζγ u hu
    rw [hs1 hs, hev.deriv_eq, hev.self_of_nhds, derivWithin_of_mem_nhds hmem]
  have hA : ∫ s in (0 : ℝ)..t, (L (ζ s) (deriv ζ s) + c) = lagAction L t x₀ ω₀ + c * t := by
    rw [intervalIntegral.integral_add (hζc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), hlag]
    simp [mul_comm]
  -- the loop is a competitor
  have hcomp := hmin x ω hadm hpath_t
  have hgx : g x = 0 := by
    simp [hg, infDist_zero_of_mem (show x ∈ baseLattice y from ⟨k, rfl⟩)]
  have hlagx : lagAction L t x ω = r - c * t := by
    have h1 : lagAction L t x ω = ∫ s in (0 : ℝ)..t, L (γ₀ s) (ω s) := by
      unfold lagAction
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht0.le] at hs
      simp only
      rw [hpath s hs]
    have h2 : actionOf L c γ₀ ω 0 t = (∫ s in (0 : ℝ)..t, L (γ₀ s) (ω s)) + c * t := by
      unfold actionOf
      rw [intervalIntegral.integral_add hcurve.int_lag (continuous_const.intervalIntegrable _ _)]
      simp [mul_comm]
    linarith
  -- the lower bound for the action
  obtain ⟨Ksub, hKsubS, hSsub⟩ := metric_mem_periodicLipschitzSubsolutions hL hc y
  have hIAC := isActionCurve_of_contDiff hL hζ.1 ht0
  have hlow : ∀ m : Fin n → ℤ,
      -((K : ℝ) * dist x₀ (y + latticeVec m)) ≤ lagAction L t x₀ ω₀ + c * t := by
    intro m
    have h1 := hIAC.sub_le hL hSsub
    beta_reduce at h1
    have h2 : actionOf L c ζ (deriv ζ) 0 t = lagAction L t x₀ ω₀ + c * t := hA
    rw [h2, hζt, hζ0, periodicMetricSubsolution_self hne y,
      ← periodicMetricSubsolution_add_lattice (H := hamOfTonelli L) c x₀ y m] at h1
    have h3 := (hKS (y + latticeVec m)).dist_le_mul x₀ (y + latticeVec m)
    beta_reduce at h3
    rw [periodicMetricSubsolution_self hne, Real.dist_eq, sub_zero] at h3
    have h4 := le_abs_self (periodicMetricSubsolution (hamOfTonelli L) c x₀ (y + latticeVec m))
    linarith
  -- conclusion
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  set d := infDist x₀ (baseLattice y) with hd
  have hd0 : 0 ≤ d := infDist_nonneg
  set η : ℝ := ε / (2 * ((K : ℝ) + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hKη : ((K : ℝ) + 1) * η = ε / 2 := by rw [hη]; field_simp
  obtain ⟨z, ⟨m, rfl⟩, hz⟩ :=
    (infDist_lt_iff (show (baseLattice y).Nonempty from ⟨x, ⟨k, rfl⟩⟩)).1
      (lt_add_of_pos_right d hη0)
  have hl := hlow m
  have hcomp' : lagAction L t x₀ ω₀ + c * t + ((K : ℝ) + 1) * d ≤ r := by
    have : lagAction L t x₀ ω₀ + g x₀ ≤ r - c * t := by rw [hlagx, hgx] at hcomp; linarith
    simp only [hg] at this
    linarith
  have hmul : (K : ℝ) * dist x₀ (y + latticeVec m) ≤ K * (d + η) :=
    mul_le_mul_of_nonneg_left hz.le hK0
  have hdle : d ≤ r + K * η := by nlinarith
  refine ⟨ζ, t, m, hζ, hTt, hζt, ?_, ?_⟩
  · rw [← dist_eq_norm, hζ0]
    nlinarith
  · rw [hA]
    nlinarith

end PDEBase.Control

end
