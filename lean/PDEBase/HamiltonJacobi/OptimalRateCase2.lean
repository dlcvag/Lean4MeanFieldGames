/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateLegendre
import PDEBase.HamiltonJacobi.OptimalRateScalar
import PDEBase.HamiltonJacobi.OptimalRateRoots
import PDEBase.HamiltonJacobi.OptimalRateOrbit

/-!
# Backward characteristics above the level `c₀`: the orbit of a one-dimensional flow

Case 2 of the proof of Lemma 6.23 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-convextorus.tex`, lines 1270–1306), with no global regularity of the cell
solution `v`. Let `H` be periodic, coercive and Tonelli on `ℝ¹`, `h = scalarize H`, `c = H̄(p)`
and assume `c₀ < c`. Along a backward characteristic `ξ`, the momentum `P = p + v'(ξ)` solves
`h(ξ, P) = c`, so it is a root `rootPlus` or `rootMinus`, and `ξ' = h_q(ξ, P)` has a constant
sign. Hence `ξ' = F(ξ)` with `F` continuous, periodic and positive (after reflection in the
minus case): `OptimalRateOrbit` gives the rate `1/|t|`, and the periodicity of `v` gives
`p = ∫₀¹ rootPlus` (resp. `rootMinus`).

## Main declarations

* `PDEBase.HamiltonJacobi.core_integral_zero`: the abstract periodicity identity.
* `PDEBase.HamiltonJacobi.case2_of_backwardCharacteristic`: the final statement.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **The periodicity identity of Case 2**: if `X' = F(X)` on `(-∞, 0)` with `F` continuous,
periodic and positive, and `w ∘ X` has derivative `g(X) F(X)` with `w`, `g` periodic, then
`∫₀¹ g = 0`. One period of space is crossed in the time `T₀ = ∫₀¹ 1/F`. -/
theorem core_integral_zero {F X g w : ℝ → ℝ} (hF : Continuous F)
    (hFper : Function.Periodic F 1) (hFpos : ∀ x, 0 < F x) (hg : Continuous g)
    (hgper : Function.Periodic g 1) (hwper : Function.Periodic w 1)
    (hXc : ContinuousOn X (Iic 0)) (hXd : ∀ s : ℝ, s < 0 → HasDerivAt X (F (X s)) s)
    (hwd : ∀ s : ℝ, s < 0 → HasDerivAt (fun s => w (X s)) (g (X s) * F (X s)) s) :
    ∫ x in (0 : ℝ)..1, g x = 0 := by
  have hG : Continuous fun x => (F x)⁻¹ := hF.inv₀ fun x => (hFpos x).ne'
  have hGper : Function.Periodic (fun x => (F x)⁻¹) 1 := fun x => by simp [hFper x]
  have hGpos : ∀ x, 0 < (F x)⁻¹ := fun x => inv_pos.2 (hFpos x)
  set T0 : ℝ := ∫ x in (0 : ℝ)..1, (F x)⁻¹ with hT0
  set Φ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, (F y)⁻¹ with hΦ
  have hΦd : ∀ x, HasDerivAt Φ (F x)⁻¹ x := fun x =>
    (hG.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hΦmono : StrictMono Φ :=
    strictMono_of_deriv_pos (fun x => by rw [(hΦd x).deriv]; exact hGpos x)
  have hshift : ∀ x, Φ (x + 1) = Φ x + T0 := fun x => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable (μ := volume) 0 x) (hG.intervalIntegrable (μ := volume) x (x + 1))
    have h2 : ∫ y in x..x + 1, (F y)⁻¹ = T0 := by
      have := hGper.intervalIntegral_add_eq x 0
      simpa using this
    simp only [hΦ]
    rw [← h1, h2]
  have htime : ∀ t : ℝ, t < 0 → Φ (X 0) - Φ (X t) = -t := fun t ht => by
    have := orbit_time_eq_integral hF hFpos hXc hXd ht
    rw [← this]
    simp only [hΦ]
    rw [intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable 0 (X 0))
      (hG.intervalIntegrable 0 (X t))]
  have hT0pos : 0 < T0 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hG.intervalIntegrable 0 1)
      (fun x _ => hGpos x) zero_lt_one
  set t : ℝ := -1 with ht1
  have ht0 : t < 0 := by norm_num [ht1]
  set a : ℝ := t - T0 with ha
  have ha0 : a < 0 := by linarith
  have hXa : X a = X t - 1 := by
    apply hΦmono.injective
    have h1 := htime a ha0
    have h2 := htime t ht0
    have h3 := hshift (X t - 1)
    rw [sub_add_cancel] at h3
    linarith
  have hwa : w (X a) = w (X t) := by
    rw [hXa]; exact hwper.sub_eq (X t)
  have hmem : ∀ s ∈ uIcc a t, s < 0 := fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs
    linarith [hs.2]
  have hXcont : ContinuousOn X (uIcc a t) := hXc.mono fun s hs => (hmem s hs).le
  have hcont : ContinuousOn (fun s => g (X s) * F (X s)) (uIcc a t) :=
    (hg.comp_continuousOn hXcont).mul (hF.comp_continuousOn hXcont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hwd s (hmem s hs)) hcont.intervalIntegrable
  have hcv := intervalIntegral.integral_comp_mul_deriv (f := X) (f' := fun s => F (X s))
    (g := g) (a := a) (b := t) (fun s hs => hXd s (hmem s hs))
    (hF.comp_continuousOn hXcont) hg
  have hper : ∫ x in X t - 1..X t, g x = ∫ x in (0 : ℝ)..1, g x := by
    have := hgper.intervalIntegral_add_eq (X t - 1) 0
    simpa using this
  rw [← hper, ← hXa]
  rw [← hcv]
  simp only [Function.comp]
  rw [hftc]
  simp [hwa]

/-- The norm of `r e₁` is `|r|`. -/
lemma norm_e (r : ℝ) : ‖e r‖ = |r| := by simp [e, norm_smul, norm_e1]

/-- The vector quotient of the orbit in terms of the scalar one. -/
lemma vec_norm (a b t g : ℝ) : ‖t⁻¹ • (e a - e b) - e g‖ = |(a - b) / t - g| := by
  have : t⁻¹ • (e a - e b) - e g = e ((a - b) / t - g) := by
    simp only [e, ← sub_smul, smul_smul]
    congr 1
    ring
  rw [this, norm_e]

/-- A root of `h y q = c` above the level `c₀` is `rootPlus` with positive slope or `rootMinus`
with negative slope. -/
lemma root_cases {h : ℝ → ℝ → ℝ} {θ : ℝ} (hh : Tonelli1 h θ) {y c q : ℝ}
    (hc : minVal h y < c) (hq : h y q = c) :
    (q = rootPlus h y c ∧ 0 < deriv (h y) q) ∨ (q = rootMinus h y c ∧ deriv (h y) q < 0) := by
  rcases lt_trichotomy q (minPt h y) with hlt | heq | hgt
  · have := hh.eq_rootMinus hlt.le hq
    right
    refine ⟨this, ?_⟩
    rw [this]
    exact hh.deriv_rootMinus_neg hc
  · exfalso
    rw [heq] at hq
    exact hc.ne hq
  · have := hh.eq_rootPlus hgt.le hq
    left
    refine ⟨this, ?_⟩
    rw [this]
    exact hh.deriv_rootPlus_pos hc

/-- **Case 2 of Lemma 6.23** (Tran, `chapter-convextorus.tex`, lines 1270–1306), for a backward
characteristic above the level `c₀ = max_y min_q H(y, q)`. With `h = scalarize H` and
`c = H̄(p) > c₀`, the characteristic moves in one direction with `ξ' = F(ξ)`, `F` positive and
periodic; either `p = ∫₀¹ rootPlus` and `ξ` has average velocity `g > 0`, or `p = ∫₀¹ rootMinus`
and `g < 0`, in both cases with `|(ξ(t) - ξ(0))/t - g| ≤ 1/|t|` and `1/g` the mean of `1/F`. -/
theorem case2_of_backwardCharacteristic {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {p : EuclideanSpace ℝ (Fin 1)} {v : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {ξ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hv : Continuous v) (hvp : AnalysisBase.Domains.IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ)
    (hc : c0 (scalarize H) < effectiveHamiltonian hH p) :
    (∃ g : ℝ, 0 < g ∧
        g⁻¹ = ∫ y in (0 : ℝ)..1, (deriv (scalarize H y)
          (rootPlus (scalarize H) y (effectiveHamiltonian hH p)))⁻¹ ∧
        p 0 = ∫ y in (0 : ℝ)..1, rootPlus (scalarize H) y (effectiveHamiltonian hH p) ∧
        ∀ t : ℝ, t < 0 → ‖t⁻¹ • (ξ t - ξ 0) - e g‖ ≤ 1 / (-t)) ∨
    (∃ g : ℝ, g < 0 ∧
        g⁻¹ = ∫ y in (0 : ℝ)..1, (deriv (scalarize H y)
          (rootMinus (scalarize H) y (effectiveHamiltonian hH p)))⁻¹ ∧
        p 0 = ∫ y in (0 : ℝ)..1, rootMinus (scalarize H) y (effectiveHamiltonian hH p) ∧
        ∀ t : ℝ, t < 0 → ‖t⁻¹ • (ξ t - ξ 0) - e g‖ ≤ 1 / (-t)) := by
  set c := effectiveHamiltonian hH p with hcdef
  set h := scalarize H with hhdef
  have hh : Tonelli1 h θ := tonelli1_scalarize hH hT
  have mom := backwardCharacteristic_momentum hH hT hv hvp hcell hξ
  have hcont := backwardCharacteristic_continuousOn_gradient hH hT hv hvp hcell hξ
  set X : ℝ → ℝ := fun s => ξ s 0 with hX
  set Pp : ℝ → ℝ := fun s => p 0 + (gradient v (ξ s)) 0 with hPp
  set D : ℝ → ℝ := fun s => deriv (h (X s)) (Pp s) with hD
  have hξe : ∀ s, ξ s = e (X s) := fun s => eq_e (ξ s)
  have hξcd := hξ.1
  have hξd : ∀ s : ℝ, s < 0 → HasDerivAt ξ (deriv ξ s) s := fun s hs =>
    ((hξcd.differentiableOn one_ne_zero s (mem_Iic.2 hs.le)).differentiableAt
      (Iic_mem_nhds hs)).hasDerivAt
  have hpq : ∀ s, p + gradient v (ξ s) = e (Pp s) := fun s => by
    calc p + gradient v (ξ s) = e ((p + gradient v (ξ s)) 0) := eq_e _
      _ = e (Pp s) := by simp [hPp]
  have hdata : ∀ s : ℝ, s < 0 → deriv ξ s 0 = D s ∧ h (X s) (Pp s) = c := by
    intro s hs
    obtain ⟨_, _, hder, hen⟩ := mom s hs
    refine ⟨?_, ?_⟩
    · rw [hder, hpq s, hξe s, gradient_eq_e1_deriv_scalarize hT, e_apply]
    · rw [hpq s, hξe s] at hen
      exact hen
  have hXd : ∀ s : ℝ, s < 0 → HasDerivAt X (D s) s := by
    intro s hs
    have := (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt s (hξd s hs)
    rw [← (hdata s hs).1]
    exact this
  have hdv : ∀ s : ℝ, s < 0 → deriv ξ s = D s • e1 := fun s hs => by
    rw [eq_e (deriv ξ s), (hdata s hs).1]
    rfl
  have hwd0 : ∀ s : ℝ, s < 0 →
      HasDerivAt (fun s => v (ξ s)) ((Pp s - p 0) * D s) s := by
    intro s hs
    have hvd := (mom s hs).1
    have := hvd.hasFDerivAt.comp_hasDerivAt s (hξd s hs)
    refine HasDerivAt.congr_deriv this ?_
    rw [hdv s hs, map_smul, ← gradient_apply_zero, smul_eq_mul]
    simp only [hPp]
    ring
  set w : ℝ → ℝ := fun y => v (e y) with hw
  have hwX : (fun s => w (X s)) = fun s => v (ξ s) := by
    funext s
    simp only [hw]
    rw [← hξe s]
  have hwper : Function.Periodic w 1 := fun y => by
    have h1 : e (y + 1) = e y + WithLp.toLp 2
        (fun i : Fin 1 => (((fun _ : Fin 1 => (1 : ℤ)) i : ℤ) : ℝ)) := by
      ext i
      fin_cases i
      simp [e, e1]
    change v (e (y + 1)) = v (e y)
    rw [h1]
    exact hvp _ _
  have hwd : ∀ s : ℝ, s < 0 → HasDerivAt (fun s => w (X s)) ((Pp s - p 0) * D s) s := by
    intro s hs
    rw [hwX]
    exact hwd0 s hs
  have hXcont : ContinuousOn X (Iio 0) := fun s hs => (hXd s hs).continuousAt.continuousWithinAt
  have hXcontI : ContinuousOn X (Iic 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hξcd.continuousOn
  have hPpcont : ContinuousOn Pp (Iio 0) :=
    continuousOn_const.add ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn hcont)
  have hDcont : ContinuousOn D (Iio 0) :=
    hh.continuous_D.comp_continuousOn (hXcont.prodMk hPpcont)
  have hc' : ∀ y, minVal h y < c := fun y => lt_of_le_of_lt (hh.minVal_le_c0 y) hc
  have hcases : ∀ s : ℝ, s < 0 →
      (Pp s = rootPlus h (X s) c ∧ 0 < D s) ∨ (Pp s = rootMinus h (X s) c ∧ D s < 0) :=
    fun s hs => root_cases hh (hc' (X s)) (hdata s hs).2
  have hDne : ∀ s : ℝ, s < 0 → D s ≠ 0 := fun s hs => by
    rcases hcases s hs with h1 | h1
    · exact h1.2.ne'
    · exact h1.2.ne
  have hdich : (∀ s : ℝ, s < 0 → 0 < D s) ∨ (∀ s : ℝ, s < 0 → D s < 0) := by
    by_cases hall : ∀ s : ℝ, s < 0 → 0 < D s
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨s1, hs1, hle⟩ := hall
      have hneg1 : D s1 < 0 := lt_of_le_of_ne hle (hDne s1 hs1)
      intro s2 hs2
      by_contra hnot
      push Not at hnot
      have hpos2 : 0 < D s2 := lt_of_le_of_ne hnot (hDne s2 hs2).symm
      have hpc : IsPreconnected (D '' Iio 0) := isPreconnected_Iio.image D hDcont
      have h0 := hpc.Icc_subset (mem_image_of_mem D hs1) (mem_image_of_mem D hs2)
        ⟨hneg1.le, hpos2.le⟩
      obtain ⟨s, hs, hs0⟩ := h0
      exact hDne s hs hs0
  have hq0 : ∀ t : ℝ, t < 0 → ∀ g : ℝ, ‖t⁻¹ • (ξ t - ξ 0) - e g‖ = |(X t - X 0) / t - g| := by
    intro t _ g
    rw [hξe t, hξe 0]
    exact vec_norm _ _ _ _
  rcases hdich with hpos | hneg
  · -- the plus branch
    left
    have hPlus : ∀ s : ℝ, s < 0 → Pp s = rootPlus h (X s) c := fun s hs => by
      rcases hcases s hs with h1 | h1
      · exact h1.1
      · exact absurd h1.2 (not_lt.2 (hpos s hs).le)
    set F : ℝ → ℝ := fun y => deriv (h y) (rootPlus h y c) with hF
    have hRc : Continuous fun y => rootPlus h y c :=
      hh.continuousOn_rootPlus.comp_continuous (continuous_id.prodMk continuous_const) hc'
    have hFc : Continuous F :=
      hh.continuousOn_deriv_rootPlus.comp_continuous (continuous_id.prodMk continuous_const) hc'
    have hFper : Function.Periodic F 1 := fun y => by
      simp only [hF]
      rw [hh.rootPlus_periodic, hh.funext_periodic]
    have hFpos : ∀ y, 0 < F y := fun y => hh.deriv_rootPlus_pos (hc' y)
    have hDF : ∀ s : ℝ, s < 0 → D s = F (X s) := fun s hs => by
      simp only [hD, hF]
      rw [hPlus s hs]
    have hXdF : ∀ s : ℝ, s < 0 → HasDerivAt X (F (X s)) s := fun s hs => by
      rw [← hDF s hs]
      exact hXd s hs
    have hgc : Continuous fun y => rootPlus h y c - p 0 := hRc.sub continuous_const
    have hgper : Function.Periodic (fun y => rootPlus h y c - p 0) 1 := fun y => by
      simp only
      rw [hh.rootPlus_periodic]
    have hwdF : ∀ s : ℝ, s < 0 →
        HasDerivAt (fun s => w (X s)) ((rootPlus h (X s) c - p 0) * F (X s)) s := by
      intro s hs
      rw [← hPlus s hs, ← hDF s hs]
      exact hwd s hs
    have hcore := core_integral_zero hFc hFper hFpos hgc hgper hwper hXcontI hXdF hwdF
    have hint : p 0 = ∫ y in (0 : ℝ)..1, rootPlus h y c := by
      rw [intervalIntegral.integral_sub (hRc.intervalIntegrable 0 1)
        intervalIntegrable_const] at hcore
      simp at hcore
      linarith
    have hGc : Continuous fun x => (F x)⁻¹ := hFc.inv₀ fun x => (hFpos x).ne'
    have hmpos : 0 < ∫ x in (0 : ℝ)..1, (F x)⁻¹ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hGc.intervalIntegrable 0 1)
        (fun x _ => inv_pos.2 (hFpos x)) zero_lt_one
    refine ⟨(∫ x in (0 : ℝ)..1, (F x)⁻¹)⁻¹, inv_pos.2 hmpos, inv_inv _, hint, ?_⟩
    intro t ht
    rw [hq0 t ht]
    exact orbit_average_velocity_rate hFc hFper hFpos hXcontI hXdF ht
  · -- the minus branch
    right
    have hMinus : ∀ s : ℝ, s < 0 → Pp s = rootMinus h (X s) c := fun s hs => by
      rcases hcases s hs with h1 | h1
      · exact absurd h1.2 (not_lt.2 (hneg s hs).le)
      · exact h1.1
    set Fm : ℝ → ℝ := fun y => deriv (h y) (rootMinus h y c) with hFm
    have hRc : Continuous fun y => rootMinus h y c :=
      hh.continuousOn_rootMinus.comp_continuous (continuous_id.prodMk continuous_const) hc'
    have hFmc : Continuous Fm :=
      hh.continuous_D.comp (continuous_id.prodMk hRc)
    have hFmper : Function.Periodic Fm 1 := fun y => by
      simp only [hFm]
      rw [hh.rootMinus_periodic, hh.funext_periodic]
    have hFmneg : ∀ y, Fm y < 0 := fun y => hh.deriv_rootMinus_neg (hc' y)
    have hRper : Function.Periodic (fun y => rootMinus h y c) 1 := fun y =>
      hh.rootMinus_periodic y c
    have hDF : ∀ s : ℝ, s < 0 → D s = Fm (X s) := fun s hs => by
      simp only [hD, hFm]
      rw [hMinus s hs]
    set Ft : ℝ → ℝ := fun z => -Fm (-z) with hFt
    have hFtc : Continuous Ft := (hFmc.comp continuous_neg).neg
    have hFtper : Function.Periodic Ft 1 := fun z => by
      simp only [hFt]
      rw [show -(z + 1) = -z - 1 by ring, hFmper.sub_eq]
    have hFtpos : ∀ z, 0 < Ft z := fun z => neg_pos.2 (hFmneg _)
    set gt : ℝ → ℝ := fun z => p 0 - rootMinus h (-z) c with hgt
    have hgtc : Continuous gt := continuous_const.sub (hRc.comp continuous_neg)
    have hgtper : Function.Periodic gt 1 := fun z => by
      simp only [hgt]
      rw [show -(z + 1) = -z - 1 by ring, hRper.sub_eq]
    set wt : ℝ → ℝ := fun z => w (-z) with hwt
    have hwtper : Function.Periodic wt 1 := fun z => by
      simp only [hwt]
      rw [show -(z + 1) = -z - 1 by ring, hwper.sub_eq]
    have hXtc : ContinuousOn (fun s => -X s) (Iic 0) := hXcontI.neg
    have hXtd : ∀ s : ℝ, s < 0 → HasDerivAt (fun s => -X s) (Ft (-X s)) s := fun s hs => by
      have := (hXd s hs).neg
      simp only [hFt, neg_neg]
      rw [← hDF s hs]
      exact this
    have hwtd : ∀ s : ℝ, s < 0 → HasDerivAt (fun s => wt (-X s)) (gt (-X s) * Ft (-X s)) s := by
      intro s hs
      have h1 := hwd s hs
      have h2 : (fun s => wt (-X s)) = fun s => w (X s) := by
        funext s; simp [hwt]
      rw [h2]
      convert h1 using 1
      simp only [hgt, hFt, neg_neg]
      rw [← hMinus s hs, ← hDF s hs]
      ring
    have hcore := core_integral_zero hFtc hFtper hFtpos hgtc hgtper hwtper hXtc hXtd hwtd
    have hneg_int : ∫ z in (0 : ℝ)..1, rootMinus h (-z) c = ∫ y in (0 : ℝ)..1, rootMinus h y c := by
      rw [intervalIntegral.integral_comp_neg (fun y => rootMinus h y c)]
      have := hRper.intervalIntegral_add_eq (-1) 0
      simpa using this
    have hint : p 0 = ∫ y in (0 : ℝ)..1, rootMinus h y c := by
      rw [← hneg_int]
      have hRn : Continuous fun z => rootMinus h (-z) c := hRc.comp continuous_neg
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hRn.intervalIntegrable 0 1)]
        at hcore
      simp at hcore
      linarith
    have hGc : Continuous fun x => (Ft x)⁻¹ := hFtc.inv₀ fun x => (hFtpos x).ne'
    have hmpos : 0 < ∫ x in (0 : ℝ)..1, (Ft x)⁻¹ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hGc.intervalIntegrable 0 1)
        (fun x _ => inv_pos.2 (hFtpos x)) zero_lt_one
    have hmeq : ∫ x in (0 : ℝ)..1, (Ft x)⁻¹ = -∫ y in (0 : ℝ)..1, (Fm y)⁻¹ := by
      have h1 : ∀ x, (Ft x)⁻¹ = -(fun y => (Fm y)⁻¹) (-x) := fun x => by
        simp only [hFt, inv_neg]
      simp_rw [h1]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg
        (fun y => (Fm y)⁻¹)]
      have hGmper : Function.Periodic (fun y => (Fm y)⁻¹) 1 := fun y => by simp [hFmper y]
      have := hGmper.intervalIntegral_add_eq (-1) 0
      simpa using this
    refine ⟨-(∫ x in (0 : ℝ)..1, (Ft x)⁻¹)⁻¹, ?_, ?_, hint, ?_⟩
    · exact neg_neg_of_pos (inv_pos.2 hmpos)
    · rw [inv_neg, inv_inv, hmeq, neg_neg]
    · intro t ht
      rw [hq0 t ht]
      have := orbit_average_velocity_rate hFtc hFtper hFtpos hXtc hXtd ht
      have h3 : (X t - X 0) / t - -(∫ x in (0 : ℝ)..1, (Ft x)⁻¹)⁻¹ =
          -((-X t - -X 0) / t - (∫ x in (0 : ℝ)..1, (Ft x)⁻¹)⁻¹) := by
        ring
      rw [h3, abs_neg]
      exact this

end PDEBase.HamiltonJacobi
