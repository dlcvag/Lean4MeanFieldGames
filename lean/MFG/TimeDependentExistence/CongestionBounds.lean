/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import PDEBase.FokkerPlanck.ClassicalBasics
import PDEBase.SecondOrderTest
import AnalysisBase.Domains.TorusCellCalculus

/-!
# Mass Conservation and Value Function Bounds for Time-Dependent Congestion MFG

This file formalizes Chapter 9, §9.2.1, Propositions 9.6 and 9.7 and Corollary 9.8 (printed p. 86)
of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), for
classical spatially periodic solutions `(u, m)` on `𝕋ᵈ × [0, T]` of the congestion MFG system
(9.3)–(9.4):

- `MFG.TimeDependentExistence.congestion_mass_and_value_lower_bound`: Proposition 9.6 (p. 86),
  `∫ m(x, t) dx = 1` and `u(x, t) ≥ -‖u_T‖_{L^∞}`.
- `MFG.TimeDependentExistence.congestion_value_upper_bound`: Proposition 9.7 (p. 86),
  `u(x, t) ≤ ‖u_T‖_{L^∞}`.
- `MFG.TimeDependentExistence.congestion_value_linfty_bound`: Corollary 9.8 (p. 86),
  `|u(x, t)| ≤ ‖u_T‖_{L^∞}`.
-/

namespace MFG.TimeDependentExistence

open MeasureTheory Set Topology
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell)

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private torus-cylinder extremum helpers -/

private lemma shift_to_closedCell {d : ℕ} {f : E d → ℝ}
    (hf_per : AnalysisBase.Domains.IsPeriodic f) (x : E d) :
    ∃ y : E d, (∀ i : Fin d, y i ∈ Icc (0 : ℝ) 1) ∧ f y = f x := by
  let k : Fin d → ℤ := fun i => ⌈x i⌉ - 1
  let y : E d := x - WithLp.toLp 2 (fun i : Fin d => (k i : ℝ))
  have hy_mem : ∀ i : Fin d, y i ∈ Icc (0 : ℝ) 1 := by
    intro i
    have hceil_le : x i ≤ (⌈x i⌉ : ℝ) := Int.le_ceil (x i)
    have hceil_lt : (⌈x i⌉ : ℝ) - 1 < x i := by
      have := Int.ceil_lt_add_one (x i)
      linarith
    change (x - WithLp.toLp 2 (fun j : Fin d => (k j : ℝ))) i ∈ Icc (0 : ℝ) 1
    simp only [PiLp.sub_apply, k, Int.cast_sub, Int.cast_one]
    exact ⟨by linarith, by linarith⟩
  have hy_eq : f y = f x := by
    have hper := hf_per k y
    have hadd : y + WithLp.toLp 2 (fun i : Fin d => (k i : ℝ)) = x := by
      dsimp only [y]; abel
    rw [hadd] at hper
    exact hper.symm
  exact ⟨y, hy_mem, hy_eq⟩

private lemma exists_global_max_cylinder {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : E d × ℝ → ℝ} (hf_cont : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 T))
    (hf_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => f (x, t))) :
    ∃ x₀ : E d, ∃ t₀ ∈ Set.Icc 0 T, ∀ x, ∀ t ∈ Set.Icc 0 T, f (x, t) ≤ f (x₀, t₀) := by
  let K : Set (E d × ℝ) := {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 T
  have hK : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT.le⟩⟩⟩
  have hK_sub : K ⊆ Set.univ ×ˢ Icc 0 T := fun _ hz => ⟨trivial, hz.2⟩
  obtain ⟨⟨x₀, t₀⟩, hz₀, hmax⟩ := hK.exists_isMaxOn hK_ne (hf_cont.mono hK_sub)
  refine ⟨x₀, t₀, hz₀.2, fun x t ht => ?_⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := shift_to_closedCell (hf_per t ht) x
  rw [← hy_eq]
  exact hmax ⟨hy_mem, ht⟩

private lemma exists_global_min_cylinder {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : E d × ℝ → ℝ} (hf_cont : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 T))
    (hf_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => f (x, t))) :
    ∃ x₀ : E d, ∃ t₀ ∈ Set.Icc 0 T, ∀ x, ∀ t ∈ Set.Icc 0 T, f (x₀, t₀) ≤ f (x, t) := by
  obtain ⟨x₀, t₀, ht₀, hmax⟩ := exists_global_max_cylinder hT hf_cont.neg
    (fun t ht k x => by
      have h := hf_per t ht k x
      dsimp only at h
      simp only [Pi.neg_apply, h])
  refine ⟨x₀, t₀, ht₀, fun x t ht => ?_⟩
  have h : -f (x, t) ≤ -f (x₀, t₀) := hmax x t ht
  linarith

private lemma derivWithin_nonneg_of_min_lt {T t₀ d' : ℝ}
    {g : ℝ → ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hlt : t₀ < T)
    (hmin : ∀ s ∈ Icc 0 T, g t₀ ≤ g s)
    (hd : HasDerivWithinAt g d' (Icc 0 T) t₀) : 0 ≤ d' := by
  have hsub : Ioo t₀ T ⊆ Icc 0 T := fun s hs => ⟨ht₀.1.trans hs.1.le, hs.2.le⟩
  have hd_oo : HasDerivWithinAt g d' (Ioo t₀ T) t₀ := hd.mono hsub
  have htend : Filter.Tendsto (slope g t₀) (𝓝[Ioo t₀ T] t₀) (𝓝 d') := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hd_oo
    have hdiff : Ioo t₀ T \ {t₀} = Ioo t₀ T :=
      sdiff_singleton_eq_self (fun hmem => lt_irrefl t₀ hmem.1)
    rwa [hdiff] at h
  have hne : (𝓝[Ioo t₀ T] t₀).NeBot := by
    have hle : 𝓝[>] t₀ ≤ 𝓝[Ioo t₀ T] t₀ :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Ioo_mem_nhdsGT hlt))
    exact Filter.neBot_of_le hle
  refine ge_of_tendsto htend ?_
  refine eventually_nhdsWithin_of_forall fun s hs => ?_
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin s (hsub hs))) (sub_pos.mpr hs.1).le

private lemma derivWithin_nonpos_of_max_lt {T t₀ d' : ℝ}
    {g : ℝ → ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hlt : t₀ < T)
    (hmax : ∀ s ∈ Icc 0 T, g s ≤ g t₀)
    (hd : HasDerivWithinAt g d' (Icc 0 T) t₀) : d' ≤ 0 := by
  have h := derivWithin_nonneg_of_min_lt ht₀ hlt (g := fun s => -g s)
    (fun s hs => neg_le_neg (hmax s hs)) hd.neg
  linarith

private lemma hasDerivWithinAt_slice_t {d : ℕ} {T : ℝ}
    {f : E d × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ Set.Icc 0 T))
    (x : E d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    DifferentiableWithinAt ℝ (fun s => f (x, s)) (Icc 0 T) t := by
  have hslice : ContDiffOn ℝ 1 (fun s => f (x, s)) (Icc 0 T) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨trivial, hs⟩
  exact hslice.differentiableOn one_ne_zero t ht

/-! ### Propositions 9.6, 9.7 and Corollary 9.8 (printed p. 86) -/

private lemma congestion_value_lower_bound {d : ℕ} {T γ αbar MuT : ℝ}
    (hT : 0 < T) (hγ1 : 1 ≤ γ)
    {u m : E d × ℝ → ℝ} {uT : E d → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hHJ : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x) +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) ^
          (γ / 2) / (γ * m (x, t) ^ αbar) = 0)
    (huT_eq : ∀ x, u (x, T) = uT x)
    (huT_bdd : ∀ x, |uT x| ≤ MuT) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, -MuT ≤ u (x, t) := by
  intro x t ht
  suffices hε : ∀ ε : ℝ, 0 < ε → -MuT ≤ u (x, t) + ε * (T - t) by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (-MuT - u (x, t)) / (2 * (T + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have h1 := hε ε hε_pos
    have h2 : ε * (T - t) ≤ (-MuT - u (x, t)) / 2 := by
      dsimp only [ε]
      have hTt : T - t ≤ T + 1 := by linarith [ht.1]
      have hnum : 0 < -MuT - u (x, t) := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
      nlinarith
    linarith
  intro ε hε
  let w : E d × ℝ → ℝ := fun z => u z + ε * (T - z.2)
  have hw_cont : ContinuousOn w (Set.univ ×ˢ Icc 0 T) :=
    hu.continuousOn.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd))
  have hw_per : ∀ s ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun y => w (y, s)) :=
    fun s hs k y => by
      dsimp only [w]
      have h := hu_per s hs k y
      dsimp only at h
      rw [h]
  obtain ⟨x₀, t₀, ht₀, hmin⟩ := exists_global_min_cylinder hT hw_cont hw_per
  have ht₀_eq : t₀ = T := by
    by_contra hne
    have hlt : t₀ < T := lt_of_le_of_ne ht₀.2 hne
    have hloc_x : IsLocalMin (fun y => u (y, t₀)) x₀ :=
      Filter.Eventually.of_forall fun y => by
        have h := hmin y t₀ ht₀
        dsimp only [w] at h
        linarith
    have hdu : ∀ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => u (y, t₀)) x₀ = 0 :=
      fun i => by
        have h0 := PDEBase.partialDeriv_eq_zero_of_isLocalMax hloc_x.neg i
        unfold AnalysisBase.Domains.partialDeriv at h0 ⊢
        rw [fderiv_fun_neg] at h0
        simp only [neg_apply, neg_eq_zero] at h0
        exact h0
    have hlap : 0 ≤ ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t₀))) x₀ :=
      PDEBase.sum_partialDeriv_partialDeriv_nonneg_of_isLocalMin (hux t₀ ht₀) hloc_x
    have hd_u : HasDerivWithinAt (fun s => u (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Icc 0 T) t₀) (Icc 0 T) t₀ :=
      (hasDerivWithinAt_slice_t hu x₀ ht₀).hasDerivWithinAt
    have hd_lin : HasDerivWithinAt (fun s => ε * (T - s)) (-ε) (Icc 0 T) t₀ := by
      have h1 : HasDerivAt (fun s : ℝ => ε * (T - s)) (ε * (0 - 1)) t₀ :=
        ((hasDerivAt_const t₀ T).sub (hasDerivAt_id t₀)).const_mul ε
      simpa using h1.hasDerivWithinAt
    have hd_w : HasDerivWithinAt (fun s => w (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Icc 0 T) t₀ + -ε) (Icc 0 T) t₀ :=
      hd_u.add hd_lin
    have hdw_nn : 0 ≤ derivWithin (fun s => u (x₀, s)) (Icc 0 T) t₀ + -ε :=
      derivWithin_nonneg_of_min_lt ht₀ hlt (fun s hs => hmin x₀ s hs) hd_w
    have hhj := hHJ x₀ t₀ ht₀
    simp_rw [hdu] at hhj
    have hγ2_pos : γ / 2 ≠ 0 := by linarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      Real.zero_rpow hγ2_pos, zero_div, add_zero] at hhj
    linarith
  have h1 : w (x₀, t₀) ≤ w (x, t) := hmin x t ht
  rw [ht₀_eq] at h1
  dsimp only [w] at h1
  rw [sub_self, mul_zero, add_zero, huT_eq x₀] at h1
  have h2 : -MuT ≤ uT x₀ := (abs_le.mp (huT_bdd x₀)).1
  linarith

/-- **GPV §9.2.1, Proposition 9.6** (printed p. 86):
For a `C^{2,1}` spatially periodic positive solution `(u, m)` of the time-dependent congestion
MFG system (9.3)–(9.4) on `ℝ^d × [0, T]` with `0 < α < 1`, `1 ≤ γ < 2`, `ᾱ = (γ - 1) * α`,
`∫ m₀ = 1`, and `|u_T| ≤ MuT`, we have `∫ m(x, t) dx = 1` and `-MuT ≤ u(x, t)` for all `x` and
`t ∈ [0, T]`. -/
theorem congestion_mass_and_value_lower_bound {d : ℕ} {T α γ αbar MuT : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ < 2)
    (hαbar : αbar = (γ - 1) * α)
    {u m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {uT m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hHJ : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x) +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) ^
          (γ / 2) / (γ * m (x, t) ^ αbar) = 0)
    (hFP : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    (huT_eq : ∀ x, u (x, T) = uT x)
    (huT_bdd : ∀ x, |uT x| ≤ MuT)
    (hm₀_eq : ∀ x, m (x, 0) = m₀ x)
    (hm₀_mass : (∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x) = 1) :
    (∀ t ∈ Set.Icc 0 T, (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) = 1) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 T, -MuT ≤ u (x, t) := by
  have _ : 0 < α ∧ α < 1 ∧ γ < 2 ∧ αbar = (γ - 1) * α := ⟨hα0, hα1, hγ2, hαbar⟩
  have _ := hm_pos
  refine ⟨fun t ht => ?_,
    congestion_value_lower_bound hT hγ1 hu hux hu_per hHJ huT_eq huT_bdd⟩
  rw [PDEBase.FokkerPlanck.fokker_planck_mass_conservation hT hm hmx hm_per hb hb_per hFP hm₀_eq
    t ht, hm₀_mass]

/-- **GPV §9.2.1, Proposition 9.7** (printed p. 86):
For a `C^{2,1}` spatially periodic solution `(u, m)` of the HJ equation in (9.3) with `m > 0`,
`0 < α < 1`, `1 ≤ γ < 2`, `ᾱ = (γ - 1) * α`, `u(·, T) = u_T`, and `|u_T| ≤ MuT`, we have
`u(x, t) ≤ MuT` for all `x` and `t ∈ [0, T]`. -/
theorem congestion_value_upper_bound {d : ℕ} {T α γ αbar MuT : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ < 2)
    (hαbar : αbar = (γ - 1) * α)
    {u m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {uT : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hHJ : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x) +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) ^
          (γ / 2) / (γ * m (x, t) ^ αbar) = 0)
    (huT_eq : ∀ x, u (x, T) = uT x)
    (huT_bdd : ∀ x, |uT x| ≤ MuT) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u (x, t) ≤ MuT := by
  have _ : 0 < α ∧ α < 1 ∧ γ < 2 ∧ αbar = (γ - 1) * α := ⟨hα0, hα1, hγ2, hαbar⟩
  intro x t ht
  suffices hε : ∀ ε : ℝ, 0 < ε → u (x, t) - ε * (T - t) ≤ MuT by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (u (x, t) - MuT) / (2 * (T + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have h1 := hε ε hε_pos
    have h2 : ε * (T - t) ≤ (u (x, t) - MuT) / 2 := by
      dsimp only [ε]
      have hTt : T - t ≤ T + 1 := by linarith [ht.1]
      have hnum : 0 < u (x, t) - MuT := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
      nlinarith
    linarith
  intro ε hε
  let w : E d × ℝ → ℝ := fun z => u z - ε * (T - z.2)
  have hw_cont : ContinuousOn w (Set.univ ×ˢ Icc 0 T) :=
    hu.continuousOn.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd))
  have hw_per : ∀ s ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun y => w (y, s)) :=
    fun s hs k y => by
      dsimp only [w]
      have h := hu_per s hs k y
      dsimp only at h
      rw [h]
  obtain ⟨x₀, t₀, ht₀, hmax⟩ := exists_global_max_cylinder hT hw_cont hw_per
  have ht₀_eq : t₀ = T := by
    by_contra hne
    have hlt : t₀ < T := lt_of_le_of_ne ht₀.2 hne
    have hloc_x : IsLocalMax (fun y => u (y, t₀)) x₀ :=
      Filter.Eventually.of_forall fun y => by
        have h := hmax y t₀ ht₀
        dsimp only [w] at h
        linarith
    have hlap : (∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t₀))) x₀) ≤ 0 :=
      PDEBase.sum_partialDeriv_partialDeriv_nonpos_of_isLocalMax (hux t₀ ht₀) hloc_x
    have hd_u : HasDerivWithinAt (fun s => u (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Icc 0 T) t₀) (Icc 0 T) t₀ :=
      (hasDerivWithinAt_slice_t hu x₀ ht₀).hasDerivWithinAt
    have hd_lin : HasDerivWithinAt (fun s => ε * (T - s)) (-ε) (Icc 0 T) t₀ := by
      have h1 : HasDerivAt (fun s : ℝ => ε * (T - s)) (ε * (0 - 1)) t₀ :=
        ((hasDerivAt_const t₀ T).sub (hasDerivAt_id t₀)).const_mul ε
      simpa using h1.hasDerivWithinAt
    have hd_w : HasDerivWithinAt (fun s => w (x₀, s))
        (derivWithin (fun s => u (x₀, s)) (Icc 0 T) t₀ - -ε) (Icc 0 T) t₀ :=
      hd_u.sub hd_lin
    have hdw_np : derivWithin (fun s => u (x₀, s)) (Icc 0 T) t₀ - -ε ≤ 0 :=
      derivWithin_nonpos_of_max_lt ht₀ hlt (fun s hs => hmax x₀ s hs) hd_w
    have hnl_nn : 0 ≤
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t₀)) x₀) ^ 2) ^
          (γ / 2) / (γ * m (x₀, t₀) ^ αbar) :=
      div_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        (mul_nonneg (by linarith) (Real.rpow_pos_of_pos (hm_pos x₀ t₀ ht₀) αbar).le)
    have hhj := hHJ x₀ t₀ ht₀
    linarith
  have h1 : w (x, t) ≤ w (x₀, t₀) := hmax x t ht
  rw [ht₀_eq] at h1
  dsimp only [w] at h1
  rw [sub_self, mul_zero, sub_zero, huT_eq x₀] at h1
  have h2 : uT x₀ ≤ MuT := (abs_le.mp (huT_bdd x₀)).2
  linarith

/-- **GPV §9.2.1, Corollary 9.8** (printed p. 86):
For a `C^{2,1}` spatially periodic solution `(u, m)` of the HJ equation in (9.3) with `m > 0`,
`0 < α < 1`, `1 ≤ γ < 2`, `ᾱ = (γ - 1) * α`, `u(·, T) = u_T`, and `|u_T| ≤ MuT`, we have
`|u(x, t)| ≤ MuT` for all `x` and `t ∈ [0, T]`. -/
theorem congestion_value_linfty_bound {d : ℕ} {T α γ αbar MuT : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hγ1 : 1 ≤ γ) (hγ2 : γ < 2)
    (hαbar : αbar = (γ - 1) * α)
    {u m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {uT : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hHJ : ∀ x, ∀ t ∈ Set.Icc 0 T,
      -derivWithin (fun s => u (x, s)) (Set.Icc 0 T) t -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x) +
        (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x) ^ 2) ^
          (γ / 2) / (γ * m (x, t) ^ αbar) = 0)
    (huT_eq : ∀ x, u (x, T) = uT x)
    (huT_bdd : ∀ x, |uT x| ≤ MuT) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, |u (x, t)| ≤ MuT := by
  have hlo := congestion_value_lower_bound hT hγ1 hu hux hu_per hHJ huT_eq huT_bdd
  have hhi := congestion_value_upper_bound hT hα0 hα1 hγ1 hγ2 hαbar hu hux hu_per hm_pos hHJ
    huT_eq huT_bdd
  intro x t ht
  exact abs_le.mpr ⟨hlo x t ht, hhi x t ht⟩

end MFG.TimeDependentExistence
