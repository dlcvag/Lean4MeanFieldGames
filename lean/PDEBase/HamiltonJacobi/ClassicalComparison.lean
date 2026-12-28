/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.EuclideanCell

/-!
# Classical Comparison Principle for Viscous Hamilton–Jacobi Equations on the Torus

This module proves the classical comparison principle (Proposition 3.1) and resulting uniqueness
from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (Springer,
2016, Chapter 3, §3.1, printed p. 19), for spatially periodic sub- and supersolutions on the
torus model `AnalysisBase.Domains` over `[0, T]` (`0 < T`) with viscosity `0 ≤ ε`:

* `viscous_hj_classical_comparison_timeDependent`: comparison principle on `ℝ^d × [0, T]` for
  classical sub- and supersolutions on `(0, T)` with arbitrary time-dependent Hamiltonian
  `H(x, t, p)` and `0 ≤ ε`, proved via the singular time barrier `u(x, t) - v(x, t) + δ / t`.
* `viscous_hj_classical_comparison`: Proposition 3.1 (printed p. 19) for autonomous Hamiltonians
  `H(x, p)` and sub- and supersolutions (3.3)–(3.4) on `[0, T)`.
* `viscous_hj_classical_uniqueness`: uniqueness of classical spatially periodic solutions to the
  terminal-value equation `-u_t + H(x, t, Du) = ε Δu` with given terminal datum at `t = T`.

Because `u - v` is differentiable and attains its spatial minimum at some point of the compact
unit cube `[0, 1]^d` by periodicity, Fermat's theorem equates `Du` and `Dv` at the minimum point,
so no continuity, convexity, or Lipschitz hypothesis on `H` is required, and `0 ≤ ε` covers both
second-order (`ε > 0`) and first-order (`ε = 0`) classical sub- and supersolutions simultaneously.
No `structure` for classical solutions and no new public definitions are introduced.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains (exists_periodic_shift_mem_closedCell partialDeriv_eq_zero_of_forall_le)

/-! ### Private periodic cell and extremum calculus helpers -/

private theorem isCompact_closedCell (d : ℕ) :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have himg : (WithLp.toLp 2) '' K =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      exact hz i trivial
    · intro hy
      exact ⟨WithLp.ofLp y, fun i _ => hy i, rfl⟩
  rw [← himg]
  exact hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous

private theorem partialDeriv_sub_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    AnalysisBase.Domains.partialDeriv i (fun y => f y - g y) x =
      AnalysisBase.Domains.partialDeriv i f x - AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  rw [fderiv_fun_sub (hf x) (hg x), sub_apply]

private theorem partialDeriv_partialDeriv_sub_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    AnalysisBase.Domains.partialDeriv i
        (AnalysisBase.Domains.partialDeriv i (fun y => f y - g y)) x =
      AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i f) x -
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x := by
  have h1 : AnalysisBase.Domains.partialDeriv i (fun y => f y - g y) =
      fun y => AnalysisBase.Domains.partialDeriv i f y -
        AnalysisBase.Domains.partialDeriv i g y := by
    funext y
    exact partialDeriv_sub_eq (hf.differentiable (by decide)) (hg.differentiable (by decide)) i y
  have hdf : Differentiable ℝ (AnalysisBase.Domains.partialDeriv i f) :=
    ((hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable (by decide)
  have hdg : Differentiable ℝ (AnalysisBase.Domains.partialDeriv i g) :=
    ((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable (by decide)
  rw [h1]
  exact partialDeriv_sub_eq hdf hdg i x

private theorem partialDeriv_partialDeriv_nonneg_of_forall_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiff ℝ 2 g) (hmin : ∀ y, g x₀ ≤ g y) (i : Fin d) :
    0 ≤ AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x₀ := by
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let φ : ℝ → ℝ := fun r => g (x₀ + r • e_i)
  let φ' : ℝ → ℝ := fun r => AnalysisBase.Domains.partialDeriv i g (x₀ + r • e_i)
  let φ'' : ℝ → ℝ := fun r =>
    AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) (x₀ + r • e_i)
  have hline : ∀ r : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • e_i) e_i r := fun r => by
    have h0 : HasDerivAt (fun s : ℝ => x₀ + s • e_i) ((1 : ℝ) • e_i) r :=
      ((hasDerivAt_id r).smul_const e_i).const_add x₀
    rw [one_smul] at h0
    exact h0
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r => by
    have hd0 : DifferentiableAt ℝ g (x₀ + r • e_i) :=
      hg.differentiable (by decide) (x₀ + r • e_i)
    exact hd0.hasFDerivAt.comp_hasDerivAt r (hline r)
  have hdg_cd : ContDiff ℝ 1 (AnalysisBase.Domains.partialDeriv i g) :=
    (hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hφ'_deriv : ∀ r : ℝ, HasDerivAt φ' (φ'' r) r := fun r => by
    have hd1 : DifferentiableAt ℝ (AnalysisBase.Domains.partialDeriv i g) (x₀ + r • e_i) :=
      hdg_cd.differentiable (by decide) (x₀ + r • e_i)
    exact hd1.hasFDerivAt.comp_hasDerivAt r (hline r)
  have hφ''_cont : Continuous φ'' := by
    have hcont2 : Continuous
        (AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g)) :=
      (hdg_cd.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hcont2.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ'0 : φ' 0 = 0 := by
    simp only [φ', zero_smul, add_zero]
    exact partialDeriv_eq_zero_of_forall_le hmin i
  by_contra hneg
  push Not at hneg
  have hφ''0 : φ'' 0 < 0 := by
    simpa [φ'', zero_smul, add_zero] using hneg
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), φ'' r < 0 :=
    hφ''_cont.continuousAt.eventually (Iio_mem_nhds hφ''0)
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : ∀ r ∈ Ioo (-η) η, dist r 0 < η := fun r hr => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hr
  have hanti' : StrictAntiOn φ' (Ioo (-η) η) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun r _ => (hφ'_deriv r).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    rw [(hφ'_deriv r).deriv]
    exact hall (hmem r hr)
  have hneg' : ∀ r ∈ Ioo 0 η, φ' r < 0 := fun r hr => by
    have hlt := hanti' ⟨by linarith, hη⟩ ⟨by linarith [hr.1], hr.2⟩ hr.1
    rwa [hφ'0] at hlt
  have hanti : StrictAntiOn φ (Ico 0 η) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (fun r _ => (hφ_deriv r).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ico] at hr
    rw [(hφ_deriv r).deriv]
    exact hneg' r hr
  have hlt : φ (η / 2) < φ 0 :=
    hanti ⟨le_rfl, hη⟩ ⟨by positivity, by linarith⟩ (by positivity)
  have hge : φ 0 ≤ φ (η / 2) := by
    simpa [φ] using hmin (x₀ + (η / 2) • e_i)
  linarith

/-! ### Public comparison and uniqueness theorems -/

/-- **Classical comparison principle for time-dependent Hamilton–Jacobi equations on the torus**
(GPV, Chapter 3, §3.1, Proposition 3.1, printed p. 19; time-dependent form applied in Remark 5.3,
p. 52, Proposition 6.2, p. 62, and Propositions 9.6–9.7, p. 86). Let `0 < T` and `0 ≤ ε`, and let
`u, v` be continuous on `ℝ^d × [0, T]`, spatially `ℤ^d`-periodic on `[0, T]`, `C²` in `x` on
`(0, T)`, and differentiable in `t` on `ℝ^d × (0, T)`. If
`-v_t + H(x, t, Dv) - ε Δv ≤ -u_t + H(x, t, Du) - ε Δu` on `ℝ^d × (0, T)` and `v(x, T) ≤ u(x, T)`
for all `x`, then `v(x, t) ≤ u(x, t)` for all `x` and all `t ∈ [0, T]`.

In contrast to the source's manifold notation on `𝕋^d × [0, T)`, periodicity and classical
derivatives are stated explicitly on `EuclideanSpace ℝ (Fin d) × ℝ` so that `partialDeriv` and
`deriv` are never evaluated outside their domain of differentiability; `0 ≤ ε` covers both viscous
(`ε > 0`) and first-order (`ε = 0`) classical sub- and supersolutions via the same `δ / t`
barrier, and `H` is permitted to depend on `t` as well as `(x, p)`. -/
theorem viscous_hj_classical_comparison_timeDependent {d : ℕ} {T ε : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (x, t)))
    (hux : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hvx : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hut : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => u (x, s)) t)
    (hvt : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => v (x, s)) t)
    (hpde : ∀ x, ∀ t ∈ Set.Ioo 0 T,
      -deriv (fun s => v (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t))) x ≤
      -deriv (fun s => u (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (hT_le : ∀ x, v (x, T) ≤ u (x, T)) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, v (x, t) ≤ u (x, t) := by
  let Ccell : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Icc (0 : ℝ) 1}
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Ccell ×ˢ Icc 0 T
  have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, T), fun _ => ⟨by simp, by simp⟩, hT.le, le_rfl⟩
  have hK_sub : K ⊆ univ ×ˢ Icc 0 T := fun _ hp => ⟨trivial, hp.2⟩
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn ((hu_cont.sub hv_cont).mono hK_sub)
  have hbound : ∀ y, ∀ s ∈ Icc 0 T, |u (y, s) - v (y, s)| ≤ M := by
    intro y s hs
    obtain ⟨k, hyk⟩ := exists_periodic_shift_mem_closedCell y
    have hmem : (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) ∈ K := ⟨hyk, hs⟩
    have hnorm := hM _ hmem
    rw [Real.norm_eq_abs] at hnorm
    change |u (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) -
      v (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s)| ≤ M at hnorm
    have hu_eq : u (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) = u (y, s) := hu_per s hs k y
    have hv_eq : v (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) = v (y, s) := hv_per s hs k y
    rwa [hu_eq, hv_eq] at hnorm
  have h_pos_time : ∀ x, ∀ t ∈ Ioc 0 T, v (x, t) ≤ u (x, t) := by
    intro x t ht
    by_contra hlt_uv
    push Not at hlt_uv
    let δ : ℝ := (v (x, t) - u (x, t)) * t / 2
    have hδ_pos : 0 < δ := by
      have hsub_pos : 0 < v (x, t) - u (x, t) := sub_pos.mpr hlt_uv
      exact div_pos (mul_pos hsub_pos ht.1) two_pos
    let τ : ℝ := min (t / 2) (δ / (2 * (|M| + 1)))
    have hdenom_pos : 0 < 2 * (|M| + 1) := by positivity
    have hτ_pos : 0 < τ := lt_min (half_pos ht.1) (div_pos hδ_pos hdenom_pos)
    have hτ_le_t : τ ≤ t := (min_le_left _ _).trans (by linarith [ht.1])
    have hτ_le_T : τ ≤ T := hτ_le_t.trans ht.2
    let Kτ : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Ccell ×ˢ Icc τ T
    have hKτ_comp : IsCompact Kτ := (isCompact_closedCell d).prod isCompact_Icc
    have hKτ_ne : Kτ.Nonempty := ⟨(0, T), fun _ => ⟨by simp, by simp⟩, hτ_le_T, le_rfl⟩
    have hKτ_sub : Kτ ⊆ Set.univ ×ˢ Icc 0 T := fun _ hp =>
      ⟨trivial, hτ_pos.le.trans hp.2.1, hp.2.2⟩
    let w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p => u p - v p + δ / p.2
    have hw_cont : ContinuousOn w Kτ := by
      have hdiv_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => δ / p.2) Kτ :=
        continuousOn_const.div continuous_snd.continuousOn fun p hp =>
          ne_of_gt (lt_of_lt_of_le hτ_pos hp.2.1)
      exact ((hu_cont.sub hv_cont).mono hKτ_sub).add hdiv_cont
    obtain ⟨⟨x₀, t₀⟩, hxt₀_Kτ, hxt₀_min_Kτ⟩ := hKτ_comp.exists_isMinOn hKτ_ne hw_cont
    have hxt₀_min : ∀ y, ∀ s ∈ Icc τ T, w (x₀, t₀) ≤ w (y, s) := by
      intro y s hs
      have hs0 : s ∈ Icc 0 T := ⟨hτ_pos.le.trans hs.1, hs.2⟩
      obtain ⟨k, hyk⟩ := exists_periodic_shift_mem_closedCell y
      have hmem : (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) ∈ Kτ := ⟨hyk, hs⟩
      have hle : w (x₀, t₀) ≤ w (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) := hxt₀_min_Kτ hmem
      have hu_eq : u (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) = u (y, s) := hu_per s hs0 k y
      have hv_eq : v (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) = v (y, s) := hv_per s hs0 k y
      dsimp only [w] at hle ⊢
      rwa [hu_eq, hv_eq] at hle
    have hw_xt_neg : w (x, t) < 0 := by
      have hdiv_eq : δ / t = (v (x, t) - u (x, t)) / 2 := by
        dsimp only [δ]
        field_simp [ht.1.ne']
      dsimp only [w]
      rw [hdiv_eq]
      linarith
    have hw_min_neg : w (x₀, t₀) < 0 :=
      (hxt₀_min x t ⟨hτ_le_t, ht.2⟩).trans_lt hw_xt_neg
    have ht₀_ne_T : t₀ ≠ T := by
      intro hT_eq0
      rw [hT_eq0] at hw_min_neg
      have hT_nonneg : 0 ≤ u (x₀, T) - v (x₀, T) := sub_nonneg.mpr (hT_le x₀)
      have hδT_pos : 0 < δ / T := div_pos hδ_pos hT
      dsimp only [w] at hw_min_neg
      linarith
    have ht₀_ne_τ : t₀ ≠ τ := by
      intro hτ_eq0
      rw [hτ_eq0] at hw_min_neg
      have hτ_bound : τ ≤ δ / (2 * (|M| + 1)) := min_le_right _ _
      have hmul_le : τ * (2 * (|M| + 1)) ≤ δ := (le_div_iff₀ hdenom_pos).mp hτ_bound
      have h2M_le_div : 2 * (|M| + 1) ≤ δ / τ := by
        rw [le_div_iff₀ hτ_pos]
        linarith
      have huv_ge : -|M| ≤ u (x₀, τ) - v (x₀, τ) := by
        have habs := hbound x₀ τ ⟨hτ_pos.le, hτ_le_T⟩
        exact (neg_le_neg (le_abs_self M)).trans (neg_le_of_abs_le habs)
      dsimp only [w] at hw_min_neg
      linarith
    have ht₀_Ioo_τT : t₀ ∈ Ioo τ T :=
      ⟨lt_of_le_of_ne hxt₀_Kτ.2.1 ht₀_ne_τ.symm, lt_of_le_of_ne hxt₀_Kτ.2.2 ht₀_ne_T⟩
    have ht₀_Ioo : t₀ ∈ Ioo 0 T := ⟨hτ_pos.trans ht₀_Ioo_τT.1, ht₀_Ioo_τT.2⟩
    have hg_min : ∀ y, u (x₀, t₀) - v (x₀, t₀) ≤ u (y, t₀) - v (y, t₀) := by
      intro y
      have hle := hxt₀_min y t₀ hxt₀_Kτ.2
      dsimp only [w] at hle
      linarith
    have hu_c2 : ContDiff ℝ 2 (fun y => u (y, t₀)) := hux t₀ ht₀_Ioo
    have hv_c2 : ContDiff ℝ 2 (fun y => v (y, t₀)) := hvx t₀ ht₀_Ioo
    have hgrad_eq :
        WithLp.toLp 2 (fun i => AnalysisBase.Domains.partialDeriv i (fun y => u (y, t₀)) x₀) =
          WithLp.toLp 2 (fun i =>
            AnalysisBase.Domains.partialDeriv i (fun y => v (y, t₀)) x₀) := by
      congr 1
      funext i
      have h0 := partialDeriv_eq_zero_of_forall_le (g := fun y => u (y, t₀) - v (y, t₀)) hg_min i
      rw [partialDeriv_sub_eq (hu_c2.differentiable (by decide))
        (hv_c2.differentiable (by decide)) i x₀] at h0
      exact sub_eq_zero.mp h0
    have hlap_ge :
        (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t₀))) x₀) ≤
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t₀))) x₀ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hnn := partialDeriv_partialDeriv_nonneg_of_forall_le
        (g := fun y => u (y, t₀) - v (y, t₀)) (hu_c2.sub hv_c2) hg_min i
      rw [partialDeriv_partialDeriv_sub_eq hu_c2 hv_c2 i x₀] at hnn
      linarith
    have hε_lap_le :
        ε * (∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t₀))) x₀) ≤
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t₀))) x₀ :=
      mul_le_mul_of_nonneg_left hlap_ge hε
    have ht_localMin : IsLocalMin (fun s => w (x₀, s)) t₀ :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht₀_Ioo_τT.1 ht₀_Ioo_τT.2) fun s hs =>
        hxt₀_min x₀ s ⟨hs.1.le, hs.2.le⟩
    have hdiv_deriv : HasDerivAt (fun s : ℝ => δ / s) (-(δ / t₀ ^ 2)) t₀ :=
      ((hasDerivAt_const t₀ δ).div (hasDerivAt_id t₀) ht₀_Ioo.1.ne').congr_deriv
        (by simp only [id_eq]; ring)
    have hw_deriv : HasDerivAt (fun s => w (x₀, s))
        (deriv (fun s => u (x₀, s)) t₀ - deriv (fun s => v (x₀, s)) t₀ + -(δ / t₀ ^ 2)) t₀ :=
      (((hut x₀ t₀ ht₀_Ioo).hasDerivAt).sub ((hvt x₀ t₀ ht₀_Ioo).hasDerivAt)).add hdiv_deriv
    have hdt_zero := ht_localMin.hasDerivAt_eq_zero hw_deriv
    have hδ_t0_pos : 0 < δ / t₀ ^ 2 := div_pos hδ_pos (sq_pos_of_pos ht₀_Ioo.1)
    have hpde0 := hpde x₀ t₀ ht₀_Ioo
    rw [hgrad_eq] at hpde0
    linarith
  intro x t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · let φ : ℝ → ℝ := fun s => v (x, s) - u (x, s)
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      (hv_cont.sub hu_cont).comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨trivial, hs⟩
    by_contra hlt0
    push Not at hlt0
    have hφ0_pos : 0 < φ 0 := sub_pos.mpr hlt0
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hφ_cont 0 h0_mem (φ 0) hφ0_pos
    let s : ℝ := min (T / 2) (r / 2)
    have hs_pos : 0 < s := lt_min (half_pos hT) (half_pos hr_pos)
    have hs_le_T : s ≤ T := (min_le_left _ _).trans (by linarith)
    have hs_dist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hdist_lt : dist (φ s) (φ 0) < φ 0 := hr s ⟨hs_pos.le, hs_le_T⟩ hs_dist
    rw [Real.dist_eq, abs_lt] at hdist_lt
    have hφs_nonpos : φ s ≤ 0 := sub_nonpos.mpr (h_pos_time x s ⟨hs_pos, hs_le_T⟩)
    linarith
  · exact h_pos_time x t ⟨ht_pos, ht.2⟩

/-- **Classical comparison principle for viscous Hamilton–Jacobi equations on the torus**
(GPV, Chapter 3, §3.1, Proposition 3.1, printed p. 19, equations (3.3)–(3.4)). Let `0 < T` and
`0 ≤ ε`, let `H : ℝ^d × ℝ^d → ℝ`, and let `u, v` be continuous on `ℝ^d × [0, T]`, spatially
`ℤ^d`-periodic on `[0, T]`, `C²` in `x` on `[0, T)`, and differentiable in `t` within `[0, T)` on
`ℝ^d × [0, T)`. If `u` satisfies the supersolution inequality
`-u_t + H(x, Du) - ε Δu ≥ 0` on `ℝ^d × [0, T)`, `v` satisfies the subsolution inequality
`-v_t + H(x, Dv) - ε Δv ≤ 0` on `ℝ^d × [0, T)`, and `v(x, T) ≤ u(x, T)` for all `x`, then
`v(x, t) ≤ u(x, t)` for all `x` and all `t ∈ [0, T]`.

See `viscous_hj_classical_comparison_timeDependent` for how the periodic Euclidean formulation and
explicit differentiability hypotheses represent Proposition 3.1 without vacuous derivatives. -/
theorem viscous_hj_classical_comparison {d : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (x, t)))
    (hux : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hvx : ∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hut : ∀ x, ∀ t ∈ Set.Ico 0 T,
      DifferentiableWithinAt ℝ (fun s => u (x, s)) (Set.Ico 0 T) t)
    (hvt : ∀ x, ∀ t ∈ Set.Ico 0 T,
      DifferentiableWithinAt ℝ (fun s => v (x, s)) (Set.Ico 0 T) t)
    (hsup : ∀ x, ∀ t ∈ Set.Ico 0 T,
      0 ≤ -derivWithin (fun s => u (x, s)) (Set.Ico 0 T) t +
        H x (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (hsub : ∀ x, ∀ t ∈ Set.Ico 0 T,
      -derivWithin (fun s => v (x, s)) (Set.Ico 0 T) t +
        H x (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x)) -
        ε * ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t))) x ≤ 0)
    (hT_le : ∀ x, v (x, T) ≤ u (x, T)) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, v (x, t) ≤ u (x, t) := by
  refine viscous_hj_classical_comparison_timeDependent hT hε (fun x _ p => H x p)
    hu_cont hv_cont hu_per hv_per
    (fun t ht => hux t (Ioo_subset_Ico_self ht))
    (fun t ht => hvx t (Ioo_subset_Ico_self ht))
    (fun x t ht => (hut x t (Ioo_subset_Ico_self ht)).differentiableAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self))
    (fun x t ht => (hvt x t (Ioo_subset_Ico_self ht)).differentiableAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self))
    (fun x t ht => ?_) hT_le
  have hmem : Set.Ico (0 : ℝ) T ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self
  have hsup0 := hsup x t (Ioo_subset_Ico_self ht)
  have hsub0 := hsub x t (Ioo_subset_Ico_self ht)
  rw [derivWithin_of_mem_nhds hmem] at hsup0 hsub0
  linarith

/-- **Uniqueness of classical solutions to viscous Hamilton–Jacobi equations on the torus**
(corollary of GPV, Chapter 3, §3.1, Proposition 3.1 for equation (3.1), printed p. 19). Two
continuous spatially `ℤ^d`-periodic functions `u, v` on `ℝ^d × [0, T]` (`0 < T`, `0 ≤ ε`) that
are `C²` in `x` and differentiable in `t` on `ℝ^d × (0, T)`, solve
`-w_t + H(x, t, Dw) = ε Δw` on `ℝ^d × (0, T)`, and agree at terminal time `t = T` coincide
everywhere on `ℝ^d × [0, T]`. -/
theorem viscous_hj_classical_uniqueness {d : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn v (Set.univ ×ˢ Set.Icc 0 T))
    (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => u (x, t)))
    (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => v (x, t)))
    (hux : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => u (x, t)))
    (hvx : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun x => v (x, t)))
    (hut : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => u (x, s)) t)
    (hvt : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s => v (x, s)) t)
    (hu_eq : ∀ x, ∀ t ∈ Set.Ioo 0 T,
      -deriv (fun s => u (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => u (y, t)) x)) =
      ε * ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => u (y, t))) x)
    (hv_eq : ∀ x, ∀ t ∈ Set.Ioo 0 T,
      -deriv (fun s => v (x, s)) t +
        H x t (WithLp.toLp 2 (fun i =>
          AnalysisBase.Domains.partialDeriv i (fun y => v (y, t)) x)) =
      ε * ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => v (y, t))) x)
    (hT_eq : ∀ x, u (x, T) = v (x, T)) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u (x, t) = v (x, t) := by
  have hv_le_u := viscous_hj_classical_comparison_timeDependent hT hε H
    hu_cont hv_cont hu_per hv_per hux hvx hut hvt
    (fun x t ht => by linarith [hu_eq x t ht, hv_eq x t ht])
    (fun x => (hT_eq x).ge)
  have hu_le_v := viscous_hj_classical_comparison_timeDependent hT hε H
    hv_cont hu_cont hv_per hu_per hvx hux hvt hut
    (fun x t ht => by linarith [hu_eq x t ht, hv_eq x t ht])
    (fun x => (hT_eq x).le)
  exact fun x t ht => le_antisymm (hu_le_v x t ht) (hv_le_u x t ht)

end PDEBase.HamiltonJacobi

end
