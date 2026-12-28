/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Domains.BoxIntegrationByParts
import PDEBase.FokkerPlanck.RelativeEntropy
import AnalysisBase.Domains.TorusCellCalculus
import PDEBase.FokkerPlanck.CellSlices

/-!
# Relative Entropy Integral Identity and `L^q` Estimates for Fokker–Planck

This module formalizes Lemma 4.23 (equation (4.37), printed p. 47), Lemma 4.24 (equations
(4.38)–(4.42), printed p. 47), and Corollary 4.25 (printed p. 47) from Gomes, Pimentel, and
Voskanyan, *Regularity Theory for Mean-Field Game Systems* (Springer, 2016), Chapter 4, §4.5:

* `relativeEntropy_rpow_integral_identity`: Lemma 4.23, integrated form over `[0, t]` of
  `(d/dt) ∫ θ^p m dx = -(4 (p - 1) / p) ∫ |D(θ^(p/2))|² m dx`.
* `relativeEntropy_rpow_integral_le`: non-increasingness of `∫ θ^p m dx` for `p > 1`.
* `relativeEntropy_interpolation_le`: Lemma 4.24, `∫ ρ^q ≤ ∫ θ^p m + ∫ m^r` for
  `0 < a < 1`, `1 < q`, `p = q / a`, `r = (q - a) / (1 - a)`.
* `relativeEntropy_rho_lp_bound`: Corollary 4.25, uniform `L^q` bound on `ρ` from initial
  relative entropy and `L^∞([0, T], L^r(𝕋^d))` bound on `m`.
-/

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology
open AnalysisBase.Sobolev.CylinderGreen (integral_partialDeriv_eq_zero_c1)
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell contDiff_one_partialDeriv)
open PDEBase.FokkerPlanck.CellSlices
  (contDiff_slice_x contDiffOn_slice_t hasDerivWithinAt_slice_t_eq continuousOn_derivWithin_slice_t)

namespace PDEBase.FokkerPlanck

private abbrev E' (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma partialDeriv_mul' {d : ℕ} {f g : E' d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) (x : E' d) :
    AnalysisBase.Domains.partialDeriv i (fun y => f y * g y) x =
      AnalysisBase.Domains.partialDeriv i f x * g x +
        f x * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_partialDeriv_mul' {d : ℕ} {f g : E' d → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i : Fin d) (x : E' d) :
    AnalysisBase.Domains.partialDeriv i
        (fun y => AnalysisBase.Domains.partialDeriv i (fun z => f z * g z) y) x =
      AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i f) x * g x +
        2 * AnalysisBase.Domains.partialDeriv i f x * AnalysisBase.Domains.partialDeriv i g x +
        f x * AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfun : (fun y => AnalysisBase.Domains.partialDeriv i (fun z => f z * g z) y) =
      fun y => AnalysisBase.Domains.partialDeriv i f y * g y +
        f y * AnalysisBase.Domains.partialDeriv i g y :=
    funext fun y => partialDeriv_mul' hf1 hg1 i y
  rw [hfun]
  have hdf : Differentiable ℝ (AnalysisBase.Domains.partialDeriv i f) :=
    (contDiff_one_partialDeriv hf i).differentiable one_ne_zero
  have hdg : Differentiable ℝ (AnalysisBase.Domains.partialDeriv i g) :=
    (contDiff_one_partialDeriv hg i).differentiable one_ne_zero
  have hadd : AnalysisBase.Domains.partialDeriv i
      (fun y => AnalysisBase.Domains.partialDeriv i f y * g y +
        f y * AnalysisBase.Domains.partialDeriv i g y) x =
      AnalysisBase.Domains.partialDeriv i
        (fun y => AnalysisBase.Domains.partialDeriv i f y * g y) x +
      AnalysisBase.Domains.partialDeriv i
        (fun y => f y * AnalysisBase.Domains.partialDeriv i g y) x := by
    have h := fderiv_fun_add ((hdf x).mul (hg1 x)) ((hf1 x).mul (hdg x))
    exact congr_arg (fun L => L (EuclideanSpace.single i 1)) h
  rw [hadd, partialDeriv_mul' hdf hg1 i x, partialDeriv_mul' hf1 hdg i x]
  ring

private lemma partialDeriv_rpow_half {d : ℕ} {g : E' d → ℝ} {p : ℝ}
    (hg : Differentiable ℝ g) (hg_pos : ∀ y, 0 < g y) (i : Fin d) (x : E' d) :
    AnalysisBase.Domains.partialDeriv i (fun y => (g y) ^ (p / 2)) x =
      (p / 2) * (g x) ^ (p / 2 - 1) * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  have hd : HasDerivAt (fun z : ℝ => z ^ (p / 2)) ((p / 2) * (g x) ^ (p / 2 - 1)) (g x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hg_pos x).ne')
  have hc := hd.comp_hasFDerivAt x (hg x).hasFDerivAt
  have hf' : fderiv ℝ (fun y => (g y) ^ (p / 2)) x =
      ((p / 2) * (g x) ^ (p / 2 - 1)) • fderiv ℝ g x := hc.fderiv
  rw [hf']
  simp [smul_eq_mul]

private lemma contDiffOn_rpow_of_pos {d : ℕ} {T q : ℝ} {k : WithTop ℕ∞}
    {f : E' d × ℝ → ℝ} (hf : ContDiffOn ℝ k f (univ ×ˢ Icc 0 T))
    (hf_pos : ∀ x, ∀ t ∈ Icc 0 T, 0 < f (x, t)) :
    ContDiffOn ℝ k (fun z => (f z) ^ q) (univ ×ˢ Icc 0 T) := by
  intro z hz
  have hpos : 0 < f z := hf_pos z.1 z.2 hz.2
  have hr : ContDiffAt ℝ k (fun w : ℝ => w ^ q) (f z) :=
    Real.contDiffAt_rpow_const_of_ne hpos.ne'
  exact hr.comp_contDiffWithinAt z (hf z hz)

/-- **GPV Lemma 4.23, equation (4.37)** (printed p. 47):
For spatially periodic `C²` solutions `m > 0`, `ρ = θ m` (`θ > 0`) of the Fokker–Planck equation
on `ℝ^d × [0, T]` and `p > 1`, the relative entropy `∫ θ^p m dx` satisfies
`∫ θ(x, t)^p m(x, t) dx - ∫ θ(x, 0)^p m(x, 0) dx =
-(4 (p - 1) / p) ∫_0^t ∫ |D(θ^(p/2))|² m dx ds`. -/
theorem relativeEntropy_rpow_integral_identity {d : ℕ} {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
    (hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
    (hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
    (hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, t)) ^ p * m (x, t)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, 0)) ^ p * m (x, 0)) =
      -(4 * (p - 1) / p) *
        ∫ s in Set.Ioc 0 t,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d,
              (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
              m (x, s) := by
  have hp0 : p ≠ 0 := by linarith
  let θp : E' d × ℝ → ℝ := fun z => (θ z) ^ p
  let g : E' d × ℝ → ℝ := fun z => θp z * m z
  have hθp_cd2 : ContDiffOn ℝ 2 θp (univ ×ˢ Icc 0 T) := contDiffOn_rpow_of_pos hθ hθ_pos
  have hg_cd2 : ContDiffOn ℝ 2 g (univ ×ˢ Icc 0 T) := hθp_cd2.mul hm
  have hg_cd1 : ContDiffOn ℝ 1 g (univ ×ˢ Icc 0 T) := hg_cd2.of_le (by norm_num)
  have hθp_pde :=
    relativeEntropy_theta_rpow_pde (p := p) hT hm hθ hb hm_pos hθ_pos hρ_eq hm_pde hρ_pde
  -- Spatial integral of g_t at each fixed s ∈ [0, T]
  have hslice_int : ∀ s ∈ Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        derivWithin (fun τ => g (x, τ)) (Icc 0 T) s) =
      -(4 * (p - 1) / p) *
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d,
            (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
            m (x, s) := by
    intro s hs
    have hm_x : ContDiff ℝ 2 (fun y => m (y, s)) := contDiff_slice_x hm hs
    have hθ_x : ContDiff ℝ 2 (fun y => θ (y, s)) := contDiff_slice_x hθ hs
    have hθp_x : ContDiff ℝ 2 (fun y => θp (y, s)) := contDiff_slice_x hθp_cd2 hs
    have hg_x : ContDiff ℝ 2 (fun y => g (y, s)) := contDiff_slice_x hg_cd2 hs
    have hb_x : ContDiff ℝ 1 (fun y => b (y, s)) := contDiff_slice_x hb hs
    -- Pointwise identity for g_t(x, s)
    have hpt : ∀ x : E' d,
        derivWithin (fun τ => g (x, τ)) (Icc 0 T) s =
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (fun y => AnalysisBase.Domains.partialDeriv i (fun z => g (z, s)) y) x) -
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (fun y => b (y, s) i * g (y, s)) x) -
          (4 * (p - 1) / p) *
            ((∑ i : Fin d,
              (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
              m (x, s)) := by
      intro x
      have hgt : derivWithin (fun τ => g (x, τ)) (Icc 0 T) s =
          derivWithin (fun τ => θp (x, τ)) (Icc 0 T) s * m (x, s) +
            θp (x, s) * derivWithin (fun τ => m (x, τ)) (Icc 0 T) s := by
        have h1 : DifferentiableWithinAt ℝ (fun τ => θp (x, τ)) (Icc 0 T) s :=
          ((contDiffOn_slice_t hθp_cd2 x).of_le (by norm_num)).differentiableOn one_ne_zero s hs
        have h2 : DifferentiableWithinAt ℝ (fun τ => m (x, τ)) (Icc 0 T) s :=
          ((contDiffOn_slice_t hm x).of_le (by norm_num)).differentiableOn one_ne_zero s hs
        exact (h1.hasDerivWithinAt.mul h2.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT s hs)
      have hdiv_g : ∀ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * g (y, s)) x =
            AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x * θp (x, s) +
              b (x, s) i * m (x, s) *
                AnalysisBase.Domains.partialDeriv i (fun y => θp (y, s)) x := by
        intro i
        have hfun : (fun y => b (y, s) i * g (y, s)) =
            fun y => (b (y, s) i * m (y, s)) * θp (y, s) := by
          ext y; dsimp only [g]; ring
        rw [hfun]
        have hbm : Differentiable ℝ (fun y => b (y, s) i * m (y, s)) :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb_x).differentiable one_ne_zero).mul
            (hm_x.differentiable (by norm_num))
        exact partialDeriv_mul' hbm (hθp_x.differentiable (by norm_num)) i x
      have hlap_g : ∀ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
              (fun y => AnalysisBase.Domains.partialDeriv i (fun z => g (z, s)) y) x =
            AnalysisBase.Domains.partialDeriv i
                (fun y => AnalysisBase.Domains.partialDeriv i (fun z => θp (z, s)) y) x * m (x, s) +
              2 * AnalysisBase.Domains.partialDeriv i (fun y => θp (y, s)) x *
                AnalysisBase.Domains.partialDeriv i (fun y => m (y, s)) x +
              θp (x, s) * AnalysisBase.Domains.partialDeriv i
                (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, s)) y) x :=
        fun i => partialDeriv_partialDeriv_mul' hθp_x hm_x i x
      have hdiss :
          (4 * (p - 1) / p) *
            ((∑ i : Fin d,
              (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
              m (x, s)) =
          p * (p - 1) * (θ (x, s)) ^ (p - 2) *
            (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, s)) x) ^ 2) *
            m (x, s) := by
        have hterm : ∀ i : Fin d,
            (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2 =
              (p ^ 2 / 4) * (θ (x, s)) ^ (p - 2) *
                (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, s)) x) ^ 2 := by
          intro i
          rw [partialDeriv_rpow_half (hθ_x.differentiable (by norm_num))
            (fun y => hθ_pos y s hs) i x]
          have hpow : ((θ (x, s)) ^ (p / 2 - 1)) ^ 2 = (θ (x, s)) ^ (p - 2) := by
            rw [sq, ← Real.rpow_add (hθ_pos x s hs)]
            congr 1; ring
          calc ((p / 2) * (θ (x, s)) ^ (p / 2 - 1) *
                AnalysisBase.Domains.partialDeriv i (fun y => θ (y, s)) x) ^ 2
              = (p ^ 2 / 4) * ((θ (x, s)) ^ (p / 2 - 1)) ^ 2 *
                  (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, s)) x) ^ 2 := by ring
            _ = (p ^ 2 / 4) * (θ (x, s)) ^ (p - 2) *
                  (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, s)) x) ^ 2 := by rw [hpow]
        simp_rw [hterm, ← Finset.mul_sum]
        field_simp [hp0]
      have hm0 : m (x, s) ≠ 0 := (hm_pos x s hs).ne'
      have hdrift_mul :
          (∑ i : Fin d,
            (b (x, s) i -
              2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, s)) x / m (x, s)) *
            AnalysisBase.Domains.partialDeriv i (fun y => θp (y, s)) x) * m (x, s) =
          (∑ i : Fin d, b (x, s) i * m (x, s) *
            AnalysisBase.Domains.partialDeriv i (fun y => θp (y, s)) x) -
          (∑ i : Fin d, 2 * AnalysisBase.Domains.partialDeriv i (fun y => θp (y, s)) x *
            AnalysisBase.Domains.partialDeriv i (fun y => m (y, s)) x) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hm0]
      have h1 := congr_arg (· * m (x, s)) (hθp_pde x s hs)
      have h2 := congr_arg (θp (x, s) * ·) (hm_pde x s hs)
      rw [hgt, hdiss]
      simp_rw [hdiv_g, hlap_g, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp only [θp] at h1 h2 hdrift_mul ⊢
      linarith
    -- Integrate hpt over euclideanCell d; the Δ and div integrals vanish by periodicity
    have hg_per : AnalysisBase.Domains.IsPeriodic (fun y => g (y, s)) := fun k y => by
      dsimp only [g, θp]
      have h1 := hθ_per s hs k y
      have h2 := hm_per s hs k y
      dsimp only at h1 h2
      rw [h1, h2]
    have hint_lap_i : ∀ i : Fin d, IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => g (z, s)) y) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i =>
      AnalysisBase.Domains.integrableOn_euclideanCell
        (((contDiff_one_partialDeriv hg_x i).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
    have hint_div_i : ∀ i : Fin d, IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * g (y, s)) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i => by
      have hcd : ContDiff ℝ 1 (fun y => b (y, s) i * g (y, s)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb_x).mul (hg_x.of_le (by norm_num))
      exact AnalysisBase.Domains.integrableOn_euclideanCell
        ((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hθhalf_cd : ContDiff ℝ 1 (fun y => (θ (y, s)) ^ (p / 2)) :=
      (contDiff_slice_x (contDiffOn_rpow_of_pos (q := p / 2) hθ hθ_pos) hs).of_le (by norm_num)
    have hint_diss : IntegrableOn
        (fun x => (4 * (p - 1) / p) *
          ((∑ i : Fin d,
            (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
            m (x, s)))
        (AnalysisBase.Domains.euclideanCell d) := by
      refine AnalysisBase.Domains.integrableOn_euclideanCell ?_
      refine continuous_const.mul
        ((continuous_finsetSum Finset.univ fun i _ => ?_).mul hm_x.continuous)
      exact ((hθhalf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    have hlap_zero :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (fun y => AnalysisBase.Domains.partialDeriv i (fun z => g (z, s)) y) x) = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ => hint_lap_i i]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact integral_partialDeriv_eq_zero_c1
        (contDiff_one_partialDeriv hg_x i) (AnalysisBase.Domains.IsPeriodic.partialDeriv hg_per i) i
    have hdiv_zero :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (fun y => b (y, s) i * g (y, s)) x) = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ => hint_div_i i]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcd : ContDiff ℝ 1 (fun y => b (y, s) i * g (y, s)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb_x).mul (hg_x.of_le (by norm_num))
      have hper : AnalysisBase.Domains.IsPeriodic (fun y => b (y, s) i * g (y, s)) := fun k y => by
        dsimp only
        have h1 := hb_per s hs k y
        have h2 := hg_per k y
        dsimp only at h1 h2
        rw [h1, h2]
      exact integral_partialDeriv_eq_zero_c1 hcd hper i
    have hint_lap : IntegrableOn
        (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => g (z, s)) y) x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_lap_i i
    have hint_div : IntegrableOn
        (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => b (y, s) i * g (y, s)) x)
        (AnalysisBase.Domains.euclideanCell d) :=
      integrable_finsetSum Finset.univ fun i _ => hint_div_i i
    have hint_ld : IntegrableOn
        (fun x => (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => g (z, s)) y) x) -
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
            (fun y => b (y, s) i * g (y, s)) x))
        (AnalysisBase.Domains.euclideanCell d) :=
      hint_lap.sub hint_div
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub hint_ld hint_diss, integral_sub hint_lap hint_div,
      hlap_zero, hdiv_zero, sub_self, zero_sub, integral_const_mul]
    ring
  -- FTC + Fubini over euclideanCell d × Ioc 0 t
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  let gt_fn : E' d × ℝ → ℝ := fun z => derivWithin (fun τ => g (z.1, τ)) (Icc 0 T) z.2
  have hgt_cont : ContinuousOn gt_fn (Set.univ ×ˢ Icc 0 T) :=
    continuousOn_derivWithin_slice_t hT hg_cd1
  have hftc : ∀ x : E' d, g (x, t) - g (x, 0) = ∫ s in Ioc 0 t, gt_fn (x, s) := by
    intro x
    have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hg_slice : ContinuousOn (fun τ => g (x, τ)) (Icc 0 t) :=
      ((contDiffOn_slice_t hg_cd1 x).continuousOn).mono hsub
    have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ => g (x, τ)) (gt_fn (x, s)) s := by
      intro s hs
      have hmem : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hw := hasDerivWithinAt_slice_t_eq hg_cd1 x hsT
      have heq := hw.derivWithin (uniqueDiffOn_Icc hT s hsT)
      exact (show HasDerivWithinAt (fun τ => g (x, τ)) (gt_fn (x, s)) (Icc 0 T) s by
        dsimp only [gt_fn]; rw [heq]; exact hw).hasDerivAt hmem
    have hgt_slice : ContinuousOn (fun s => gt_fn (x, s)) (Icc 0 t) :=
      hgt_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs =>
        ⟨trivial, hsub hs⟩
    have hint : IntervalIntegrable (fun s => gt_fn (x, s)) volume 0 t :=
      hgt_slice.intervalIntegrable_of_Icc ht_pos.le
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hg_slice hderiv hint
    rw [intervalIntegral.integral_of_le ht_pos.le] at hI
    exact hI.symm
  have hint_t : IntegrableOn (fun x => g (x, t)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell (contDiff_slice_x hg_cd1 ht).continuous
  have hint_0 : IntegrableOn (fun x => g (x, 0)) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (contDiff_slice_x hg_cd1 ⟨le_rfl, hT.le⟩).continuous
  have hdiff_int :
      (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, t)) -
        (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, 0)) =
      ∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, gt_fn (x, s) := by
    rw [← integral_sub hint_t hint_0]
    exact integral_congr_ae (Filter.Eventually.of_forall hftc)
  let K : Set (E' d × ℝ) := {x : E' d | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 t
  have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Icc 0 T := fun z hz => ⟨trivial, hz.2.1, hz.2.2.trans ht.2⟩
  have hprod_sub : AnalysisBase.Domains.euclideanCell d ×ˢ Ioc 0 t ⊆ K :=
    fun z hz => ⟨fun i => Ioc_subset_Icc_self (hz.1 i), Ioc_subset_Icc_self hz.2⟩
  have hint_prod : Integrable gt_fn
      ((volume.restrict (AnalysisBase.Domains.euclideanCell d)).prod
        (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict]
    exact ((hgt_cont.mono hK_sub).integrableOn_compact hK_comp).mono_set hprod_sub
  have hfub :
      (∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, gt_fn (x, s)) =
        ∫ s in Ioc 0 t, ∫ x in AnalysisBase.Domains.euclideanCell d, gt_fn (x, s) :=
    (integral_prod gt_fn hint_prod).symm.trans (integral_prod_symm gt_fn hint_prod)
  rw [hfub] at hdiff_int
  have hcongr :
      (∫ s in Ioc 0 t, ∫ x in AnalysisBase.Domains.euclideanCell d, gt_fn (x, s)) =
      ∫ s in Ioc 0 t,
        -(4 * (p - 1) / p) *
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d,
              (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
              m (x, s) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs => hslice_int s ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [hcongr, integral_const_mul] at hdiff_int
  exact hdiff_int

/-- **GPV Lemma 4.23, monotonicity corollary** (printed p. 47):
Under the hypotheses of `relativeEntropy_rpow_integral_identity`, `∫ θ(x, t)^p m(x, t) dx` is
bounded above by its initial value `∫ θ(x, 0)^p m(x, 0) dx` for all `t ∈ [0, T]`. -/
theorem relativeEntropy_rpow_integral_le {d : ℕ} {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
    (hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
    (hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
    (hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, t)) ^ p * m (x, t)) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, 0)) ^ p * m (x, 0) := by
  intro t ht
  have hid := relativeEntropy_rpow_integral_identity hT hp hm hθ hb hm_per hθ_per hb_per
    hm_pos hθ_pos hρ_eq hm_pde hρ_pde t ht
  have hC_pos : 0 < 4 * (p - 1) / p := by
    have h1 : 0 < p - 1 := sub_pos.mpr hp
    have h2 : 0 < p := by linarith
    positivity
  have hnonneg :
      0 ≤ ∫ s in Ioc 0 t,
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d,
            (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
            m (x, s) := by
    refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    refine integral_nonneg fun x => ?_
    exact mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (hm_pos x s ⟨hs.1.le, hs.2.trans ht.2⟩).le
  have hrhs_nonpos :
      -(4 * (p - 1) / p) *
        (∫ s in Ioc 0 t,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d,
              (AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, s)) ^ (p / 2)) x) ^ 2) *
              m (x, s)) ≤ 0 := by
    nlinarith
  linarith

/-- **GPV Lemma 4.24** (equations (4.38)–(4.42), printed p. 47):
For `0 < a < 1`, `1 < q`, `p = q / a`, `r = (q - a) / (1 - a)`, and nonnegative continuous
`m, θ` with `ρ = θ m`, we have `∫ ρ^q ≤ ∫ θ^p m + ∫ m^r` over `euclideanCell d`. -/
theorem relativeEntropy_interpolation_le {d : ℕ} {a q p r : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hq : 1 < q)
    (hp_eq : p = q / a) (hr_eq : r = (q - a) / (1 - a))
    {m ρ θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm_cont : Continuous m) (hθ_cont : Continuous θ)
    (hm_nonneg : ∀ x, 0 ≤ m x) (hθ_nonneg : ∀ x, 0 ≤ θ x)
    (hρ_eq : ∀ x, ρ x = θ x * m x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (ρ x) ^ q) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, (θ x) ^ p * m x) +
        (∫ x in AnalysisBase.Domains.euclideanCell d, (m x) ^ r) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have hr_pos : 0 < r := by
    rw [hr_eq]
    have : 0 < q - a := by linarith
    positivity
  have hq_pos : 0 < q := by linarith
  have hpt : ∀ x : E' d, (ρ x) ^ q ≤ (θ x) ^ p * m x + (m x) ^ r := by
    intro x
    rw [hρ_eq x, Real.mul_rpow (hθ_nonneg x) (hm_nonneg x)]
    have hsplit : (θ x) ^ q * (m x) ^ q = ((θ x) ^ p * m x) ^ a * ((m x) ^ r) ^ (1 - a) := by
      rw [Real.mul_rpow (Real.rpow_nonneg (hθ_nonneg x) p) (hm_nonneg x),
        ← Real.rpow_mul (hθ_nonneg x), ← Real.rpow_mul (hm_nonneg x)]
      have hpa : p * a = q := by rw [hp_eq]; exact div_mul_cancel₀ q ha0.ne'
      have hr1a : r * (1 - a) = q - a := by rw [hr_eq]; exact div_mul_cancel₀ (q - a) h1a.ne'
      rw [hpa, hr1a, mul_assoc]
      congr 1
      rcases eq_or_lt_of_le (hm_nonneg x) with hm0 | hm_pos
      · rw [← hm0, Real.zero_rpow hq_pos.ne', Real.zero_rpow ha0.ne', zero_mul]
      · rw [← Real.rpow_add hm_pos]
        congr 1; ring
    rw [hsplit]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted ha0.le h1a.le
      (mul_nonneg (Real.rpow_nonneg (hθ_nonneg x) p) (hm_nonneg x))
      (Real.rpow_nonneg (hm_nonneg x) r) (by ring : a + (1 - a) = 1)
    have h1 : a * ((θ x) ^ p * m x) ≤ (θ x) ^ p * m x := by
      have : 0 ≤ (θ x) ^ p * m x := mul_nonneg (Real.rpow_nonneg (hθ_nonneg x) p) (hm_nonneg x)
      nlinarith
    have h2 : (1 - a) * (m x) ^ r ≤ (m x) ^ r := by
      have : 0 ≤ (m x) ^ r := Real.rpow_nonneg (hm_nonneg x) r
      nlinarith
    linarith
  have hint_ρ : IntegrableOn (fun x => (ρ x) ^ q) (AnalysisBase.Domains.euclideanCell d) := by
    have hρ_cont : Continuous ρ := by
      have : ρ = fun x => θ x * m x := funext hρ_eq
      rw [this]; exact hθ_cont.mul hm_cont
    exact AnalysisBase.Domains.integrableOn_euclideanCell
      (hρ_cont.rpow_const fun _ => Or.inr hq_pos.le)
  have hint_θm : IntegrableOn (fun x => (θ x) ^ p * m x) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hθ_cont.rpow_const fun _ => Or.inr hp_pos.le).mul hm_cont)
  have hint_mr : IntegrableOn (fun x => (m x) ^ r) (AnalysisBase.Domains.euclideanCell d) :=
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hm_cont.rpow_const fun _ => Or.inr hr_pos.le)
  rw [← integral_add hint_θm hint_mr]
  exact integral_mono hint_ρ (hint_θm.add hint_mr) hpt

/-- **GPV Corollary 4.25** (printed p. 47):
Under the hypotheses of Lemma 4.23 and exponents satisfying (4.41)–(4.42) (`0 < a < 1`, `1 < q`,
`p = q / a`, `r = (q - a) / (1 - a)`), if `∫ θ(x, 0)^p m(x, 0) dx ≤ C₁` and
`∫ m(x, t)^r dx ≤ C₂` for all `t ∈ [0, T]`, then `∫ ρ(x, t)^q dx ≤ C₁ + C₂` for all `t ∈ [0, T]`. -/
theorem relativeEntropy_rho_lp_bound {d : ℕ} {T a q p r C₁ C₂ : ℝ} (hT : 0 < T)
    (ha0 : 0 < a) (ha1 : a < 1) (hq : 1 < q)
    (hp_eq : p = q / a) (hr_eq : r = (q - a) / (1 - a))
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hθ_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => θ (x, t)))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hθ_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < θ (x, t))
    (hρ_eq : ∀ x, ∀ t ∈ Set.Icc 0 T, ρ (x, t) = θ (x, t) * m (x, t))
    (hm_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x)
    (hρ_pde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => ρ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x)
    (hinit : (∫ x in AnalysisBase.Domains.euclideanCell d, (θ (x, 0)) ^ p * m (x, 0)) ≤ C₁)
    (hm_Lr : ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, t)) ^ r) ≤ C₂) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, (ρ (x, t)) ^ q) ≤ C₁ + C₂ := by
  have hp : 1 < p := by
    rw [hp_eq, lt_div_iff₀ ha0]
    linarith
  intro t ht
  have hint := relativeEntropy_interpolation_le ha0 ha1 hq hp_eq hr_eq
    (contDiff_slice_x hm ht).continuous (contDiff_slice_x hθ ht).continuous
    (fun x => (hm_pos x t ht).le) (fun x => (hθ_pos x t ht).le) (fun x => hρ_eq x t ht)
  have hent := relativeEntropy_rpow_integral_le hT hp hm hθ hb hm_per hθ_per hb_per
    hm_pos hθ_pos hρ_eq hm_pde hρ_pde t ht
  linarith [hm_Lr t ht]

end PDEBase.FokkerPlanck
