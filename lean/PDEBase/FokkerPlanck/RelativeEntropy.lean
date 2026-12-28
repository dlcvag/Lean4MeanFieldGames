/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.TorusCellCalculus
import PDEBase.FokkerPlanck.CellSlices

/-!
# Relative Entropy PDE Identities for the Fokker–Planck Equation

This module formalizes Lemma 4.22 (equations (4.34), (4.35), and (4.36), printed p. 46) from
Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (Springer, 2016),
Chapter 4, §4.5:

* `relativeEntropy_theta_pde`: equation (4.34), `θ_t + (b - 2 Dm / m) · Dθ = Δθ` for `ρ = θ m`
  and `m > 0` solving the same Fokker–Planck equation.
* `relativeEntropy_phi_theta_pde`: equation (4.35),
  `(φ(θ))_t + (b - 2 Dm / m) · D(φ(θ)) = Δ(φ(θ)) - φ''(θ) |Dθ|²` for `φ ∈ C²`.
* `relativeEntropy_theta_rpow_pde`: equation (4.36), specialization to `φ(z) = z ^ p` for `θ > 0`.
-/

open Set Finset
open scoped ContDiff Topology
open AnalysisBase.Domains.CellCalculus
  (contDiff_one_partialDeriv)
open PDEBase.FokkerPlanck.CellSlices
  (contDiff_slice_x contDiffOn_slice_t)

namespace PDEBase.FokkerPlanck

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma partialDeriv_mul {d : ℕ} {f g : E d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) (x : E d) :
    AnalysisBase.Domains.partialDeriv i (fun y => f y * g y) x =
      AnalysisBase.Domains.partialDeriv i f x * g x +
        f x * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_partialDeriv_mul {d : ℕ} {f g : E d → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i : Fin d) (x : E d) :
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
    funext fun y => partialDeriv_mul hf1 hg1 i y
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
  rw [hadd, partialDeriv_mul hdf hg1 i x, partialDeriv_mul hf1 hdg i x]
  ring

private lemma partialDeriv_comp {d : ℕ} {φ : ℝ → ℝ} {g : E d → ℝ} {x : E d}
    (hφ : DifferentiableAt ℝ φ (g x)) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    AnalysisBase.Domains.partialDeriv i (fun y => φ (g y)) x =
      deriv φ (g x) * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  have hc := hφ.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt
  change fderiv ℝ (φ ∘ g) x (EuclideanSpace.single i 1) = _
  rw [hc.fderiv]
  simp [smul_eq_mul]

private lemma partialDeriv_partialDeriv_comp {d : ℕ} {φ : ℝ → ℝ} {g : E d → ℝ}
    (hφ : ∀ y, ContDiffAt ℝ 2 φ (g y)) (hg : ContDiff ℝ 2 g) (i : Fin d) (x : E d) :
    AnalysisBase.Domains.partialDeriv i
        (fun y => AnalysisBase.Domains.partialDeriv i (fun z => φ (g z)) y) x =
      deriv (deriv φ) (g x) * (AnalysisBase.Domains.partialDeriv i g x) ^ 2 +
        deriv φ (g x) *
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfun : (fun y => AnalysisBase.Domains.partialDeriv i (fun z => φ (g z)) y) =
      fun y => deriv φ (g y) * AnalysisBase.Domains.partialDeriv i g y :=
    funext fun y => partialDeriv_comp ((hφ y).differentiableAt (by norm_num)) (hg1 y) i
  rw [hfun]
  have hdφ : DifferentiableAt ℝ (deriv φ) (g x) := by
    have hderiv_eq : deriv φ = fun z => fderiv ℝ φ z 1 := funext fun _ => rfl
    have hcd1 : ContDiffAt ℝ 1 (deriv φ) (g x) := by
      rw [hderiv_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (g x)
        ((hφ x).fderiv_right (by norm_num))
    exact hcd1.differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun y => deriv φ (g y)) x := hdφ.comp x (hg1 x)
  have hd2 : DifferentiableAt ℝ (AnalysisBase.Domains.partialDeriv i g) x :=
    (contDiff_one_partialDeriv hg i).differentiable one_ne_zero x
  have hmul : AnalysisBase.Domains.partialDeriv i
      (fun y => deriv φ (g y) * AnalysisBase.Domains.partialDeriv i g y) x =
      AnalysisBase.Domains.partialDeriv i (fun y => deriv φ (g y)) x *
        AnalysisBase.Domains.partialDeriv i g x +
      deriv φ (g x) *
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x := by
    have h := congr_arg (fun L => L (EuclideanSpace.single i 1)) (fderiv_fun_mul hd1 hd2)
    simpa [AnalysisBase.Domains.partialDeriv, mul_comm, add_comm] using h
  rw [hmul, partialDeriv_comp hdφ (hg1 x) i]
  ring

private lemma derivWithin_mul_Icc {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hg : ContDiffOn ℝ 1 g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun s => f s * g s) (Icc 0 T) t =
      derivWithin f (Icc 0 T) t * g t + f t * derivWithin g (Icc 0 T) t := by
  have hfd : DifferentiableWithinAt ℝ f (Icc 0 T) t := hf.differentiableOn one_ne_zero t ht
  have hgd : DifferentiableWithinAt ℝ g (Icc 0 T) t := hg.differentiableOn one_ne_zero t ht
  exact (hfd.hasDerivWithinAt.mul hgd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma derivWithin_comp_Icc {T : ℝ} (hT : 0 < T) {φ g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hφ : DifferentiableAt ℝ φ (g t)) (hg : ContDiffOn ℝ 1 g (Icc 0 T)) :
    derivWithin (fun s => φ (g s)) (Icc 0 T) t = deriv φ (g t) * derivWithin g (Icc 0 T) t := by
  have hgd : DifferentiableWithinAt ℝ g (Icc 0 T) t := hg.differentiableOn one_ne_zero t ht
  have hc := hφ.hasDerivAt.comp_hasDerivWithinAt t hgd.hasDerivWithinAt
  exact hc.derivWithin (uniqueDiffOn_Icc hT t ht)

/-- **GPV Lemma 4.22, equation (4.34)** (printed p. 46):
If `m > 0` and `ρ = θ m` are `C²` solutions of the same Fokker–Planck equation
`u_t + div(b u) = Δu` on `ℝ^d × [0, T]`, then `θ` satisfies
`θ_t + (b - 2 Dm / m) · Dθ = Δθ` pointwise on `ℝ^d × [0, T]`. -/
theorem relativeEntropy_theta_pde {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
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
    ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => θ (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          (b (x, t) i -
            2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
          AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => θ (z, t)) y) x := by
  intro x t ht
  have hm_x : ContDiff ℝ 2 (fun y => m (y, t)) := contDiff_slice_x hm ht
  have hθ_x : ContDiff ℝ 2 (fun y => θ (y, t)) := contDiff_slice_x hθ ht
  have hb_x : ContDiff ℝ 1 (fun y => b (y, t)) := contDiff_slice_x hb ht
  have hm_t : ContDiffOn ℝ 1 (fun s => m (x, s)) (Icc 0 T) :=
    (contDiffOn_slice_t hm x).of_le (by norm_num)
  have hθ_t : ContDiffOn ℝ 1 (fun s => θ (x, s)) (Icc 0 T) :=
    (contDiffOn_slice_t hθ x).of_le (by norm_num)
  -- (1) ρ_t = θ_t m + θ m_t
  have hρ_t : derivWithin (fun s => ρ (x, s)) (Icc 0 T) t =
      derivWithin (fun s => θ (x, s)) (Icc 0 T) t * m (x, t) +
        θ (x, t) * derivWithin (fun s => m (x, s)) (Icc 0 T) t := by
    have hcongr : EqOn (fun s => ρ (x, s)) (fun s => θ (x, s) * m (x, s)) (Icc 0 T) :=
      fun s hs => hρ_eq x s hs
    rw [derivWithin_congr hcongr (hρ_eq x t ht)]
    exact derivWithin_mul_Icc hT hθ_t hm_t ht
  -- (2) div(b ρ) = θ div(b m) + m (b · Dθ)
  have hdiv_ρ : ∀ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * ρ (y, t)) x =
        AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x * θ (x, t) +
          b (x, t) i * m (x, t) * AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x := by
    intro i
    have hfun : (fun y => b (y, t) i * ρ (y, t)) =
        fun y => (b (y, t) i * m (y, t)) * θ (y, t) := by
      ext y; rw [hρ_eq y t ht]; ring
    rw [hfun]
    have hbm_diff : Differentiable ℝ (fun y => b (y, t) i * m (y, t)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb_x).differentiable one_ne_zero).mul
        (hm_x.differentiable (by norm_num))
    exact partialDeriv_mul hbm_diff (hθ_x.differentiable (by norm_num)) i x
  -- (3) Δρ = (Δθ) m + 2 Dθ · Dm + θ (Δm)
  have hlap_ρ : ∀ i : Fin d,
      AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => ρ (z, t)) y) x =
        AnalysisBase.Domains.partialDeriv i
            (fun y => AnalysisBase.Domains.partialDeriv i (fun z => θ (z, t)) y) x * m (x, t) +
          2 * AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x *
            AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x +
          θ (x, t) * AnalysisBase.Domains.partialDeriv i
            (fun y => AnalysisBase.Domains.partialDeriv i (fun z => m (z, t)) y) x := by
    intro i
    have hfun : (fun z => ρ (z, t)) = fun z => θ (z, t) * m (z, t) :=
      funext fun z => hρ_eq z t ht
    rw [hfun]
    exact partialDeriv_partialDeriv_mul hθ_x hm_x i x
  have hρ_eq_pde := hρ_pde x t ht
  have hm_eq_pde := hm_pde x t ht
  rw [hρ_t] at hρ_eq_pde
  simp_rw [hdiv_ρ, hlap_ρ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hρ_eq_pde
  have hm0 : m (x, t) ≠ 0 := (hm_pos x t ht).ne'
  have hsum_rewrite :
      ∑ i : Fin d,
        (b (x, t) i -
          2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
        AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x =
      (∑ i : Fin d, b (x, t) i * m (x, t) *
        AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x -
      ∑ i : Fin d, 2 * AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x *
        AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x) / m (x, t) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hm0]
  rw [hsum_rewrite]
  have hcomb :
      derivWithin (fun s => θ (x, s)) (Icc 0 T) t * m (x, t) +
        (∑ i : Fin d, b (x, t) i * m (x, t) *
          AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x -
        ∑ i : Fin d, 2 * AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x *
          AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x) =
      (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
        (fun y => AnalysisBase.Domains.partialDeriv i (fun z => θ (z, t)) y) x) * m (x, t) := by
    have hmul_m := congr_arg (θ (x, t) * ·) hm_eq_pde
    linarith
  field_simp [hm0]
  linarith

/-- **GPV Lemma 4.22, equation (4.35)** (printed p. 46):
Under the hypotheses of `relativeEntropy_theta_pde`, for any `φ : ℝ → ℝ` of class `C²` at
`θ (x, t)`, `φ(θ)` satisfies
`(φ(θ))_t + (b - 2 Dm / m) · D(φ(θ)) = Δ(φ(θ)) - φ''(θ) |Dθ|²`. -/
theorem relativeEntropy_phi_theta_pde {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hφ : ∀ x, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 φ (θ (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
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
    ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => φ (θ (x, s))) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          (b (x, t) i -
            2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
          AnalysisBase.Domains.partialDeriv i (fun y => φ (θ (y, t))) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => φ (θ (z, t))) y) x -
        deriv (deriv φ) (θ (x, t)) *
          ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x) ^ 2 := by
  intro x t ht
  have hθ_pde := relativeEntropy_theta_pde hT hm hθ hb hm_pos hρ_eq hm_pde hρ_pde x t ht
  have hθ_x : ContDiff ℝ 2 (fun y => θ (y, t)) := contDiff_slice_x hθ ht
  have hθ_t : ContDiffOn ℝ 1 (fun s => θ (x, s)) (Icc 0 T) :=
    (contDiffOn_slice_t hθ x).of_le (by norm_num)
  have hφ_diff : DifferentiableAt ℝ φ (θ (x, t)) := (hφ x t ht).differentiableAt (by norm_num)
  rw [derivWithin_comp_Icc hT ht hφ_diff hθ_t]
  have hgrad : ∀ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (fun y => φ (θ (y, t))) x =
        deriv φ (θ (x, t)) * AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x :=
    fun i => partialDeriv_comp hφ_diff (hθ_x.differentiable (by norm_num) x) i
  have hlap : ∀ i : Fin d,
      AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => φ (θ (z, t))) y) x =
        deriv (deriv φ) (θ (x, t)) *
            (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x) ^ 2 +
          deriv φ (θ (x, t)) *
            AnalysisBase.Domains.partialDeriv i
              (fun y => AnalysisBase.Domains.partialDeriv i (fun z => θ (z, t)) y) x :=
    fun i => partialDeriv_partialDeriv_comp (fun y => hφ y t ht) hθ_x i x
  simp_rw [hgrad, hlap, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_drift :
      ∑ i : Fin d,
        (b (x, t) i -
          2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
        (deriv φ (θ (x, t)) * AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x) =
      deriv φ (θ (x, t)) *
        ∑ i : Fin d,
          (b (x, t) i -
            2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
          AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_drift]
  have hmul := congr_arg (deriv φ (θ (x, t)) * ·) hθ_pde
  linarith

/-- **GPV Lemma 4.22, equation (4.36)** (printed p. 46):
Specialization of `relativeEntropy_phi_theta_pde` to `φ(z) = z ^ p` for `θ > 0`:
`(θ^p)_t + (b - 2 Dm / m) · D(θ^p) = Δ(θ^p) - p (p - 1) θ^(p - 2) |Dθ|²`. -/
theorem relativeEntropy_theta_rpow_pde {d : ℕ} {T p : ℝ} (hT : 0 < T)
    {m ρ θ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 2 m (Set.univ ×ˢ Set.Icc 0 T))
    (hθ : ContDiffOn ℝ 2 θ (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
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
    ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => (θ (x, s)) ^ p) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          (b (x, t) i -
            2 * AnalysisBase.Domains.partialDeriv i (fun y => m (y, t)) x / m (x, t)) *
          AnalysisBase.Domains.partialDeriv i (fun y => (θ (y, t)) ^ p) x =
        ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (fun y => AnalysisBase.Domains.partialDeriv i (fun z => (θ (z, t)) ^ p) y) x -
        p * (p - 1) * (θ (x, t)) ^ (p - 2) *
          ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => θ (y, t)) x) ^ 2 := by
  intro x t ht
  have hφ : ∀ y, ∀ s ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun z : ℝ => z ^ p) (θ (y, s)) :=
    fun y s hs => Real.contDiffAt_rpow_const_of_ne (hθ_pos y s hs).ne'
  have hpde := relativeEntropy_phi_theta_pde hT hm hθ hb hφ hm_pos hρ_eq hm_pde hρ_pde x t ht
  have hderiv2 : deriv (deriv (fun z : ℝ => z ^ p)) (θ (x, t)) =
      p * (p - 1) * (θ (x, t)) ^ (p - 2) := by
    have hpos : 0 < θ (x, t) := hθ_pos x t ht
    have hev : deriv (fun z : ℝ => z ^ p) =ᶠ[𝓝 (θ (x, t))] fun z => p * z ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with z (hz : 0 < z)
      exact (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).deriv
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun z : ℝ => p * z ^ (p - 1))
        (p * ((p - 1) * (θ (x, t)) ^ (p - 1 - 1))) (θ (x, t)) :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul p
    rw [hd.deriv]
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]
    ring
  rw [hderiv2] at hpde
  exact hpde

end PDEBase.FokkerPlanck
