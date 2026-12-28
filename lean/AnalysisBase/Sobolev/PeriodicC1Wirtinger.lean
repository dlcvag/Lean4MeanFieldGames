/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.ParametricIntegral

/-!
# Sharp Poincaré–Wirtinger inequality for `C¹` periodic functions

For a `C¹`, `ℤᵈ`-periodic function `f` of mean zero on the unit cell,
`4 π² ∫ f² ≤ ∑ᵢ ∫ (∂ᵢ f)²`, with the sharp constant `4 π²`. The one-dimensional case is proved
from Parseval's identity for Fourier series on `[0, 1]` (Mathlib's `hasSum_sq_fourierCoeffOn`) and
the Fourier coefficient of a derivative (`fourierCoeffOn_of_hasDerivAt`); the general case
follows by induction on the dimension, by Fubini over the cell, using the one-dimensional case on
each slice.

Companions: the substitution `∫₀¹ φ(X a) X'(a) da = ∫₀¹ φ` for a `C¹` lift `X (a + 1) = X a + 1`
and a continuous `1`-periodic `φ`, and differentiation in a parameter under the integral over the
unit interval and the unit cell.

The coordinates are `Fin d → ℝ`, with periodicity stated one coordinate at a time. A periodic
function on `EuclideanSpace ℝ (Fin d)` with `AnalysisBase.Domains.IsPeriodic` is the same thing
through the standard identification.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Interval

namespace AnalysisBase.Sobolev

noncomputable section

/-! ### Periodic integrals and the lift substitution -/

/-- Shifting the integration interval of a `1`-periodic function preserves its integral. -/
theorem periodic_integral_shift {f : ℝ → ℝ} (hf : Function.Periodic f 1) (c : ℝ) :
    ∫ x in c..(c + 1), f x = ∫ x in (0 : ℝ)..1, f x := by
  have h := hf.intervalIntegral_add_eq 0 c
  simpa using h.symm


/-- Change of variables for a smooth lifted circle homeomorphism `X(a + 1) = X(a) + 1`. -/
theorem integral_comp_lift_mul_deriv {X φ : ℝ → ℝ} (hX : ContDiff ℝ 1 X)
    (hX_lift : ∀ a : ℝ, X (a + 1) = X a + 1)
    (hφ : Continuous φ) (hφ_per : Function.Periodic φ 1) :
    ∫ a in (0 : ℝ)..1, φ (X a) * deriv X a = ∫ x in (0 : ℝ)..1, φ x := by
  have hsub : ∫ a in (0 : ℝ)..1, φ (X a) * deriv X a = ∫ x in X 0..X 1, φ x := by
    symm
    change ∫ x in X 0..X 1, φ x = ∫ a in (0 : ℝ)..1, (φ ∘ X) a * deriv X a
    exact (intervalIntegral.integral_comp_mul_deriv
      (fun a _ ↦ (hX.differentiable one_ne_zero a).hasDerivAt)
      (hX.continuous_deriv le_rfl).continuousOn hφ).symm
  rw [hsub]
  have hX1 : X 1 = X 0 + 1 := by simpa using hX_lift 0
  rw [hX1]
  exact periodic_integral_shift hφ_per (X 0)

/-! ### Differentiation under the integral sign on `[0, 1]` -/

/-- Smoothness of a parametric unit-interval integral of a jointly `C^n` integrand. -/
theorem contDiff_integral_unit {n : ℕ∞} {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ n (Function.uncurry F)) :
    ContDiff ℝ n (fun t => ∫ a in (0 : ℝ)..1, F t a) :=
  AnalysisBase.ParametricIntegral.contDiff_intervalIntegral_unit n F hF

/-- First derivative under the integral sign on `[0, 1]` for a jointly `C¹` integrand. -/
theorem hasDerivAt_integral_unit {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F))
    (t : ℝ) :
    HasDerivAt (fun τ => ∫ a in (0 : ℝ)..1, F τ a)
      (∫ a in (0 : ℝ)..1, deriv (fun τ => F τ a) t) t := by
  have h := AnalysisBase.ParametricIntegral.hasFDerivAt_intervalIntegral_unit F hF t
  have h1 := h.hasDerivAt
  have hcont : Continuous fun a : ℝ =>
      (fderiv ℝ (Function.uncurry F) (t, a)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    ((hF.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  have heq : (∫ a in (0 : ℝ)..1,
      (fderiv ℝ (Function.uncurry F) (t, a)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 =
      ∫ a in (0 : ℝ)..1, deriv (fun τ => F τ a) t := by
    have e1 : (∫ a in (0 : ℝ)..1,
        (fderiv ℝ (Function.uncurry F) (t, a)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 =
        ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (∫ a in (0 : ℝ)..1,
        (fderiv ℝ (Function.uncurry F) (t, a)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) := rfl
    rw [e1, ← happ]
    refine intervalIntegral.integral_congr (fun a _ => ?_)
    have hd : HasDerivAt (fun τ : ℝ => (τ, a)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t a)
    have hdF := ((hF.differentiable one_ne_zero) (t, a)).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : deriv (fun τ => F τ a) t = fderiv ℝ (Function.uncurry F) (t, a) (1, 0) := hdF.deriv
    simpa using h2.symm
  rwa [heq] at h1

/-- Derivative value under the integral sign on `[0, 1]`. -/
theorem deriv_integral_unit {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) :
    deriv (fun τ => ∫ a in (0 : ℝ)..1, F τ a) t =
      ∫ a in (0 : ℝ)..1, deriv (fun τ => F τ a) t :=
  (hasDerivAt_integral_unit hF t).deriv

/-! ### The one-dimensional inequality -/

/-- A continuous complex function is square integrable on `(0, 1]`. -/
private theorem memLp_two_of_continuous {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound (hg.aestronglyMeasurable) C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx)

/-- **Sharp Wirtinger inequality on the unit period**: for a `C¹`, `1`-periodic function with mean
zero, `4 π² ∫₀¹ f² ≤ ∫₀¹ (f')²`. It is proved by Parseval's identity for the Fourier coefficients
on `[0, 1]`: the coefficient of `f'` is `2 π i n` times that of `f`, and the zero coefficient of
`f` is its mean. -/
theorem wirtinger_unit_period {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f 1) (hmean : ∫ a in (0 : ℝ)..1, f a = 0) :
    4 * Real.pi ^ 2 * ∫ a in (0 : ℝ)..1, (f a) ^ 2 ≤
      ∫ a in (0 : ℝ)..1, (deriv f a) ^ 2 := by
  have hab : (0 : ℝ) < 1 := one_pos
  set F : ℝ → ℂ := fun x => ((f x : ℝ) : ℂ) with hF
  set G : ℝ → ℂ := fun x => ((deriv f x : ℝ) : ℂ) with hG
  have hFc : Continuous F := Complex.continuous_ofReal.comp hf.continuous
  have hGc : Continuous G := Complex.continuous_ofReal.comp (hf.continuous_deriv le_rfl)
  have hFd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (G x) x := fun x _ =>
    ((hf.differentiable one_ne_zero x).hasDerivAt).ofReal_comp
  have hF10 : F 1 = F 0 := by simp only [hF]; rw [← hper 0, zero_add]
  have hc0 : fourierCoeffOn hab F 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, sub_zero, div_one, one_smul]
    rw [hF, intervalIntegral.integral_ofReal, hmean]
    simp
  have hcn : ∀ n : ℤ, 4 * Real.pi ^ 2 * ‖fourierCoeffOn hab F n‖ ^ 2 ≤
      ‖fourierCoeffOn hab G n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [hc0]
      simp
    · have h := fourierCoeffOn_of_hasDerivAt hab hn hFd (hGc.intervalIntegrable 0 1)
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hden : (-2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
        simp [hn', hpi, Complex.I_ne_zero]
      have hG' : fourierCoeffOn hab G n =
          2 * Real.pi * Complex.I * n * fourierCoeffOn hab F n := by
        rw [h, hF10]
        field_simp
        simp
      rw [hG', norm_mul]
      have hnorm : ‖(2 * Real.pi * Complex.I * n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
        simp [abs_of_pos Real.pi_pos]
      rw [hnorm, mul_pow, mul_pow, mul_pow, sq_abs]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ n ^ 2 := by
          have h1 := Int.one_le_abs hn
          nlinarith [sq_abs n]
        exact_mod_cast this
      have hnn : 0 ≤ ‖fourierCoeffOn hab F n‖ ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Real.pi) hnn) (sub_nonneg.2 hn1)]
  have hSF := hasSum_sq_fourierCoeffOn hab (memLp_two_of_continuous hFc)
  have hSG := hasSum_sq_fourierCoeffOn hab (memLp_two_of_continuous hGc)
  have hle := hasSum_le hcn (hSF.mul_left (4 * Real.pi ^ 2)) hSG
  have hFn : ∀ x, ‖F x‖ ^ 2 = (f x) ^ 2 := fun x => by
    simp [hF, Complex.norm_real, sq_abs]
  have hGn : ∀ x, ‖G x‖ ^ 2 = (deriv f x) ^ 2 := fun x => by
    simp [hG, Complex.norm_real, sq_abs]
  simpa [hFn, hGn] using hle

/-! ### Periodic functions on `Fin d → ℝ` and the unit cell -/

/-- A function on `Fin d → ℝ` is `ℤᵈ`-periodic if shifting any one coordinate by `1` preserves it.
-/
def IsZPeriodicFn {d : ℕ} {α : Type*} (f : (Fin d → ℝ) → α) : Prop :=
  ∀ (x : Fin d → ℝ) (i : Fin d), f (Function.update x i (x i + 1)) = f x

/-- The closed unit cell `[0, 1]ᵈ` in `Fin d → ℝ`. -/
def closedUnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)

theorem isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem measurableSet_closedUnitCube (d : ℕ) : MeasurableSet (closedUnitCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem volume_closedUnitCube (d : ℕ) : volume (closedUnitCube d) = 1 := by
  rw [closedUnitCube, MeasureTheory.volume_pi_pi]
  simp

theorem volume_real_closedUnitCube (d : ℕ) : volume.real (closedUnitCube d) = 1 := by
  rw [Measure.real_def, volume_closedUnitCube, ENNReal.toReal_one]

theorem volume_closedUnitCube_ne_top (d : ℕ) : volume (closedUnitCube d) ≠ ⊤ := by
  rw [volume_closedUnitCube]; exact ENNReal.one_ne_top

/-- The partial derivative along the coordinate `i : Fin d`. -/
def coordPartial {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-! ### Fubini over the unit cell -/


/-- Fubini reduction of `∫_{closedUnitCube (d + 1)} g` along coordinate `i : Fin (d + 1)`. -/
theorem integral_closedUnitCube_fubini {d : ℕ} (i : Fin (d + 1)) {g : (Fin (d + 1) → ℝ) → ℝ}
    (hg : Continuous g) :
    ∫ x in closedUnitCube (d + 1), g x =
      ∫ y in closedUnitCube d, ∫ t in (0 : ℝ)..1, g (i.insertNth (α := fun _ ↦ ℝ) t y) := by
  let e : ℝ × (Fin d → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm
  have he_pre : e ⁻¹' closedUnitCube (d + 1) = Set.Icc (0 : ℝ) 1 ×ˢ closedUnitCube d := by
    ext ⟨t, y⟩
    simp only [mem_preimage, closedUnitCube, mem_univ_pi, mem_Icc, mem_prod,
      MeasurableEquiv.piFinSuccAbove_symm_apply, e]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j ↦ by simpa using h (i.succAbove j)⟩
    · rintro ⟨ht, hy⟩ k
      cases k using i.succAboveCases with
      | x => simpa using ht
      | p j => simpa using hy j
  have h1 : ∫ x in closedUnitCube (d + 1), g x =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ closedUnitCube d, g (e p) := by
    have h := he_mp.setIntegral_preimage_emb e.measurableEmbedding g (closedUnitCube (d + 1))
    rw [← h, he_pre]
  rw [h1]
  have hint : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ g (e p))
      (Set.Icc (0 : ℝ) 1 ×ˢ closedUnitCube d) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ closedUnitCube d) :=
      isCompact_Icc.prod (isCompact_closedUnitCube d)
    have hcont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ g (e p)) := by
      have he_cont : Continuous e := by
        refine continuous_pi (fun k ↦ ?_)
        cases k using i.succAboveCases with
        | x => simpa [e] using (continuous_fst : Continuous (fun a : ℝ × (Fin d → ℝ) ↦ a.1))
        | p j =>
          have hj : Continuous (fun a : ℝ × (Fin d → ℝ) ↦ a.2 j) :=
            (continuous_apply j).comp continuous_snd
          simpa [e] using hj
      exact hg.comp he_cont
    exact hcont.continuousOn.integrableOn_compact hcomp
  have hint_swap : IntegrableOn (fun q : (Fin d → ℝ) × ℝ ↦ g (e q.swap))
      (closedUnitCube d ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hcomp : IsCompact (closedUnitCube d ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedUnitCube d).prod isCompact_Icc
    have he_cont : Continuous (fun q : (Fin d → ℝ) × ℝ ↦ g (e q.swap)) := by
      refine hg.comp (continuous_pi (fun k ↦ ?_))
      cases k using i.succAboveCases with
      | x => simpa [e] using (continuous_snd : Continuous (fun a : (Fin d → ℝ) × ℝ ↦ a.2))
      | p j =>
        have hj : Continuous (fun a : (Fin d → ℝ) × ℝ ↦ a.1 j) :=
          (continuous_apply j).comp continuous_fst
        simpa [e] using hj
    exact he_cont.continuousOn.integrableOn_compact hcomp
  change ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ closedUnitCube d, g (e p) ∂volume.prod volume =
    ∫ y in closedUnitCube d, ∫ t in (0 : ℝ)..1, g (i.insertNth (α := fun _ ↦ ℝ) t y)
  rw [← setIntegral_prod_swap (s := Set.Icc (0 : ℝ) 1) (t := closedUnitCube d) (fun p ↦ g (e p)),
    setIntegral_prod (fun q : (Fin d → ℝ) × ℝ ↦ g (e q.swap)) hint_swap]
  refine setIntegral_congr_fun (measurableSet_closedUnitCube d) (fun y _ ↦ ?_)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rfl

/-- Line derivative along coordinate `i` equals `coordPartial i`. -/
theorem hasDerivAt_insertNth_coordPartial {d : ℕ} (i : Fin (d + 1)) (y : Fin d → ℝ)
    {g : (Fin (d + 1) → ℝ) → ℝ} (hg : Differentiable ℝ g) (t : ℝ) :
    HasDerivAt (fun τ ↦ g (i.insertNth (α := fun _ ↦ ℝ) τ y))
      (coordPartial i g (i.insertNth (α := fun _ ↦ ℝ) t y)) t := by
  have hline : ∀ τ : ℝ,
      i.insertNth (α := fun _ ↦ ℝ) τ y =
        i.insertNth (α := fun _ ↦ ℝ) t y + (τ - t) • Pi.single i (1 : ℝ) := by
    intro τ; ext k
    cases k using i.succAboveCases with
    | x => simp
    | p j => simp [Fin.succAbove_ne]
  have h1 : HasDerivAt (fun τ ↦ i.insertNth (α := fun _ ↦ ℝ) τ y) (Pi.single i (1 : ℝ)) t := by
    have h0 : HasDerivAt
        (fun τ ↦ i.insertNth (α := fun _ ↦ ℝ) t y + (τ - t) • Pi.single i (1 : ℝ))
        (Pi.single i (1 : ℝ)) t := by
      have hs : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := (hasDerivAt_id t).sub_const t
      simpa using (hs.smul_const (Pi.single i (1 : ℝ))).const_add
        (i.insertNth (α := fun _ ↦ ℝ) t y)
    exact h0.congr_of_eventuallyEq (Eventually.of_forall hline)
  exact (hg (i.insertNth (α := fun _ ↦ ℝ) t y)).hasFDerivAt.comp_hasDerivAt t h1


/-! ### The inequality on the unit cell -/

/-- The slice integral `y ↦ ∫ t in 0..1, G (Fin.cons t y)` of a continuous `G` is continuous. -/
private theorem continuous_integral_cons {d : ℕ} {G : (Fin (d + 1) → ℝ) → ℝ}
    (hG : Continuous G) :
    Continuous fun y : Fin d → ℝ => ∫ t in (0 : ℝ)..1, G (Fin.cons (α := fun _ ↦ ℝ) t y) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (y : Fin d → ℝ) (t : ℝ) => G (Fin.cons (α := fun _ ↦ ℝ) t y)) ?_ 0 1
  exact hG.comp (continuous_pi fun k => Fin.cases continuous_snd
    (fun j => (continuous_apply j).comp continuous_fst) k)



/-- **Spectral-gap Poincaré Inequality on `[0, 1]^d`**: for `C¹` `ℤ^d`-periodic `f` of mean zero,
`4 π² ∫_{[0,1]^d} f² ≤ ∑ i, ∫_{[0,1]^d} (∂_i f)²`. -/
theorem poincare_closedUnitCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hp : IsZPeriodicFn f) (hmean : ∫ x in closedUnitCube d, f x = 0) :
    4 * Real.pi ^ 2 * ∫ x in closedUnitCube d, (f x) ^ 2 ≤
      ∑ i : Fin d, ∫ x in closedUnitCube d, (coordPartial i f x) ^ 2 := by
  induction d with
  | zero =>
    have h0 : f = fun _ ↦ 0 := by
      ext x
      have h_eq : ∀ y : Fin 0 → ℝ, f y = f x := fun y ↦ congrArg f (Subsingleton.elim y x)
      have hvol : ∫ y in closedUnitCube 0, f y = f x := by
        calc ∫ y in closedUnitCube 0, f y
            = ∫ _ in closedUnitCube 0, f x := setIntegral_congr_fun (measurableSet_closedUnitCube 0)
                (fun y _ ↦ h_eq y)
          _ = volume.real (closedUnitCube 0) * f x := by
              rw [setIntegral_const, smul_eq_mul]
          _ = f x := by rw [volume_real_closedUnitCube, one_mul]
      linarith
    simp [h0]
  | succ d ih =>
    let g : (Fin d → ℝ) → ℝ := fun y ↦ ∫ t in (0 : ℝ)..1, f (Fin.cons (α := fun _ ↦ ℝ) t y)
    have hcons_cd : ContDiff ℝ 1
        (fun p : (Fin d → ℝ) × ℝ ↦ f (Fin.cons (α := fun _ ↦ ℝ) p.2 p.1)) := by
      have hlin : ContDiff ℝ 1
          (fun p : (Fin d → ℝ) × ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) p.2 p.1) := by
        refine contDiff_pi.mpr (fun k ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simpa using contDiff_snd
        · simpa using (contDiff_pi.mp contDiff_fst) j
      exact hf.comp hlin
    have hg_cd : ContDiff ℝ 1 g :=
      AnalysisBase.ParametricIntegral.contDiff_intervalIntegral_unit 1
        (fun (y : Fin d → ℝ) (t : ℝ) => f (Fin.cons (α := fun _ ↦ ℝ) t y)) hcons_cd
    have hg_per : IsZPeriodicFn g := by
      intro y j
      dsimp [g]
      refine intervalIntegral.integral_congr (fun t _ ↦ ?_)
      have hu : Fin.cons (α := fun _ ↦ ℝ) t (Function.update y j (y j + 1)) =
          Function.update (Fin.cons (α := fun _ ↦ ℝ) t y) j.succ
            (Fin.cons (α := fun _ ↦ ℝ) t y j.succ + 1) := by
        ext k
        refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero j).symm])
          (fun l ↦ ?_) k
        by_cases hl : l = j <;> simp [hl]
      rw [hu]
      exact hp (Fin.cons (α := fun _ ↦ ℝ) t y) j.succ
    have hg_mean : ∫ y in closedUnitCube d, g y = 0 := by
      have hfub := integral_closedUnitCube_fubini (0 : Fin (d + 1)) hf.continuous
      simpa [g, Fin.insertNth_zero] using hfub.symm.trans hmean
    have h_ih := ih hg_cd hg_per hg_mean
    have hg_deriv : ∀ y (j : Fin d),
        coordPartial j g y =
          ∫ t in (0 : ℝ)..1, coordPartial j.succ f (Fin.cons (α := fun _ ↦ ℝ) t y) := by
      intro y j
      have hfd := AnalysisBase.ParametricIntegral.hasFDerivAt_intervalIntegral_unit
        (fun (y : Fin d → ℝ) (t : ℝ) => f (Fin.cons (α := fun _ ↦ ℝ) t y)) hcons_cd y
      have hcont : Continuous fun t : ℝ =>
          (fderiv ℝ (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) =>
            f (Fin.cons (α := fun _ ↦ ℝ) t y)) (y, t)).comp
            (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ) :=
        ((hcons_cd.continuous_fderiv one_ne_zero).comp
          (continuous_const.prodMk continuous_id)).clm_comp continuous_const
      have happ := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) 0 1)
      have h1 : coordPartial j g y = (∫ t in (0 : ℝ)..1,
          (fderiv ℝ (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) =>
            f (Fin.cons (α := fun _ ↦ ℝ) t y)) (y, t)).comp
            (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (Pi.single j (1 : ℝ)) := by
        dsimp only [coordPartial]
        rw [hfd.fderiv]
      rw [h1]
      have e1 : (∫ t in (0 : ℝ)..1,
          (fderiv ℝ (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) =>
            f (Fin.cons (α := fun _ ↦ ℝ) t y)) (y, t)).comp
            (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (Pi.single j (1 : ℝ)) =
          ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)) (∫ t in (0 : ℝ)..1,
          (fderiv ℝ (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) =>
            f (Fin.cons (α := fun _ ↦ ℝ) t y)) (y, t)).comp
            (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) := rfl
      rw [e1]
      rw [← happ]
      refine intervalIntegral.integral_congr (fun t _ ↦ ?_)
      have hl : HasDerivAt
          (fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t (y + τ • Pi.single j (1 : ℝ)))
          (Pi.single j.succ (1 : ℝ)) (0 : ℝ) := by
        have hlin : (fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t (y + τ • Pi.single j (1 : ℝ))) =
            fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t y + τ • Pi.single j.succ (1 : ℝ) := by
          ext τ k
          refine Fin.cases (by simp) (fun l ↦ ?_) k
          by_cases hl : l = j <;> simp [hl]
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j.succ (1 : ℝ))).const_add
          (Fin.cons (α := fun _ ↦ ℝ) t y)
      have hcons0 : Fin.cons (α := fun _ ↦ ℝ) t (y + (0 : ℝ) • Pi.single j (1 : ℝ)) =
          Fin.cons (α := fun _ ↦ ℝ) t y := by simp
      have hd1 := (hf.differentiable one_ne_zero
        (Fin.cons (α := fun _ ↦ ℝ) t y)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl hcons0.symm
      have hline : HasDerivAt (fun τ : ℝ => ((y + τ • Pi.single j (1 : ℝ), t) :
          (Fin d → ℝ) × ℝ)) (Pi.single j (1 : ℝ), (0 : ℝ)) (0 : ℝ) := by
        have h0 : HasDerivAt (fun τ : ℝ ↦ y + τ • Pi.single j (1 : ℝ))
            (Pi.single j (1 : ℝ)) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y
        exact h0.prodMk (hasDerivAt_const _ t)
      have hline0 : ((y + (0 : ℝ) • Pi.single j (1 : ℝ), t) : (Fin d → ℝ) × ℝ) = (y, t) := by
        simp
      have hd2 := ((hcons_cd.differentiable one_ne_zero) (y, t)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline hline0.symm
      have hu := hd2.unique hd1
      have hu' : fderiv ℝ (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) =>
          f (Fin.cons (α := fun _ ↦ ℝ) t y)) (y, t) (Pi.single j (1 : ℝ), (0 : ℝ)) =
          fderiv ℝ f (Fin.cons (α := fun _ ↦ ℝ) t y) (Pi.single j.succ (1 : ℝ)) := hu
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
      exact hu'
    have hjensen : ∀ y (j : Fin d),
        (coordPartial j g y) ^ 2 ≤
          ∫ t in (0 : ℝ)..1, (coordPartial j.succ f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2 := by
      intro y j
      rw [hg_deriv y j]
      let h : ℝ → ℝ := fun t ↦ coordPartial j.succ f (Fin.cons (α := fun _ ↦ ℝ) t y)
      have hcont_t : Continuous h := by
        have hc : Continuous (coordPartial j.succ f) :=
          (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact hc.comp (continuous_pi fun k ↦
          Fin.cases continuous_id (fun _ ↦ continuous_const) k)
      have hi_h : IntervalIntegrable h volume 0 1 := hcont_t.intervalIntegrable 0 1
      have hi_h2 : IntervalIntegrable (fun t ↦ (h t) ^ 2) volume 0 1 :=
        (hcont_t.pow 2).intervalIntegrable 0 1
      let m := ∫ t in (0 : ℝ)..1, h t
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (h t - m) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ ↦ sq_nonneg _)
      have hexp : (fun t ↦ (h t - m) ^ 2) =
          fun t ↦ ((h t) ^ 2 - 2 * m * h t) + m ^ 2 := by ext t; ring
      rw [hexp, intervalIntegral.integral_add
          (hi_h2.sub (hi_h.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hi_h2 (hi_h.const_mul _),
        intervalIntegral.integral_const_mul] at hnn
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hnn
      dsimp [m] at hnn
      linarith
    have h1d_slice : ∀ y : Fin d → ℝ,
        4 * Real.pi ^ 2 * ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2 ≤
          ∫ t in (0 : ℝ)..1, (coordPartial 0 f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2 := by
      intro y
      let φ : ℝ → ℝ := fun t ↦ f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y
      have hφ_cd : ContDiff ℝ 1 φ := by
        have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t y) :=
          contDiff_pi.mpr (fun k ↦ Fin.cases contDiff_id (fun _ ↦ contDiff_const) k)
        exact (hf.comp hlin).sub contDiff_const
      have hφ_per : Function.Periodic φ 1 := by
        intro t
        have hu : Fin.cons (α := fun _ ↦ ℝ) (t + 1) y =
            Function.update (Fin.cons (α := fun _ ↦ ℝ) t y) 0 (t + 1) := by
          ext k; refine Fin.cases (by simp) (fun _ ↦ by simp) k
        dsimp [φ]; rw [hu]; simpa using hp (Fin.cons (α := fun _ ↦ ℝ) t y) 0
      have hφ_mean : ∫ t in (0 : ℝ)..1, φ t = 0 := by
        have hc : Continuous (fun t ↦ f (Fin.cons (α := fun _ ↦ ℝ) t y)) := by
          refine hf.continuous.comp (continuous_pi fun k ↦ ?_)
          cases k using Fin.cases with
          | zero => exact continuous_id
          | succ _ => exact continuous_const
        dsimp [φ]
        rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const]
        simp [g]
      have hw := wirtinger_unit_period hφ_cd hφ_per hφ_mean
      have hd : ∀ t, deriv φ t = coordPartial 0 f (Fin.cons (α := fun _ ↦ ℝ) t y) := by
        intro t
        have h0 := (hasDerivAt_insertNth_coordPartial (0 : Fin (d + 1)) y
          (hf.differentiable one_ne_zero) t).sub_const (g y)
        simpa [φ, Fin.insertNth_zero] using h0.deriv
      simpa [φ, hd] using hw
    have h_orth : ∀ y : Fin d → ℝ,
        ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2 =
          (∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2) + (g y) ^ 2 := by
      intro y
      have hc : Continuous (fun t ↦ f (Fin.cons (α := fun _ ↦ ℝ) t y)) := by
        refine hf.continuous.comp (continuous_pi fun k ↦ ?_)
        cases k using Fin.cases with
        | zero => exact continuous_id
        | succ _ => exact continuous_const
      have hi1 : IntervalIntegrable (fun t ↦ (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2)
          volume 0 1 := ((hc.sub continuous_const).pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable
          (fun t ↦ 2 * g y * (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y)) volume 0 1 :=
        (continuous_const.mul (hc.sub continuous_const)).intervalIntegrable 0 1
      have hi3 : IntervalIntegrable (fun _ : ℝ ↦ (g y) ^ 2) volume 0 1 := intervalIntegrable_const
      have h_exp : (fun t ↦ (f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2) =
          fun t ↦ ((f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2 +
            2 * g y * (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y)) + (g y) ^ 2 := by
        ext t; ring
      rw [h_exp, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const]
      simp [g]
    have h_fub_sq : ∫ x in closedUnitCube (d + 1), (f x) ^ 2 =
        (∫ y in closedUnitCube d, ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2)
        +
        ∫ y in closedUnitCube d, (g y) ^ 2 := by
      have hf2 := integral_closedUnitCube_fubini (0 : Fin (d + 1)) (g := fun x ↦ (f x) ^ 2)
        (hf.continuous.pow 2)
      have hf2' : ∫ x in closedUnitCube (d + 1), (f x) ^ 2 =
          ∫ y in closedUnitCube d, ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2 := by
        simpa [Fin.insertNth_zero] using hf2
      simp_rw [h_orth] at hf2'
      rw [hf2']
      have hcont_g : Continuous g := hg_cd.continuous
      have hc_fub : Continuous
          (fun y ↦ ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2) :=
        continuous_integral_cons (G := fun x ↦ (f x) ^ 2) (hf.continuous.pow 2)
      have hc1 : Continuous
          (fun y ↦ ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2) := by
        have heq : (fun y ↦ ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2) =
            fun y ↦ (∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2) - (g y) ^ 2 := by
          ext y; rw [h_orth y]; ring
        rw [heq]
        exact hc_fub.sub (hcont_g.pow 2)
      exact integral_add (hc1.continuousOn.integrableOn_compact (isCompact_closedUnitCube d))
        ((hcont_g.pow 2).continuousOn.integrableOn_compact (isCompact_closedUnitCube d))
    have h_fub_grad0 : ∫ x in closedUnitCube (d + 1), (coordPartial 0 f x) ^ 2 =
        ∫ y in closedUnitCube d, ∫ t in (0 : ℝ)..1,
          (coordPartial 0 f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2 := by
      have hc : Continuous (fun x ↦ (coordPartial 0 f x) ^ 2) :=
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
      simpa [Fin.insertNth_zero] using integral_closedUnitCube_fubini (0 : Fin (d + 1)) hc
    have h_fub_grad_succ : ∀ j : Fin d,
        ∫ x in closedUnitCube (d + 1), (coordPartial j.succ f x) ^ 2 =
          ∫ y in closedUnitCube d, ∫ t in (0 : ℝ)..1,
            (coordPartial j.succ f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2 := by
      intro j
      have hc : Continuous (fun x ↦ (coordPartial j.succ f x) ^ 2) :=
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
      simpa [Fin.insertNth_zero] using integral_closedUnitCube_fubini (0 : Fin (d + 1)) hc
    have h_int_1d : 4 * Real.pi ^ 2 *
        ∫ y in closedUnitCube d, ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2 ≤
        ∫ x in closedUnitCube (d + 1), (coordPartial 0 f x) ^ 2 := by
      rw [h_fub_grad0, ← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ (measurableSet_closedUnitCube d) (fun y _ ↦ h1d_slice y)
      · have heq : (fun y ↦ 4 * Real.pi ^ 2 *
              ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y) - g y) ^ 2) =
            fun y ↦ 4 * Real.pi ^ 2 *
              ((∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2) - (g y) ^ 2) := by
          ext y; rw [h_orth y]; ring
        rw [heq]
        have hc_fub : Continuous
            (fun y ↦ ∫ t in (0 : ℝ)..1, (f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2) :=
          continuous_integral_cons (G := fun x ↦ (f x) ^ 2) (hf.continuous.pow 2)
        exact (continuous_const.mul
          (hc_fub.sub (hg_cd.continuous.pow 2))).continuousOn.integrableOn_compact
          (isCompact_closedUnitCube d)
      · have hc0 : Continuous (fun x ↦ (coordPartial 0 f x) ^ 2) :=
          ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
        have hc_fub : Continuous (fun y ↦ ∫ t in (0 : ℝ)..1,
            (coordPartial 0 f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2) :=
          continuous_integral_cons (G := fun x ↦ (coordPartial 0 f x) ^ 2) hc0
        exact hc_fub.continuousOn.integrableOn_compact (isCompact_closedUnitCube d)
    have h_int_succ : ∀ j : Fin d,
        ∫ y in closedUnitCube d, (coordPartial j g y) ^ 2 ≤
          ∫ x in closedUnitCube (d + 1), (coordPartial j.succ f x) ^ 2 := by
      intro j
      rw [h_fub_grad_succ j]
      refine setIntegral_mono_on ?_ ?_ (measurableSet_closedUnitCube d) (fun y _ ↦ hjensen y j)
      · have hc : Continuous (fun y ↦ (coordPartial j g y) ^ 2) :=
          ((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
        exact hc.continuousOn.integrableOn_compact (isCompact_closedUnitCube d)
      · have hc : Continuous (fun x ↦ (coordPartial j.succ f x) ^ 2) :=
          ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
        have hc_fub : Continuous (fun y ↦ ∫ t in (0 : ℝ)..1,
            (coordPartial j.succ f (Fin.cons (α := fun _ ↦ ℝ) t y)) ^ 2) :=
          continuous_integral_cons (G := fun x ↦ (coordPartial j.succ f x) ^ 2) hc
        exact hc_fub.continuousOn.integrableOn_compact (isCompact_closedUnitCube d)
    rw [Fin.sum_univ_succ, h_fub_sq, mul_add]
    have hsum_le : ∑ j : Fin d, ∫ y in closedUnitCube d, (coordPartial j g y) ^ 2 ≤
        ∑ j : Fin d, ∫ x in closedUnitCube (d + 1), (coordPartial j.succ f x) ^ 2 :=
      Finset.sum_le_sum (fun j _ ↦ h_int_succ j)
    linarith

/-- **Sharp Poincaré–Wirtinger inequality for `C¹` periodic functions on the unit cell**: if
`f : ℝᵈ → ℝ` is `C¹`, `ℤᵈ`-periodic (shifting any one coordinate by `1` preserves it) and has
mean zero over `[0, 1]ᵈ`, then `4 π² ∫ f² ≤ ∑ᵢ ∫ (∂ᵢ f)²`. -/
theorem periodic_c1_poincare_sharp {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ (x : Fin d → ℝ) (i : Fin d), f (Function.update x i (x i + 1)) = f x)
    (hmean : ∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1), f x = 0) :
    4 * Real.pi ^ 2 * ∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1), (f x) ^ 2 ≤
      ∑ i : Fin d, ∫ x in Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1),
        (fderiv ℝ f x (Pi.single i 1)) ^ 2 :=
  poincare_closedUnitCube hf hp hmean

end

end AnalysisBase.Sobolev
