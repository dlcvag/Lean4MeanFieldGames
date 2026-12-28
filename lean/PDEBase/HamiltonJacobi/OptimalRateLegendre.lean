/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLagrangian
import PDEBase.HamiltonJacobi.TonelliHamiltonianBasics
import PDEBase.HamiltonJacobi.BackwardCharacteristicsRateAux

/-!
# The Legendre bridge for the optimal rate

Helper file for `PDEBase.HamiltonJacobi.OptimalRate` (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 1169–1306).

A Tonelli Hamiltonian `H` is a Tonelli function in its second variable
(`IsTonelliHamiltonian.isPeriodicTonelli`), and its Legendre transform `L = hamOfTonelli H` is again
Tonelli, with the same constant, and has `H` as its Hamiltonian. This lets the results of
`PDEBase.Control` on calibrated curves of a Tonelli Lagrangian apply to a backward characteristic
of a Tonelli Hamiltonian.

## Main declarations

* `PDEBase.HamiltonJacobi.isPeriodicTonelli_hamOfTonelli`: `hamOfTonelli H` is Tonelli.
* `PDEBase.HamiltonJacobi.hamOfTonelli_hamOfTonelli`: the Legendre transform is an involution.
* `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_eq_hamOfTonelli`.
* `PDEBase.HamiltonJacobi.backwardCharacteristic_momentum`: along a backward characteristic `ξ`
  of a cell solution `v`, `v` is differentiable at `ξ t` and `ξ' = D_pH(ξ, p + Dv(ξ))`, with
  `H(ξ, p + Dv(ξ)) = H̄(p)`. -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Interval

namespace PDEBase.HamiltonJacobi

open PDEBase.Control AnalysisBase.Domains

noncomputable section

section Legendre

variable {n : ℕ} {θ : ℝ} {H : Euc n → Euc n → ℝ}

/-- `D_v H` is `C¹` jointly, for a Tonelli `H`. -/
private lemma contDiff_DvL_aux (hH : IsPeriodicTonelli H θ) :
    ContDiff ℝ 1 (fun z : Euc n × Euc n => DvL H z.1 z.2) := by
  have hs := isSmooth_zero_of_periodicTonelli hH
  have heq : (fun z : Euc n × Euc n => DvL H z.1 z.2) =
      fun z => (InnerProductSpace.toDual ℝ (Euc n)).symm
        ((fderiv ℝ (Function.uncurry H) z).comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))) := by
    funext z; unfold DvL gradient; rw [hs.fderiv_right]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm.contDiff.comp
    ((hH.contDiff.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const)

/-- The derivative of `(y, p) ↦ hamOfTonelli H y p`: `(-D_xH(y, v), v)`, `v = velOfMom H y p`. -/
private lemma hasFDerivAt_ham_aux (hH : IsPeriodicTonelli H θ) (y p : Euc n) :
    HasFDerivAt (Function.uncurry (hamOfTonelli H))
      ((innerSL ℝ (-DxL H y (velOfMom H y p))).comp (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ (velOfMom H y p)).comp (ContinuousLinearMap.snd ℝ _ _)) (y, p) := by
  let E := Euc n
  let v := velOfMom H y p
  have hv : DvL H y v = p := DvL_velOfMom' hH y p
  have hs := isSmooth_zero_of_periodicTonelli hH
  have hv_cd : ContDiff ℝ 1 (Function.uncurry (velOfMom H)) := contDiff_velOfMom hH
  have hv_diff : HasFDerivAt (Function.uncurry (velOfMom H))
      (fderiv ℝ (Function.uncurry (velOfMom H)) (y, p)) (y, p) :=
    (hv_cd.differentiable one_ne_zero (y, p)).hasFDerivAt
  have h1 : HasFDerivAt (fun z : E × E => inner ℝ z.2 (velOfMom H z.1 z.2))
      ((innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ E E) +
        (innerSL ℝ p).comp (fderiv ℝ (Function.uncurry (velOfMom H)) (y, p))) (y, p) := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := (y, p))).inner ℝ hv_diff
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dy, dp⟩ => ?_)
    simp [real_inner_comm, v]
    ring
  have h2 : HasFDerivAt (fun z : E × E => H z.1 (velOfMom H z.1 z.2))
      ((fderiv ℝ (Function.uncurry H) (y, v)).comp
        ((ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ (Function.uncurry (velOfMom H)) (y, p))))
      (y, p) := by
    change HasFDerivAt (Function.uncurry H ∘ fun z : E × E => (z.1, velOfMom H z.1 z.2)) _ (y, p)
    exact (hs.hasFDerivAt_uncurry (y, v)).comp (y, p)
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := (y, p))).prodMk hv_diff)
  have hsub := h1.sub h2
  refine hsub.congr_fderiv (ContinuousLinearMap.ext fun ⟨dy, dp⟩ => ?_)
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, innerSL_apply_apply, inner_neg_left]
  rw [hs.fderiv_uncurry_apply y v dy (fderiv ℝ (Function.uncurry (velOfMom H)) (y, p) (dy, dp)),
    hv]
  ring

/-- The `p`-derivative of `hamOfTonelli H y` at `p` is `innerSL (velOfMom H y p)`. -/
lemma fderiv_hamOfTonelli (hH : IsPeriodicTonelli H θ) (y p : Euc n) :
    fderiv ℝ (hamOfTonelli H y) p = innerSL ℝ (velOfMom H y p) := by
  have h := (hasFDerivAt_ham_aux hH y p).comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) y p)
  change fderiv ℝ (Function.uncurry (hamOfTonelli H) ∘ Prod.mk y) p = _
  rw [h.fderiv]
  exact ContinuousLinearMap.ext fun dp => by simp

/-- `hamOfTonelli H y` is differentiable. -/
lemma differentiable_hamOfTonelli (hH : IsPeriodicTonelli H θ) (y : Euc n) :
    Differentiable ℝ (hamOfTonelli H y) := fun p => by
  have h := (hasFDerivAt_ham_aux hH y p).comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) y p)
  exact h.differentiableAt

/-- The gradient of `hamOfTonelli H y` at `p` is `velOfMom H y p`. -/
lemma gradient_hamOfTonelli (hH : IsPeriodicTonelli H θ) (y p : Euc n) :
    gradient (hamOfTonelli H y) p = velOfMom H y p := by
  unfold gradient
  rw [fderiv_hamOfTonelli hH]
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm_apply_apply _

/-- `hamOfTonelli H` is `C²` jointly. -/
private lemma contDiff_two_ham (hH : IsPeriodicTonelli H θ) :
    ContDiff ℝ 2 (Function.uncurry (hamOfTonelli H)) := by
  have hV : ContDiff ℝ 1 (Function.uncurry (velOfMom H)) := contDiff_velOfMom hH
  have hfd : fderiv ℝ (Function.uncurry (hamOfTonelli H)) = fun z : Euc n × Euc n =>
      (innerSL ℝ (-DxL H z.1 (velOfMom H z.1 z.2))).comp (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ (velOfMom H z.1 z.2)).comp (ContinuousLinearMap.snd ℝ _ _) := by
    funext z
    exact (hasFDerivAt_ham_aux hH z.1 z.2).fderiv
  have hDx : ContDiff ℝ 1 (fun z : Euc n × Euc n => DxL H z.1 (velOfMom H z.1 z.2)) :=
    (contDiff_DxL' hH).comp (contDiff_fst.prodMk hV)
  have hI : ContDiff ℝ 1 (fun z : Euc n × Euc n => (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
      (-DxL H z.1 (velOfMom H z.1 z.2))) :=
    (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).contDiff.comp hDx.neg
  have hI2 : ContDiff ℝ 1 (fun z : Euc n × Euc n => (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
      (velOfMom H z.1 z.2)) :=
    (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).contDiff.comp hV
  have hdiff : Differentiable ℝ (Function.uncurry (hamOfTonelli H)) := fun z =>
    (hasFDerivAt_ham_aux hH z.1 z.2).differentiableAt
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, by simp, ?_⟩
  rw [hfd]
  exact (hI.clm_comp contDiff_const).add (hI2.clm_comp contDiff_const)

/-- Cauchy–Schwarz for a nonnegative symmetric bilinear form. -/
private lemma cs_form (S : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) (hsymm : ∀ x y, S x y = S y x)
    (hpos : ∀ x, 0 ≤ S x x) (x w : Euc n) : S x w ^ 2 ≤ S x x * S w w := by
  have h : ∀ t : ℝ, 0 ≤ S w w * (t * t) + (2 * S x w) * t + S x x := by
    intro t
    have := hpos (x + t • w)
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul] at this
    rw [hsymm w x] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-- The inverse of a symmetric operator with Hessian bounds has the same bounds. -/
private lemma inv_bounds {θ : ℝ} (hθ : 0 < θ) (S : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hlow : ∀ x, θ * ‖x‖ ^ 2 ≤ S x x)
    (hup : ∀ x, S x x ≤ θ⁻¹ * ‖x‖ ^ 2) (D : Euc n →L[ℝ] Euc n)
    (hD : ∀ x, D ((InnerProductSpace.toDual ℝ (Euc n)).symm (S x)) = x) (w : Euc n) :
    θ * ‖w‖ ^ 2 ≤ inner ℝ (D w) w ∧ inner ℝ (D w) w ≤ θ⁻¹ * ‖w‖ ^ 2 := by
  set A : Euc n →ₗ[ℝ] Euc n :=
    ((InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.comp S).toLinearMap with hA
  have hAx : ∀ x, A x = (InnerProductSpace.toDual ℝ (Euc n)).symm (S x) := fun x => rfl
  have hinner : ∀ x y, inner ℝ (A x) y = S x y := fun x y => by
    rw [hAx, InnerProductSpace.toDual_symm_apply]
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : S x x = 0 := by rw [← hinner, hx, inner_zero_left]
    have := hlow x
    rw [h0] at this
    have hx2 : ‖x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x‖]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  obtain ⟨x, hxw⟩ := LinearMap.injective_iff_surjective.mp hinj w
  have hDw : D w = x := by rw [← hxw, hAx]; exact hD x
  have hSxx : inner ℝ (D w) w = S x x := by
    rw [hDw, ← hxw, real_inner_comm, hinner]
  have hSxw : S x w = ‖w‖ ^ 2 := by
    rw [← hinner, hxw, real_inner_self_eq_norm_sq]
  rw [hSxx]
  refine ⟨?_, ?_⟩
  · have hcs := cs_form S hsymm (fun x => (mul_nonneg hθ.le (sq_nonneg _)).trans (hlow x)) x w
    rw [hSxw] at hcs
    have hww := hup w
    by_cases hw : w = 0
    · subst hw
      simpa using (mul_nonneg hθ.le (sq_nonneg ‖x‖)).trans (hlow x)
    · have hwp : 0 < ‖w‖ ^ 2 := by positivity
      have hSxx0 : 0 ≤ S x x := (mul_nonneg hθ.le (sq_nonneg _)).trans (hlow x)
      have h1 : (‖w‖ ^ 2) ^ 2 ≤ S x x * (θ⁻¹ * ‖w‖ ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left hww hSxx0)
      have h2 : ‖w‖ ^ 2 ≤ S x x * θ⁻¹ := by
        have : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ (S x x * θ⁻¹) * ‖w‖ ^ 2 := by nlinarith [h1]
        exact le_of_mul_le_mul_right this hwp
      calc θ * ‖w‖ ^ 2 ≤ θ * (S x x * θ⁻¹) := mul_le_mul_of_nonneg_left h2 hθ.le
        _ = S x x := by field_simp
  · have hxn : θ * ‖x‖ ≤ ‖w‖ := by
      have h1 : S x x ≤ ‖w‖ * ‖x‖ := by
        have : S x x = inner ℝ w x := by rw [← hxw, hinner]
        rw [this]; exact real_inner_le_norm w x |>.trans (le_of_eq (by ring))
      by_cases hx : x = 0
      · simp [hx]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have := hlow x
        nlinarith [mul_pos hxp hxp]
    have h1 : S x x ≤ ‖w‖ * ‖x‖ := by
      have : S x x = inner ℝ w x := by rw [← hxw, hinner]
      rw [this]; exact real_inner_le_norm w x |>.trans (le_of_eq (by ring))
    have hxle : ‖x‖ ≤ θ⁻¹ * ‖w‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hθ]; linarith
    calc S x x ≤ ‖w‖ * ‖x‖ := h1
      _ ≤ ‖w‖ * (θ⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_left hxle (norm_nonneg _)
      _ = θ⁻¹ * ‖w‖ ^ 2 := by ring

/-- **The Legendre transform of a Tonelli function is Tonelli**: if `H` is a periodic Tonelli
function with constant `θ`, so is `hamOfTonelli H`, with the same constant (`D²L = (D²H)⁻¹`). -/
theorem isPeriodicTonelli_hamOfTonelli (hH : IsPeriodicTonelli H θ) :
    IsPeriodicTonelli (hamOfTonelli H) θ := by
  have key : ∀ y q w : Euc n, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (hamOfTonelli H y)) q w w ∧
      fderiv ℝ (fderiv ℝ (hamOfTonelli H y)) q w w ≤ θ⁻¹ * ‖w‖ ^ 2 := by
    intro y q w
    set u := velOfMom H y q with hu
    have hq : DvL H y u = q := DvL_velOfMom' hH y q
    have hVd : DifferentiableAt ℝ (velOfMom H y) q :=
      (((contDiff_velOfMom hH).differentiable one_ne_zero) (y, q)).comp q
        (differentiableAt_const y |>.prodMk differentiableAt_id)
    set D := fderiv ℝ (velOfMom H y) q with hDdef
    have hfd1 : fderiv ℝ (fderiv ℝ (hamOfTonelli H y)) q =
        (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).comp D := by
      have hfun : fderiv ℝ (hamOfTonelli H y) = fun q => innerSL ℝ (velOfMom H y q) :=
        funext (fderiv_hamOfTonelli hH y)
      rw [hfun]
      exact ((innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).hasFDerivAt.comp q hVd.hasFDerivAt).fderiv
    have hhess : fderiv ℝ (fderiv ℝ (hamOfTonelli H y)) q w w = inner ℝ (D w) w := by
      rw [hfd1]; simp
    rw [hhess]
    set S := fderiv ℝ (fderiv ℝ (H y)) u with hS
    have hsymm : ∀ a b, S a b = S b a :=
      fun a b => ((hH.contDiff.comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ 2 (H y)).contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (H y)) u :=
      ((hH.contDiff_right y).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero u
    have hcomp : HasFDerivAt (DvL H y)
        ((InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.comp S) u :=
      (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.hasFDerivAt.comp u
        hdiff1.hasFDerivAt
    have hVd' : HasFDerivAt (velOfMom H y) D (DvL H y u) := by rw [hq]; exact hVd.hasFDerivAt
    have hid : HasFDerivAt (fun x => velOfMom H y (DvL H y x)) (ContinuousLinearMap.id ℝ _) u := by
      have : (fun x => velOfMom H y (DvL H y x)) = id := funext (velOfMom_DvL' hH y)
      rw [this]; exact hasFDerivAt_id u
    have hD : ∀ x, D ((InnerProductSpace.toDual ℝ (Euc n)).symm (S x)) = x := fun x => by
      have := (hVd'.comp u hcomp).unique hid
      exact (congrArg (fun T => T x) this)
    exact inv_bounds hH.theta_pos S hsymm (fun x => hH.hess_lower y u x)
      (fun x => hH.hess_upper y u x) D hD w
  exact ⟨hH.theta_pos, fun v k y => hamOfTonelli_periodic hH k y v, contDiff_two_ham hH,
    fun y q w => (key y q w).1, fun y q w => (key y q w).2⟩

/-- **The Legendre transform is an involution**: `hamOfTonelli (hamOfTonelli H) = H`. -/
theorem hamOfTonelli_hamOfTonelli (hH : IsPeriodicTonelli H θ) :
    hamOfTonelli (hamOfTonelli H) = H := by
  have hHs := isPeriodicTonelli_hamOfTonelli hH
  funext y p
  have hD : ∀ w, DvL (hamOfTonelli H) y w = velOfMom H y w := fun w => by
    unfold DvL; exact gradient_hamOfTonelli hH y w
  have hv : velOfMom (hamOfTonelli H) y p = DvL H y p := by
    refine (existsUnique_DvL_eq' hHs y p).unique (DvL_velOfMom' hHs y p) ?_
    rw [hD, velOfMom_DvL' hH]
  rw [show hamOfTonelli (hamOfTonelli H) y p = inner ℝ p (velOfMom (hamOfTonelli H) y p) -
    hamOfTonelli H y (velOfMom (hamOfTonelli H) y p) from rfl, hv]
  have h1 : velOfMom H y (DvL H y p) = p := velOfMom_DvL' hH y p
  have h2 : hamOfTonelli H y (DvL H y p) = inner ℝ (DvL H y p) p - H y p := by
    unfold hamOfTonelli; rw [h1]
  rw [h2, real_inner_comm]
  ring

/-- **The Lagrangian of a Tonelli function is its Legendre transform**:
`lagrangianOfHamiltonian H = hamOfTonelli H`. -/
theorem lagrangianOfHamiltonian_eq_hamOfTonelli (hH : IsPeriodicTonelli H θ) :
    lagrangianOfHamiltonian H = hamOfTonelli H := by
  have := lagrangianOfHamiltonian_hamOfTonelli (isPeriodicTonelli_hamOfTonelli hH)
  rwa [hamOfTonelli_hamOfTonelli hH] at this

/-! ### The shift by `p` -/

/-- Subtracting the linear function `⟪p, ·⟫` from a Tonelli function gives a Tonelli function
(a public copy of the private lemma of `PDEBase.Control.BackwardCharacteristics`). -/
theorem optRate_isPeriodicTonelli_sub_inner {L : Euc n → Euc n → ℝ} (hL : IsPeriodicTonelli L θ)
    (p : Euc n) : IsPeriodicTonelli (fun y w => L y w - inner ℝ p w) θ := by
  let ℓ : Euc n →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc n) p
  have hfd_sub : ∀ y u : Euc n,
      fderiv ℝ (fun w => L y w - inner ℝ p w) u = fderiv ℝ (L y) u - ℓ := by
    intro y u
    have hdiffL : DifferentiableAt ℝ (L y) u :=
      (hL.contDiff_right y).differentiable (by norm_num) u
    have heq : (fun w => L y w - inner ℝ p w) = fun w => L y w - ℓ w := rfl
    rw [heq]
    exact (hdiffL.hasFDerivAt.sub ℓ.hasFDerivAt).fderiv
  have hhess : ∀ y v : Euc n,
      fderiv ℝ (fderiv ℝ (fun w => L y w - inner ℝ p w)) v = fderiv ℝ (fderiv ℝ (L y)) v := by
    intro y v
    have hfn : fderiv ℝ (fun w => L y w - inner ℝ p w) = fun u => fderiv ℝ (L y) u - ℓ :=
      funext (hfd_sub y)
    rw [hfn, fderiv_sub_const]
  refine ⟨hL.theta_pos, fun v k y => ?_, ?_, fun y v w => ?_, fun y v w => ?_⟩
  · change (fun z => L z v) (y + WithLp.toLp 2 fun i => (k i : ℝ)) - inner ℝ p v =
      L y v - inner ℝ p v
    rw [hL.periodic v k y]
  · let ℓ₂ : Euc n × Euc n →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc n))
    have hun : Function.uncurry (fun y w => L y w - inner ℝ p w) =
        fun q => Function.uncurry L q - ℓ₂ q := rfl
    rw [hun]
    exact hL.contDiff.sub (ℓ₂.contDiff.of_le le_top)
  · rw [hhess y v]
    exact hL.hess_lower y v w
  · rw [hhess y v]
    exact hL.hess_upper y v w

/-- The Hamiltonian of the shifted Lagrangian is the shifted Hamiltonian. -/
theorem optRate_hamOfTonelli_sub_inner {L : Euc n → Euc n → ℝ} (hL : IsPeriodicTonelli L θ)
    (p y q : Euc n) :
    hamOfTonelli (fun z w => L z w - inner ℝ p w) y q = hamOfTonelli L y (p + q) := by
  have hLp := optRate_isPeriodicTonelli_sub_inner hL p
  rw [hamOfTonelli_eq_iSup hLp y q, hamOfTonelli_eq_iSup hL y (p + q)]
  refine iSup_congr fun v => ?_
  rw [inner_add_left]
  ring

/-- The velocity gradient of the shifted Lagrangian. -/
lemma optRate_DvL_sub_inner {L : Euc n → Euc n → ℝ} (hL : IsPeriodicTonelli L θ) (p y w : Euc n) :
    DvL (fun z w => L z w - inner ℝ p w) y w = DvL L y w - p := by
  let ℓ : Euc n →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc n) p
  have hdiffL : DifferentiableAt ℝ (L y) w := (hL.contDiff_right y).differentiable (by norm_num) w
  have heq : (fun u => L y u - inner ℝ p u) = fun u => L y u - ℓ u := rfl
  have hfd : fderiv ℝ (fun u => L y u - inner ℝ p u) w = fderiv ℝ (L y) w - ℓ := by
    rw [heq]; exact (hdiffL.hasFDerivAt.sub ℓ.hasFDerivAt).fderiv
  unfold DvL gradient
  rw [hfd, map_sub]
  congr 1
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm_apply_apply p

end Legendre

section Momentum

variable {n : ℕ} {θ : ℝ} {H : Euc n → Euc n → ℝ}

/-- For a `C¹` curve on `(-∞, 0]`, the fundamental theorem of calculus on `[a, b]`. -/
private lemma integral_deriv_Icc {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0)) {a b : ℝ}
    (hab : a < b) (hb : b ≤ 0) :
    IntervalIntegrable (deriv ξ) volume a b ∧ ∫ s in a..b, deriv ξ s = ξ b - ξ a := by
  have ha : a < 0 := lt_of_lt_of_le hab hb
  obtain ⟨hint, -⟩ := integral_deriv_of_contDiffOn_Iic hξ ha
  have hint' : IntervalIntegrable (deriv ξ) volume a b :=
    hint.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le ha.le]; exact Icc_subset_Icc le_rfl hb)
  refine ⟨hint', ?_⟩
  have hcont : ContinuousOn ξ (Icc a b) := hξ.continuousOn.mono (fun s hs => hs.2.trans hb)
  refine integral_eq_sub_of_hasDeriv_right_of_le hab.le hcont (fun s hs => ?_) hint'
  have hs0 : s < 0 := lt_of_lt_of_le hs.2 hb
  have hd : DifferentiableAt ℝ ξ s :=
    (hξ.contDiffAt (Iic_mem_nhds hs0)).differentiableAt one_ne_zero
  exact hd.hasDerivAt.hasDerivWithinAt

/-- `deriv ξ` is continuous on `(-∞, 0)` for a curve that is `C¹` on `(-∞, 0]`. -/
private lemma continuousOn_deriv_Iio {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0)) :
    ContinuousOn (deriv ξ) (Iio 0) :=
  (hξ.mono Iio_subset_Iic_self).continuousOn_deriv_of_isOpen isOpen_Iio le_rfl

/-- **The bridge from backward characteristics to Theorem 7.6.** The first part: translating a
backward characteristic of a Tonelli Hamiltonian into a calibrated curve of the Lagrangian
`L_p(y, w) = L(y, w) - ⟪p, w⟫`. -/
private lemma isCalibratedOn_of_backward {θ : ℝ} (hHT : IsPeriodicTonelli H θ) {p : Euc n} {c : ℝ}
    {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hξ : IsBackwardCharacteristic H p c v x ξ) :
    IsCalibratedOn (fun y w => hamOfTonelli H y w - inner ℝ p w) c v ξ (Iic 0) := by
  have lag := lagrangianOfHamiltonian_eq_hamOfTonelli hHT
  obtain ⟨hcd, -, -, hcal⟩ := hξ
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := by
    simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem MeasureTheory.volume
  have hdw : ∀ s : ℝ, s < 0 → derivWithin ξ (Iic 0) s = deriv ξ s := fun s hs =>
    derivWithin_of_mem_nhds (Iic_mem_nhds hs)
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Iic 0 := fun s hs => hs.2.trans hb
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨hsub, ?_, ?_, by simp⟩
    · exact (hcd.mono (by simpa [uIcc_of_le le_rfl] using hsub)).absolutelyContinuousOnInterval
    · simp
  have hAC : AbsolutelyContinuousOnInterval ξ a b :=
    (hcd.mono (by rw [uIcc_of_le hlt.le]; exact hsub)).absolutelyContinuousOnInterval
  obtain ⟨hLint, hid⟩ := hcal b a hlt hb
  rw [lag] at hLint hid
  obtain ⟨hdint, hdval⟩ := integral_deriv_Icc hcd hlt hb
  have hinn : IntervalIntegrable (fun s => inner ℝ p (deriv ξ s)) volume a b :=
    ⟨(innerSL ℝ p).integrable_comp hdint.1, (innerSL ℝ p).integrable_comp hdint.2⟩
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι a b →
      derivWithin ξ (Iic 0) s = deriv ξ s := by
    filter_upwards [hne] with s hs hmem
    rw [uIoc_of_le hlt.le] at hmem
    exact hdw s (lt_of_le_of_ne (hmem.2.trans hb) hs)
  have hae' : (fun s => hamOfTonelli H (ξ s) (deriv ξ s) - inner ℝ p (deriv ξ s)) =ᵐ[
      volume.restrict (Ι a b)] fun s => hamOfTonelli H (ξ s) (derivWithin ξ (Iic 0) s) -
      inner ℝ p (derivWithin ξ (Iic 0) s) := by
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).2 hae] with s hs
    rw [hs]
  have hinner : ∫ s in a..b, inner ℝ p (deriv ξ s) = inner ℝ p (ξ b - ξ a) := by
    have := (innerSL ℝ p).intervalIntegral_comp_comm hdint
    simpa [hdval] using this
  have e1 : ∫ s in a..b, (hamOfTonelli H (ξ s) (derivWithin ξ (Iic 0) s) -
        inner ℝ p (derivWithin ξ (Iic 0) s) + c) =
      ∫ s in a..b, ((hamOfTonelli H (ξ s) (deriv ξ s) + c) - inner ℝ p (deriv ξ s)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hs'
    rw [hs hs']; ring
  refine ⟨hsub, hAC, ?_, ?_⟩
  · exact ((hLint.sub hinn).congr_ae hae')
  · change v (ξ b) - v (ξ a) = ∫ s in a..b, (hamOfTonelli H (ξ s) (derivWithin ξ (Iic 0) s) -
        inner ℝ p (derivWithin ξ (Iic 0) s) + c)
    rw [e1, intervalIntegral.integral_sub (hLint.add intervalIntegrable_const) hinn, ← hid,
      hinner, inner_sub_right]
    ring

/-- The core of `backwardCharacteristic_momentum`, with the Legendre transform `L` of `H` as a
parameter. -/
private lemma momentum_aux {θ : ℝ} {L : Euc n → Euc n → ℝ} (hHT : IsPeriodicTonelli H θ)
    (hL : IsPeriodicTonelli L θ)
    (hHL : hamOfTonelli L = H) (lag : lagrangianOfHamiltonian H = L) {p : Euc n} {c : ℝ}
    {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n} (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p c v) (hξ : IsBackwardCharacteristic H p c v x ξ) {t : ℝ}
    (ht : t < 0) :
    DifferentiableAt ℝ v (ξ t) ∧ p + gradient v (ξ t) = DvL L (ξ t) (deriv ξ t) ∧
      H (ξ t) (p + gradient v (ξ t)) = c := by
  have hLp := optRate_isPeriodicTonelli_sub_inner hL p
  have hLpH : hamOfTonelli (fun y w => L y w - inner ℝ p w) = fun y q => H y (p + q) :=
    funext fun y => funext fun q => by rw [optRate_hamOfTonelli_sub_inner hL, hHL]
  have hu : IsCellSolution (hamOfTonelli (fun y w => L y w - inner ℝ p w)) 0 c v := by
    simpa [IsCellSolution, hLpH] using hcell
  have hcalL : IsCalibratedOn (fun y w => L y w - inner ℝ p w) c v ξ (Iic 0) := by
    have := isCalibratedOn_of_backward hHT hξ
    have hLH : hamOfTonelli H = L := (lagrangianOfHamiltonian_eq_hamOfTonelli hHT).symm.trans lag
    rwa [hLH] at this
  obtain ⟨hd, hg⟩ :=
    differentiableAt_backwardCharacteristic hLp hv hvp hu hξ.1 hcalL ht
  rw [optRate_DvL_sub_inner hL] at hg
  have hP : p + gradient v (ξ t) = DvL L (ξ t) (deriv ξ t) := by rw [hg]; abel
  refine ⟨hd, hP, ?_⟩
  -- the energy
  obtain ⟨hcd, -, -, hcal⟩ := hξ
  rw [lag] at hcal
  set a := t - 1 with ha
  have hat : a < t := by rw [ha]; linarith
  have hcont : ContinuousOn (fun r => L (ξ r) (deriv ξ r) + c) (Iio 0) := by
    have h1 : ContinuousOn (fun r => (ξ r, deriv ξ r)) (Iio 0) :=
      (hcd.continuousOn.mono Iio_subset_Iic_self).prodMk (continuousOn_deriv_Iio hcd)
    exact (hL.contDiff.continuous.comp_continuousOn h1).add continuousOn_const
  have hint : IntervalIntegrable (fun r => L (ξ r) (deriv ξ r) + c) volume a t :=
    (hcal t a hat ht.le).1.add intervalIntegrable_const
  have hF : HasDerivAt (fun s => ∫ r in a..s, (L (ξ r) (deriv ξ r) + c))
      (L (ξ t) (deriv ξ t) + c) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Iio t ht) (hcont.continuousAt (Iio_mem_nhds ht))
  have hξd : HasDerivAt ξ (deriv ξ t) t :=
    ((hcd.contDiffAt (Iic_mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have h1 : HasDerivAt (fun s => inner ℝ p (ξ s)) (inner ℝ p (deriv ξ t)) t := by
    exact (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt t hξd
  have h2 : HasDerivAt (fun s => v (ξ s)) (inner ℝ (gradient v (ξ t)) (deriv ξ t)) t := by
    have := hd.hasFDerivAt.comp_hasDerivAt t hξd
    rwa [← inner_gradient_left] at this
  have heq : (fun s => inner ℝ p (ξ s) + v (ξ s)) =ᶠ[𝓝 t]
      fun s => (∫ r in a..s, (L (ξ r) (deriv ξ r) + c)) + (inner ℝ p (ξ a) + v (ξ a)) := by
    filter_upwards [Ioo_mem_nhds hat ht] with s hs
    have := (hcal s a hs.1 hs.2.le).2
    linarith
  have hf := (hF.add_const (inner ℝ p (ξ a) + v (ξ a))).congr_of_eventuallyEq heq
  have hu1 := (h1.add h2).unique hf
  have hH : H (ξ t) = hamOfTonelli L (ξ t) := by rw [hHL]
  rw [hH, hP, ham_DvL_eq hL, ← hP, inner_add_left]
  linarith

/-- **Momentum along a backward characteristic** (Tran, Theorem 7.6 combined with
Theorem 6.11, `chapter-weakkam.tex`, lines 226–234, `chapter-convextorus.tex`, lines 645–658).
Let `H` be periodic, coercive and Tonelli, `v` a continuous periodic solution of the cell problem
at `p`, and `ξ` a backward characteristic of `v`. Then for every `t < 0`, `v` is differentiable at
`ξ t`, `H(ξ t, ·)` is differentiable at `P = p + Dv(ξ t)`, `ξ'(t) = D_pH(ξ t, P)` and
`H(ξ t, P) = H̄(p)`. -/
theorem backwardCharacteristic_momentum {θ : ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) {p : Euc n} {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n}
    (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ) :
    ∀ t : ℝ, t < 0 → DifferentiableAt ℝ v (ξ t) ∧
      DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t)) ∧
      deriv ξ t = gradient (H (ξ t)) (p + gradient v (ξ t)) ∧
      H (ξ t) (p + gradient v (ξ t)) = effectiveHamiltonian hH p := by
  intro t ht
  have hHT := hT.isPeriodicTonelli hH
  have hL := isPeriodicTonelli_hamOfTonelli hHT
  have hHL := hamOfTonelli_hamOfTonelli hHT
  have lag := lagrangianOfHamiltonian_eq_hamOfTonelli hHT
  obtain ⟨hd, hP, hen⟩ := momentum_aux hHT hL hHL lag hv hvp hcell hξ ht
  have hHy : H (ξ t) = hamOfTonelli (hamOfTonelli H) (ξ t) := by rw [hHL]
  refine ⟨hd, ?_, ?_, hen⟩
  · rw [hHy]; exact differentiable_hamOfTonelli hL _ _
  · rw [hHy, gradient_hamOfTonelli hL, hP, velOfMom_DvL' hL]

/-- The momentum `Dv(ξ t)` is continuous in `t` on `(-∞, 0)`. -/
theorem backwardCharacteristic_continuousOn_gradient {θ : ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ) {p : Euc n}
    {v : Euc n → ℝ} {x : Euc n} {ξ : ℝ → Euc n} (hv : Continuous v) (hvp : IsPeriodic v)
    (hcell : IsCellSolution H p (effectiveHamiltonian hH p) v)
    (hξ : IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ) :
    ContinuousOn (fun t => gradient v (ξ t)) (Iio 0) := by
  have hHT := hT.isPeriodicTonelli hH
  have hL := isPeriodicTonelli_hamOfTonelli hHT
  have hHL := hamOfTonelli_hamOfTonelli hHT
  have lag := lagrangianOfHamiltonian_eq_hamOfTonelli hHT
  have hcd := hξ.1
  have h1 : ContinuousOn (fun r => (ξ r, deriv ξ r)) (Iio 0) :=
    (hcd.continuousOn.mono Iio_subset_Iic_self).prodMk (continuousOn_deriv_Iio hcd)
  have h2 : ContinuousOn (fun r => DvL (hamOfTonelli H) (ξ r) (deriv ξ r) - p) (Iio 0) :=
    ((contDiff_DvL_aux hL).continuous.comp_continuousOn h1).sub continuousOn_const
  refine h2.congr fun t ht => ?_
  obtain ⟨-, hP, -⟩ := momentum_aux hHT hL hHL lag hv hvp hcell hξ ht
  change gradient v (ξ t) = DvL (hamOfTonelli H) (ξ t) (deriv ξ t) - p
  rw [← hP]; abel

end Momentum

end

end PDEBase.HamiltonJacobi
