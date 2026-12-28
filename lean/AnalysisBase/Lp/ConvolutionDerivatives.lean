/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Derivatives of a convolution

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Proposition 4.20 (p. 107): if `f ∈ C_c^k(ℝ^N)` and `g ∈ L¹_loc(ℝ^N)` then `f ⋆ g ∈ C^k(ℝ^N)` and
`D^α (f ⋆ g) = (D^α f) ⋆ g` for every multi-index `α` with `|α| ≤ k`.

The convolution is the book's, `(f ⋆ g)(x) = ∫ f(x - y) g(y) dy` (`conv`), equal to Mathlib's
`f ⋆[mul] g` (`conv_eq_convolution`). The derivatives `D^α f` are expressed through iterated
Fréchet derivatives: for every `j ≤ k` and every `j` directions `m`,
`D^j(f ⋆ g)(x) m = ((D^j f)(·) m ⋆ g)(x)` (`iteratedFDeriv_conv`). Choosing the directions among
the coordinate vectors gives `D^α` for `|α| = j`.
-/

open MeasureTheory Convolution

namespace AnalysisBase.Lp

variable {N : ℕ}

/-- The convolution of Brezis, Section 4.4: `(f ⋆ g)(x) = ∫ f(x - y) g(y) dy`, on `ℝ^N`
(Lebesgue measure). -/
noncomputable def conv (f g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, f (x - y) * g y

/-- Brezis's convolution is Mathlib's `convolution` for the product `ℝ × ℝ → ℝ`. -/
theorem conv_eq_convolution (f g : EuclideanSpace ℝ (Fin N) → ℝ) :
    conv f g = f ⋆[ContinuousLinearMap.mul ℝ ℝ] g := by
  ext x
  rw [convolution_def]
  unfold conv
  have := integral_sub_left_eq_self (fun t => (ContinuousLinearMap.mul ℝ ℝ) (f t) (g (x - t)))
    (volume : Measure (EuclideanSpace ℝ (Fin N))) x
  simpa using this

/-- Brezis, Proposition 4.20 (p. 107), smoothness: if `f` is `C^k` with compact support and `g`
is locally integrable, then `f ⋆ g` is `C^k` (`k` a natural number or `∞`). Rests on Mathlib's
`HasCompactSupport.contDiff_convolution_left`. -/
theorem contDiff_conv {k : ℕ∞} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) (hg : LocallyIntegrable g) :
    ContDiff ℝ k (conv f g) := by
  rw [conv_eq_convolution]
  exact hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- Brezis, Proposition 4.20 (p. 107), the case `k = 1` of the derivative formula: for `f` of
class `C¹` with compact support and `g` locally integrable, `∂_v (f ⋆ g) = (∂_v f) ⋆ g` for
every direction `v`; in particular (`v` a coordinate vector) `∇(f ⋆ g) = (∇f) ⋆ g`. -/
theorem fderiv_conv_apply {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hg : LocallyIntegrable g)
    (x v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (conv f g) x v = conv (fun z => fderiv ℝ f z v) g x := by
  set L := ContinuousLinearMap.mul ℝ ℝ
  have h1 : HasFDerivAt (conv f g) ((fderiv ℝ f ⋆[L.precompL (EuclideanSpace ℝ (Fin N)),
      volume] g) x) x := by
    rw [conv_eq_convolution]
    exact hc.hasFDerivAt_convolution_left L hf hg x
  rw [h1.fderiv, convolution_def]
  have hint := ((hc.fderiv ℝ).convolutionExists_left (L.precompL (EuclideanSpace ℝ (Fin N)))
    (hf.continuous_fderiv one_ne_zero) hg x)
  rw [ContinuousLinearMap.integral_apply hint, conv_eq_convolution, convolution_def]
  simp only [L, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.mul_apply']

/-- Differentiating `z ↦ φ z w`, for `φ` valued in `j`-linear maps, is evaluating `fderiv φ`. -/
private theorem fderiv_apply_multilinear {j : ℕ} {φ : EuclideanSpace ℝ (Fin N) →
      ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin N)) ℝ}
    {z : EuclideanSpace ℝ (Fin N)} (hφ : DifferentiableAt ℝ φ z)
    (w : Fin j → EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun y => φ y w) z v = fderiv ℝ φ z v w := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin N)) ℝ
    w).hasFDerivAt.comp z hφ.hasFDerivAt
  have h2 : (fun y => φ y w) = (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin j => EuclideanSpace ℝ (Fin N)) ℝ w) ∘ φ := rfl
  rw [h2, h.fderiv]
  rfl

/-- Brezis, Proposition 4.20 (p. 107), the derivative formula to every order `j ≤ k`: if
`f ∈ C_c^k(ℝ^N)` and `g ∈ L¹_loc(ℝ^N)` then `f ⋆ g ∈ C^k` and for `j ≤ k`, `x`, and `j`
directions `m`, `D^j(f ⋆ g)(x) m = ((D^j f)(·) m ⋆ g)(x)`. Taking `m` among the coordinate
vectors, this is `D^α (f ⋆ g) = (D^α f) ⋆ g` for `|α| = j`. The case `k = ∞` follows by
applying it to each `j`. Proved by induction on `j` from `fderiv_conv_apply`. -/
theorem iteratedFDeriv_conv {j : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ j f) (hc : HasCompactSupport f) (hg : LocallyIntegrable g)
    (x : EuclideanSpace ℝ (Fin N)) (m : Fin j → EuclideanSpace ℝ (Fin N)) :
    iteratedFDeriv ℝ j (conv f g) x m = conv (fun z => iteratedFDeriv ℝ j f z m) g x := by
  induction j generalizing f x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    have hF : ContDiff ℝ (j + 1 : ℕ) (conv f g) := by
      have := contDiff_conv (k := ((j + 1 : ℕ) : ℕ∞)) (f := f) (g := g) (by exact_mod_cast hf) hc hg
      exact_mod_cast this
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j (conv f g)) :=
      hF.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
    set fm : EuclideanSpace ℝ (Fin N) → ℝ := fun z => iteratedFDeriv ℝ j f z (Fin.tail m) with hfm
    have hfm1 : ContDiff ℝ 1 fm := by
      have h1 : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
        hf.iteratedFDeriv_right (by exact_mod_cast (Nat.add_comm 1 j).le)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin N)) ℝ
        (Fin.tail m)).contDiff.comp h1
    have hfmc : HasCompactSupport fm :=
      (hc.iteratedFDeriv j).comp_left (g := ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin j => EuclideanSpace ℝ (Fin N)) ℝ (Fin.tail m)) (map_zero _)
    have hfj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast Nat.le_succ j)
    have hih : ∀ y, iteratedFDeriv ℝ j (conv f g) y (Fin.tail m) = conv fm g y := fun y =>
      ih hfj hc y (Fin.tail m)
    have hdf : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_apply_multilinear (hdiff x), 
      show (fun y => iteratedFDeriv ℝ j (conv f g) y (Fin.tail m)) = conv fm g from funext hih,
      fderiv_conv_apply hfm1 hfmc hg]
    unfold conv
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hfm]
    rw [fderiv_apply_multilinear (hdf (x - y)), iteratedFDeriv_succ_apply_left]

end AnalysisBase.Lp
