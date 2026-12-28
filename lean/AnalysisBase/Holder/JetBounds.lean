/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Quantitative `C^{m,κ}` jet bounds, bilinear products and gradient shifts

On an open set `U ⊆ E` between real normed spaces, `HolderJetBound m κ K f U` packages `Cᵐ`
regularity on `U`, uniform operator-norm bounds `‖Dⁱf x‖ ≤ K` for `i ≤ m`, and the Hölder
bound `HolderOnWith K κ (iteratedFDeriv ℝ m f) U` (using Mathlib's `HolderOnWith` as in
`docs/HOLDER_PLAN.md`, and `iteratedFDeriv` since on an open set it coincides with
`iteratedFDerivWithin`). This file proves the following.

* **Sums and scalars:** `HolderJetBound.add`, `HolderJetBound.fun_add`, `HolderJetBound.neg`,
  `HolderJetBound.sub`, `HolderJetBound.smul`, `HolderJetBound.fun_smul`.
* **Descent from `C^{m+1}`:** `holderOnWith_iteratedFDeriv_of_norm_succ_le`,
  `HolderJetBound.of_contDiffOn_succ`, `HolderJetBound.holderOnWith_of_le`,
  `HolderJetBound.of_succ`: on a convex open set of diameter at most `d`, `‖D^{m+1}f‖ ≤ L` gives a
  `C^{m,κ}` bound `L * max 1 (d ^ (1 - κ))` for `κ ≤ 1`.
* **Derivative, isometry, and gradient shifts:** `norm_iteratedFDeriv_fderiv_sub`,
  `norm_iteratedFDeriv_comp_left_sub`, `norm_iteratedFDeriv_comp_left_sub_of_equiv`,
  `norm_iteratedFDeriv_comp_right_sub_of_equiv`, `HolderJetBound.comp_linearIsometry`,
  `HolderJetBound.fderiv`, `contDiffOn_gradient_of_isOpen`, `norm_iteratedFDeriv_gradient`,
  `norm_iteratedFDeriv_gradient_sub`, and `HolderJetBound.gradient`.
* **Bilinear products:** `norm_iteratedFDeriv_le_of_bilinear_of_isOpen`,
  `norm_iteratedFDeriv_sub_le_of_bilinear`, `HolderJetBound.bilinear_zero`, and
  `HolderJetBound.bilinear`, showing that `x ↦ B (f x) (g x)` has `C^{m,κ}` bound
  `2 ^ (m + 1) * max 1 (d ^ (1 - κ)) * ‖B‖₊ * K₁ * K₂`.

All results hold without finite-dimensionality (`[FiniteDimensional ℝ E]` is not needed anywhere;
the gradient shift needs only a real Hilbert space `[InnerProductSpace ℝ E] [CompleteSpace E]`).
The exponents require only `κ ≤ 1` (`0 < κ` is not used).

Sources: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Section 4.1 and Lemma 6.35 (`GilTru`); M. Giaquinta and L. Martinazzi, *An Introduction to the
Regularity Theory for Elliptic Systems, Harmonic Maps and Minimal Graphs*, Chapter 5
(`giaquinta2013introduction`).

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

open Filter Finset Set Topology
open scoped NNReal ENNReal Nat ContDiff

namespace AnalysisBase.Holder

/-- Quantitative `C^{m,κ}` bound `K` on a set `U`: `f` is `Cᵐ` on `U`, every derivative `Dⁱf` for
`i ≤ m` has norm at most `K` on `U`, and the top derivative `Dᵐf` is `(K, κ)`-Hölder on `U`. -/
structure HolderJetBound {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (m : ℕ) (κ K : ℝ≥0) (f : E → Z) (U : Set E) :
    Prop where
  contDiffOn : ContDiffOn ℝ m f U
  norm_iteratedFDeriv_le : ∀ i ≤ m, ∀ x ∈ U, ‖iteratedFDeriv ℝ i f x‖ ≤ K
  holderOnWith : HolderOnWith K κ (iteratedFDeriv ℝ m f) U

/-! ### `HolderOnWith` helpers and sums/scalars -/

section Basic

variable {E Z : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup Z]

/-- Characterization of `HolderOnWith` in normed groups via norms of differences. -/
theorem holderOnWith_of_norm_sub_le {K κ : ℝ≥0} {f : E → Z} {U : Set E}
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (κ : ℝ)) :
    HolderOnWith K κ f U := by
  intro x hx y hy
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  calc ENNReal.ofReal ‖f x - f y‖
      ≤ ENNReal.ofReal ((K : ℝ) * ‖x - y‖ ^ (κ : ℝ)) := ENNReal.ofReal_le_ofReal (hf x hx y hy)
    _ = (K : ℝ≥0∞) * (ENNReal.ofReal ‖x - y‖) ^ (κ : ℝ) := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) κ.coe_nonneg]

/-- Norm difference bound extracted from `HolderOnWith` in normed groups. -/
theorem norm_sub_le_of_holderOnWith {K κ : ℝ≥0} {f : E → Z} {U : Set E}
    (hf : HolderOnWith K κ f U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by
  simpa only [dist_eq_norm] using hf.dist_le hx hy

/-- Sums preserve `HolderOnWith` on any subset `U`. -/
theorem holderOnWith_add {K₁ K₂ κ : ℝ≥0} {f g : E → Z} {U : Set E}
    (hf : HolderOnWith K₁ κ f U) (hg : HolderOnWith K₂ κ g U) :
    HolderOnWith (K₁ + K₂) κ (f + g) U := by
  refine holderOnWith_of_norm_sub_le fun x hx y hy => ?_
  calc ‖(f + g) x - (f + g) y‖
      = ‖(f x - f y) + (g x - g y)‖ := by simp [sub_add_sub_comm]
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ (K₁ : ℝ) * ‖x - y‖ ^ (κ : ℝ) + (K₂ : ℝ) * ‖x - y‖ ^ (κ : ℝ) :=
        add_le_add (norm_sub_le_of_holderOnWith hf hx hy) (norm_sub_le_of_holderOnWith hg hx hy)
    _ = ((K₁ + K₂ : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by push_cast; ring

/-- Negation preserves `HolderOnWith` on any subset `U`. -/
theorem holderOnWith_neg {K κ : ℝ≥0} {f : E → Z} {U : Set E} (hf : HolderOnWith K κ f U) :
    HolderOnWith K κ (-f) U := by
  refine holderOnWith_of_norm_sub_le fun x hx y hy => ?_
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  exact norm_sub_le_of_holderOnWith hf hx hy

/-- Differences preserve `HolderOnWith` on any subset `U`. -/
theorem holderOnWith_sub {K₁ K₂ κ : ℝ≥0} {f g : E → Z} {U : Set E}
    (hf : HolderOnWith K₁ κ f U) (hg : HolderOnWith K₂ κ g U) :
    HolderOnWith (K₁ + K₂) κ (f - g) U := by
  simpa only [sub_eq_add_neg] using holderOnWith_add hf (holderOnWith_neg hg)

end Basic

section Algebra

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ E] in
/-- Scalar multiplication by a real constant scales `HolderOnWith` on `U` by `‖c‖₊`. -/
theorem holderOnWith_smul_real {K κ : ℝ≥0} {f : E → Z} {U : Set E} (hf : HolderOnWith K κ f U)
    (c : ℝ) : HolderOnWith (‖c‖₊ * K) κ (c • f) U := by
  refine holderOnWith_of_norm_sub_le fun x hx y hy => ?_
  calc ‖(c • f) x - (c • f) y‖
      = ‖c • (f x - f y)‖ := by simp [smul_sub]
    _ = ‖c‖ * ‖f x - f y‖ := norm_smul c _
    _ ≤ ‖c‖ * ((K : ℝ) * ‖x - y‖ ^ (κ : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_sub_le_of_holderOnWith hf hx hy) (norm_nonneg c)
    _ = ((‖c‖₊ * K : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by
        simp [coe_nnnorm, mul_assoc]

/-- Constructor for `HolderJetBound` from norm bounds on derivatives and differences. -/
theorem HolderJetBound.of_norm_le {m : ℕ} {κ K : ℝ≥0} {f : E → Z} {U : Set E}
    (hcd : ContDiffOn ℝ m f U) (hbound : ∀ i ≤ m, ∀ x ∈ U, ‖iteratedFDeriv ℝ i f x‖ ≤ K)
    (hhol : ∀ x ∈ U, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (κ : ℝ)) :
    HolderJetBound m κ K f U :=
  ⟨hcd, hbound, holderOnWith_of_norm_sub_le hhol⟩

/-- Norm difference of the top derivative from `HolderJetBound`. -/
theorem HolderJetBound.norm_iteratedFDeriv_sub_le {m : ℕ} {κ K : ℝ≥0} {f : E → Z} {U : Set E}
    (hf : HolderJetBound m κ K f U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (κ : ℝ) :=
  norm_sub_le_of_holderOnWith hf.holderOnWith hx hy

/-- Monotonicity of `HolderJetBound` in the constant `K`. -/
theorem HolderJetBound.mono_const {m : ℕ} {κ K₁ K₂ : ℝ≥0} {f : E → Z} {U : Set E}
    (hf : HolderJetBound m κ K₁ f U) (hK : K₁ ≤ K₂) : HolderJetBound m κ K₂ f U :=
  ⟨hf.contDiffOn,
    fun i hi x hx => (hf.norm_iteratedFDeriv_le i hi x hx).trans (NNReal.coe_le_coe.2 hK),
    hf.holderOnWith.mono_const hK⟩

/-- Restriction of `HolderJetBound` to a subset. -/
theorem HolderJetBound.mono_set {m : ℕ} {κ K : ℝ≥0} {f : E → Z} {U V : Set E}
    (hf : HolderJetBound m κ K f U) (hVU : V ⊆ U) : HolderJetBound m κ K f V :=
  ⟨hf.contDiffOn.mono hVU, fun i hi x hx => hf.norm_iteratedFDeriv_le i hi x (hVU hx),
    hf.holderOnWith.mono hVU⟩

/-- The zero function has `HolderJetBound m κ 0` on any set. -/
theorem HolderJetBound.zero (m : ℕ) (κ : ℝ≥0) (U : Set E) :
    HolderJetBound m κ 0 (0 : E → Z) U :=
  ⟨show ContDiffOn ℝ (m : ℕ∞ω) (fun _ : E => (0 : Z)) U from contDiffOn_const,
    fun _ _ _ _ => by simp, holderOnWith_of_norm_sub_le fun _ _ _ _ => by simp⟩

/-- A constant function has `HolderJetBound m κ ‖c‖₊` on any set. -/
theorem HolderJetBound.const (m : ℕ) (κ : ℝ≥0) (c : Z) (U : Set E) :
    HolderJetBound m κ ‖c‖₊ (fun _ : E => c) U := by
  refine ⟨contDiffOn_const, fun i _ x _ => ?_, holderOnWith_of_norm_sub_le fun x _ y _ => ?_⟩
  · cases i with
    | zero => simp [coe_nnnorm]
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      positivity
  · cases m with
    | zero =>
      have heq : iteratedFDeriv ℝ 0 (fun _ : E => c) x =
          iteratedFDeriv ℝ 0 (fun _ : E => c) y := by
        ext v
        simp
      rw [heq, sub_self, norm_zero]
      positivity
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp only [Pi.zero_apply, sub_self, norm_zero, coe_nnnorm]
      positivity

/-- **Sum of `C^{m,κ}` bounds.** On an open set `U`, if `f` and `g` have `C^{m,κ}` bounds `K₁` and
`K₂`, then `f + g` has `C^{m,κ}` bound `K₁ + K₂`. -/
theorem HolderJetBound.add {m : ℕ} {κ K₁ K₂ : ℝ≥0} {f g : E → Z} {U : Set E}
    (hU : IsOpen U) (hf : HolderJetBound m κ K₁ f U) (hg : HolderJetBound m κ K₂ g U) :
    HolderJetBound m κ (K₁ + K₂) (f + g) U := by
  have hadd_eq : ∀ i ≤ m, ∀ x ∈ U,
      iteratedFDeriv ℝ i (f + g) x = iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x := by
    intro i hi x hx
    have hfx : ContDiffAt ℝ (i : ℕ) f x :=
      (hf.contDiffOn.of_le (Nat.cast_le.2 hi)).contDiffAt (hU.mem_nhds hx)
    have hgx : ContDiffAt ℝ (i : ℕ) g x :=
      (hg.contDiffOn.of_le (Nat.cast_le.2 hi)).contDiffAt (hU.mem_nhds hx)
    exact iteratedFDeriv_add_apply hfx hgx
  refine HolderJetBound.of_norm_le (hf.contDiffOn.add hg.contDiffOn) ?_ ?_
  · intro i hi x hx
    rw [hadd_eq i hi x hx]
    calc ‖iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x‖
        ≤ ‖iteratedFDeriv ℝ i f x‖ + ‖iteratedFDeriv ℝ i g x‖ := norm_add_le _ _
      _ ≤ (K₁ : ℝ) + (K₂ : ℝ) :=
          add_le_add (hf.norm_iteratedFDeriv_le i hi x hx) (hg.norm_iteratedFDeriv_le i hi x hx)
      _ = ((K₁ + K₂ : ℝ≥0) : ℝ) := by push_cast; rfl
  · intro x hx y hy
    rw [hadd_eq m le_rfl x hx, hadd_eq m le_rfl y hy, add_sub_add_comm]
    calc ‖(iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y) +
          (iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y)‖
        ≤ ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ +
            ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ := norm_add_le _ _
      _ ≤ (K₁ : ℝ) * ‖x - y‖ ^ (κ : ℝ) + (K₂ : ℝ) * ‖x - y‖ ^ (κ : ℝ) :=
          add_le_add (hf.norm_iteratedFDeriv_sub_le hx hy) (hg.norm_iteratedFDeriv_sub_le hx hy)
      _ = ((K₁ + K₂ : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by push_cast; ring

/-- Lambda-form sum of `C^{m,κ}` bounds on an open set `U`. -/
theorem HolderJetBound.fun_add {m : ℕ} {κ K₁ K₂ : ℝ≥0} {f g : E → Z} {U : Set E}
    (hU : IsOpen U) (hf : HolderJetBound m κ K₁ f U) (hg : HolderJetBound m κ K₂ g U) :
    HolderJetBound m κ (K₁ + K₂) (fun x => f x + g x) U :=
  hf.add hU hg

/-- **Negation of `C^{m,κ}` bounds.** -/
theorem HolderJetBound.neg {m : ℕ} {κ K : ℝ≥0} {f : E → Z} {U : Set E}
    (hf : HolderJetBound m κ K f U) : HolderJetBound m κ K (-f) U := by
  refine HolderJetBound.of_norm_le hf.contDiffOn.neg ?_ ?_
  · intro i hi x hx
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hf.norm_iteratedFDeriv_le i hi x hx
  · intro x hx y hy
    rw [iteratedFDeriv_neg_apply, iteratedFDeriv_neg_apply, neg_sub_neg, norm_sub_rev]
    exact hf.norm_iteratedFDeriv_sub_le hx hy

/-- **Difference of `C^{m,κ}` bounds** on an open set `U`. -/
theorem HolderJetBound.sub {m : ℕ} {κ K₁ K₂ : ℝ≥0} {f g : E → Z} {U : Set E}
    (hU : IsOpen U) (hf : HolderJetBound m κ K₁ f U) (hg : HolderJetBound m κ K₂ g U) :
    HolderJetBound m κ (K₁ + K₂) (f - g) U := by
  simpa only [sub_eq_add_neg] using hf.add hU hg.neg

/-- **Scalar multiple of a `C^{m,κ}` bound** on an open set `U`. -/
theorem HolderJetBound.smul {m : ℕ} {κ K : ℝ≥0} {f : E → Z} {U : Set E}
    (hU : IsOpen U) (hf : HolderJetBound m κ K f U) (c : ℝ) :
    HolderJetBound m κ (‖c‖₊ * K) (c • f) U := by
  have hsmul_eq : ∀ i ≤ m, ∀ x ∈ U,
      iteratedFDeriv ℝ i (c • f) x = c • iteratedFDeriv ℝ i f x := by
    intro i hi x hx
    have hfx : ContDiffAt ℝ (i : ℕ) f x :=
      (hf.contDiffOn.of_le (Nat.cast_le.2 hi)).contDiffAt (hU.mem_nhds hx)
    exact iteratedFDeriv_const_smul_apply hfx
  refine HolderJetBound.of_norm_le (hf.contDiffOn.const_smul c) ?_ ?_
  · intro i hi x hx
    rw [hsmul_eq i hi x hx, norm_smul]
    calc ‖c‖ * ‖iteratedFDeriv ℝ i f x‖ ≤ ‖c‖ * (K : ℝ) :=
          mul_le_mul_of_nonneg_left (hf.norm_iteratedFDeriv_le i hi x hx) (norm_nonneg c)
      _ = ((‖c‖₊ * K : ℝ≥0) : ℝ) := by simp [coe_nnnorm]
  · intro x hx y hy
    rw [hsmul_eq m le_rfl x hx, hsmul_eq m le_rfl y hy, ← smul_sub, norm_smul]
    calc ‖c‖ * ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖
        ≤ ‖c‖ * ((K : ℝ) * ‖x - y‖ ^ (κ : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf.norm_iteratedFDeriv_sub_le hx hy) (norm_nonneg c)
      _ = ((‖c‖₊ * K : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by
          simp [coe_nnnorm, mul_assoc]

/-- Lambda-form scalar multiple of a `C^{m,κ}` bound on an open set `U`. -/
theorem HolderJetBound.fun_smul {m : ℕ} {κ K : ℝ≥0} {f : E → Z} {U : Set E}
    (hU : IsOpen U) (hf : HolderJetBound m κ K f U) (c : ℝ) :
    HolderJetBound m κ (‖c‖₊ * K) (fun x => c • f x) U :=
  hf.smul hU c

end Algebra

/-! ### Descent from `C^{m+1}` bounds -/

section Descent

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Mean-value Hölder descent on convex open sets.** If `f` is `C^{m+1}` on a convex open set
`U` of diameter at most `d` with `‖D^{m+1}f‖ ≤ L` on `U`, then `Dᵐf` is `(L * d^(1 - κ), κ)`-Hölder
on `U` for any `κ ≤ 1`. -/
theorem holderOnWith_iteratedFDeriv_of_norm_succ_le {m : ℕ} {κ : ℝ≥0} {L : ℝ≥0} {d : ℝ}
    {f : E → Z} {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d) (hκ : κ ≤ 1)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    (hbound : ∀ x ∈ U, ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ L) :
    HolderOnWith (L * Real.toNNReal (d ^ (1 - (κ : ℝ)))) κ (iteratedFDeriv ℝ m f) U := by
  by_cases hU0 : U = ∅
  · subst hU0
    exact holderOnWith_empty _ _ _
  have hne : U.Nonempty := Set.nonempty_iff_ne_empty.2 hU0
  obtain ⟨x₀, hx₀⟩ := hne
  have hd0 : 0 ≤ d := (norm_nonneg (0 : E)).trans (by simpa using hd x₀ hx₀ x₀ hx₀)
  have hdr0 : 0 ≤ d ^ (1 - (κ : ℝ)) := Real.rpow_nonneg hd0 _
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ m f) z := by
    intro z hz
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (iteratedFDeriv ℝ m f) z :=
      (hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right
        (by exact_mod_cast show 1 + m ≤ m + 1 by omega)
    exact hcd1.differentiableAt one_ne_zero
  have hfderiv_bound : ∀ z ∈ U, ‖fderiv ℝ (iteratedFDeriv ℝ m f) z‖ ≤ L := by
    intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    exact hbound z hz
  have hlip : HolderOnWith L 1 (iteratedFDeriv ℝ m f) U := by
    refine holderOnWith_of_norm_sub_le fun x hx y hy => ?_
    simpa [one_mul, NNReal.coe_one, Real.rpow_one] using
      hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_bound hy hx
  let d' : ℝ≥0 := ⟨d, hd0⟩
  have hed : ∀ x ∈ U, ∀ y ∈ U, edist x y ≤ (d' : ℝ≥0∞) := fun x hx y hy => by
    rw [edist_dist, dist_eq_norm]
    calc ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal (d' : ℝ) :=
          ENNReal.ofReal_le_ofReal (hd x hx y hy)
      _ = (d' : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hhol := hlip.of_le hed hκ
  have hpow : d' ^ ((1 : ℝ≥0) - κ : ℝ) = Real.toNNReal (d ^ (1 - (κ : ℝ))) := by
    rw [← NNReal.coe_inj, NNReal.coe_rpow, NNReal.coe_one, Real.coe_toNNReal _ hdr0]
    rfl
  rwa [hpow] at hhol

/-- **Descent from `C^{m+1}` to `C^{m,κ}` bounds.** If `f` is `C^{m+1}` on a convex open set `U` of
diameter at most `d` with `‖Dⁱf‖ ≤ L` on `U` for all `i ≤ m + 1`, then `f` has a `C^{m,κ}` bound
`L * max 1 (d ^ (1 - κ))` on `U` for any `κ ≤ 1`. -/
theorem HolderJetBound.of_contDiffOn_succ {m : ℕ} {κ L : ℝ≥0} {d : ℝ} {f : E → Z} {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d) (hκ : κ ≤ 1)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U)
    (hbound : ∀ i ≤ m + 1, ∀ x ∈ U, ‖iteratedFDeriv ℝ i f x‖ ≤ L) :
    HolderJetBound m κ (L * Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))) f U := by
  let D : ℝ≥0 := Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))
  have hD1 : (1 : ℝ≥0) ≤ D := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact le_max_left 1 _
  have hDr : Real.toNNReal (d ^ (1 - (κ : ℝ))) ≤ D :=
    Real.toNNReal_mono (le_max_right 1 _)
  have hhol := holderOnWith_iteratedFDeriv_of_norm_succ_le hU hconv hd hκ hf
    (hbound (m + 1) le_rfl)
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ m), ?_, ?_⟩
  · intro i hi x hx
    calc ‖iteratedFDeriv ℝ i f x‖ ≤ L := hbound i (Nat.le_succ_of_le hi) x hx
      _ = ((L * 1 : ℝ≥0) : ℝ) := by simp
      _ ≤ ((L * D : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 (mul_le_mul_of_nonneg_left hD1 L.coe_nonneg)
  · exact hhol.mono_const (mul_le_mul_of_nonneg_left hDr L.coe_nonneg)

/-- Lower-order derivatives `Dⁱf` (`i ≤ m`) satisfy a Hölder bound from `HolderJetBound m κ K`. -/
theorem HolderJetBound.holderOnWith_of_le {m i : ℕ} {κ K : ℝ≥0} {d : ℝ} {f : E → Z}
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d)
    (hκ : κ ≤ 1) (hf : HolderJetBound m κ K f U) (hi : i ≤ m) :
    HolderOnWith (K * Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))) κ (iteratedFDeriv ℝ i f) U := by
  let D : ℝ≥0 := Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))
  have hD1 : (1 : ℝ≥0) ≤ D := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact le_max_left 1 _
  have hDr : Real.toNNReal (d ^ (1 - (κ : ℝ))) ≤ D :=
    Real.toNNReal_mono (le_max_right 1 _)
  rcases hi.eq_or_lt with rfl | hlt
  · exact hf.holderOnWith.mono_const (by simpa using mul_le_mul_of_nonneg_left hD1 K.coe_nonneg)
  · have hsucc : i + 1 ≤ m := hlt
    have hcd : ContDiffOn ℝ (i + 1 : ℕ) f U :=
      hf.contDiffOn.of_le (by exact_mod_cast hsucc)
    have hhol := holderOnWith_iteratedFDeriv_of_norm_succ_le hU hconv hd hκ hcd
      (hf.norm_iteratedFDeriv_le (i + 1) hsucc)
    exact hhol.mono_const (mul_le_mul_of_nonneg_left hDr K.coe_nonneg)

/-- Descending one derivative order on a convex open set of diameter at most `d`. -/
theorem HolderJetBound.of_succ {m : ℕ} {κ K : ℝ≥0} {d : ℝ} {f : E → Z} {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d) (hκ : κ ≤ 1)
    (hf : HolderJetBound (m + 1) κ K f U) :
    HolderJetBound m κ (K * Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))) f U :=
  HolderJetBound.of_contDiffOn_succ hU hconv hd hκ hf.contDiffOn hf.norm_iteratedFDeriv_le

end Descent

/-! ### Derivative, isometry, and gradient shifts -/

section Shifts

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Difference version of `norm_iteratedFDeriv_fderiv`:
`‖Dⁿ(Df) x - Dⁿ(Df) y‖ = ‖D^{n+1}f x - D^{n+1}f y‖`. -/
theorem norm_iteratedFDeriv_fderiv_sub {n : ℕ} (f : E → F) (x y : E) :
    ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ f) y‖ =
      ‖iteratedFDeriv ℝ (n + 1) f x - iteratedFDeriv ℝ (n + 1) f y‖ := by
  let e := (continuousMultilinearCurryRightEquiv' ℝ n E F).symm
  rw [iteratedFDeriv_succ_eq_comp_right (f := f) (x := x),
    iteratedFDeriv_succ_eq_comp_right (f := f) (x := y)]
  simp only [Function.comp_apply]
  change _ = ‖e (iteratedFDeriv ℝ n (fderiv ℝ f) x) - e (iteratedFDeriv ℝ n (fderiv ℝ f) y)‖
  rw [← map_sub, e.norm_map]

/-- Left composition with a linear isometry preserves difference norms of `Dⁿ` at `Cⁿ` points. -/
theorem norm_iteratedFDeriv_comp_left_sub {n : ℕ} (L : F →ₗᵢ[ℝ] G) {f : E → F} {x y : E}
    (hx : ContDiffAt ℝ n f x) (hy : ContDiffAt ℝ n f y) :
    ‖iteratedFDeriv ℝ n (L ∘ f) x - iteratedFDeriv ℝ n (L ∘ f) y‖ =
      ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ := by
  have hfx := L.toContinuousLinearMap.iteratedFDeriv_comp_left hx le_rfl
  have hfy := L.toContinuousLinearMap.iteratedFDeriv_comp_left hy le_rfl
  change ‖iteratedFDeriv ℝ n (⇑L.toContinuousLinearMap ∘ f) x -
      iteratedFDeriv ℝ n (⇑L.toContinuousLinearMap ∘ f) y‖ = _
  rw [hfx, hfy]
  have hsub : L.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) -
      L.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n f y) =
      L.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y) := by
    ext v
    simp
  rw [hsub, LinearIsometry.norm_compContinuousMultilinearMap]

/-- Left composition with a linear isometry equivalence preserves difference norms of `Dⁿ`
unconditionally. -/
theorem norm_iteratedFDeriv_comp_left_sub_of_equiv {n : ℕ} (L : F ≃ₗᵢ[ℝ] G) (f : E → F)
    (x y : E) :
    ‖iteratedFDeriv ℝ n (L ∘ f) x - iteratedFDeriv ℝ n (L ∘ f) y‖ =
      ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ := by
  have hfx := L.toContinuousLinearEquiv.iteratedFDeriv_comp_left (f := f) (x := x) (i := n)
  have hfy := L.toContinuousLinearEquiv.iteratedFDeriv_comp_left (f := f) (x := y) (i := n)
  change ‖iteratedFDeriv ℝ n (⇑L.toContinuousLinearEquiv ∘ f) x -
      iteratedFDeriv ℝ n (⇑L.toContinuousLinearEquiv ∘ f) y‖ = _
  rw [hfx, hfy]
  have hsub : (L.toContinuousLinearEquiv : F →L[ℝ] G).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f x) -
      (L.toContinuousLinearEquiv : F →L[ℝ] G).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f y) =
      (L.toContinuousLinearEquiv : F →L[ℝ] G).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y) := by
    ext v
    simp
  rw [hsub, show (L.toContinuousLinearEquiv : F →L[ℝ] G) = L.toLinearIsometry.toContinuousLinearMap
    from rfl, LinearIsometry.norm_compContinuousMultilinearMap L.toLinearIsometry]

/-- Right composition with a linear isometry equivalence preserves difference norms of `Dⁿ`
unconditionally. -/
theorem norm_iteratedFDeriv_comp_right_sub_of_equiv {n : ℕ} (L : G ≃ₗᵢ[ℝ] E) (f : E → F)
    (x y : G) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x - iteratedFDeriv ℝ n (f ∘ L) y‖ =
      ‖iteratedFDeriv ℝ n f (L x) - iteratedFDeriv ℝ n f (L y)‖ := by
  simp only [← iteratedFDerivWithin_univ]
  have hfx := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (mem_univ (L x)) n
  have hfy := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (mem_univ (L y)) n
  simp only [Set.preimage_univ, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hfx hfy
  rw [hfx, hfy]
  have hsub :
      (iteratedFDerivWithin ℝ n f univ (L x)).compContinuousLinearMap (fun _ => (L : G →L[ℝ] E)) -
        (iteratedFDerivWithin ℝ n f univ (L y)).compContinuousLinearMap
          (fun _ => (L : G →L[ℝ] E)) =
        (iteratedFDerivWithin ℝ n f univ (L x) -
          iteratedFDerivWithin ℝ n f univ (L y)).compContinuousLinearMap
            (fun _ => (L : G →L[ℝ] E)) := by
    ext v
    simp
  rw [hsub, ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]

/-- Left composition with a linear isometry preserves `HolderJetBound` on an open set. -/
theorem HolderJetBound.comp_linearIsometry {m : ℕ} {κ K : ℝ≥0} {f : E → F} {U : Set E}
    (L : F →ₗᵢ[ℝ] G) (hU : IsOpen U) (hf : HolderJetBound m κ K f U) :
    HolderJetBound m κ K (L ∘ f) U := by
  refine HolderJetBound.of_norm_le (L.contDiff.comp_contDiffOn hf.contDiffOn) ?_ ?_
  · intro i hi x hx
    have hfx : ContDiffAt ℝ (i : ℕ) f x :=
      (hf.contDiffOn.of_le (Nat.cast_le.2 hi)).contDiffAt (hU.mem_nhds hx)
    rw [L.norm_iteratedFDeriv_comp_left hfx le_rfl]
    exact hf.norm_iteratedFDeriv_le i hi x hx
  · intro x hx y hy
    have hfx : ContDiffAt ℝ (m : ℕ) f x := hf.contDiffOn.contDiffAt (hU.mem_nhds hx)
    have hfy : ContDiffAt ℝ (m : ℕ) f y := hf.contDiffOn.contDiffAt (hU.mem_nhds hy)
    rw [norm_iteratedFDeriv_comp_left_sub L hfx hfy]
    exact hf.norm_iteratedFDeriv_sub_le hx hy

/-- **Fréchet derivative shift.** On an open set `U`, a `C^{m+1,κ}` bound for `f` yields a `C^{m,κ}`
bound for `fderiv ℝ f`. -/
theorem HolderJetBound.fderiv {m : ℕ} {κ K : ℝ≥0} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : HolderJetBound (m + 1) κ K f U) :
    HolderJetBound m κ K (fderiv ℝ f) U := by
  refine HolderJetBound.of_norm_le (hf.contDiffOn.fderiv_of_isOpen hU le_rfl) ?_ ?_
  · intro i hi x hx
    rw [norm_iteratedFDeriv_fderiv]
    exact hf.norm_iteratedFDeriv_le (i + 1) (Nat.succ_le_succ hi) x hx
  · intro x hx y hy
    rw [norm_iteratedFDeriv_fderiv_sub]
    exact hf.norm_iteratedFDeriv_sub_le hx hy

section Gradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `v : H → ℝ` is `C^N` on an open `U` and `n + 1 ≤ N`, then `gradient v` is `C^n` on `U`. -/
theorem contDiffOn_gradient_of_isOpen {n : ℕ} {N : ℕ∞ω} {v : H → ℝ} {U : Set H}
    (hU : IsOpen U) (hv : ContDiffOn ℝ N v U) (hn : (n : ℕ∞ω) + 1 ≤ N) :
    ContDiffOn ℝ n (gradient v) U := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ v) U := hv.fderiv_of_isOpen hU hn
  exact (InnerProductSpace.toDual ℝ H).symm.contDiff.comp_contDiffOn hfd

/-- **Gradient derivative norm shift.** In any real Hilbert space,
`‖Dⁿ(∇v) x‖ = ‖D^{n+1}v x‖`. -/
theorem norm_iteratedFDeriv_gradient (n : ℕ) (v : H → ℝ) (x : H) :
    ‖iteratedFDeriv ℝ n (gradient v) x‖ = ‖iteratedFDeriv ℝ (n + 1) v x‖ := by
  have hgr : gradient v = ((InnerProductSpace.toDual ℝ H).symm : StrongDual ℝ H → H) ∘ fderiv ℝ v :=
    rfl
  rw [hgr, (InnerProductSpace.toDual ℝ H).symm.norm_iteratedFDeriv_comp_left,
    norm_iteratedFDeriv_fderiv]

/-- **Gradient derivative difference shift.** In any real Hilbert space,
`‖Dⁿ(∇v) x - Dⁿ(∇v) y‖ = ‖D^{n+1}v x - D^{n+1}v y‖`. -/
theorem norm_iteratedFDeriv_gradient_sub (n : ℕ) (v : H → ℝ) (x y : H) :
    ‖iteratedFDeriv ℝ n (gradient v) x - iteratedFDeriv ℝ n (gradient v) y‖ =
      ‖iteratedFDeriv ℝ (n + 1) v x - iteratedFDeriv ℝ (n + 1) v y‖ := by
  have hgr : gradient v = ((InnerProductSpace.toDual ℝ H).symm : StrongDual ℝ H → H) ∘ fderiv ℝ v :=
    rfl
  rw [hgr, norm_iteratedFDeriv_comp_left_sub_of_equiv (InnerProductSpace.toDual ℝ H).symm,
    norm_iteratedFDeriv_fderiv_sub]

/-- **Gradient jet bound shift.** On an open set `U` in a real Hilbert space, a `C^{m+1,κ}` bound
for `v : H → ℝ` gives the same `C^{m,κ}` bound for `gradient v`. -/
theorem HolderJetBound.gradient {m : ℕ} {κ K : ℝ≥0} {v : H → ℝ} {U : Set H}
    (hU : IsOpen U) (hv : HolderJetBound (m + 1) κ K v U) :
    HolderJetBound m κ K (gradient v) U := by
  refine HolderJetBound.of_norm_le
    (contDiffOn_gradient_of_isOpen hU hv.contDiffOn le_rfl) ?_ ?_
  · intro i hi x hx
    rw [norm_iteratedFDeriv_gradient]
    exact hv.norm_iteratedFDeriv_le (i + 1) (Nat.succ_le_succ hi) x hx
  · intro x hx y hy
    rw [norm_iteratedFDeriv_gradient_sub]
    exact hv.norm_iteratedFDeriv_sub_le hx hy

end Gradient

end Shifts

/-! ### Bilinear Leibniz bounds and bilinear products -/

section Bilinear

/-- Open-set version of `ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear` in terms of
`iteratedFDeriv`. -/
theorem norm_iteratedFDeriv_le_of_bilinear_of_isOpen {E F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : E → F₁} {g : E → F₂} {N : ℕ∞ω} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ N f U) (hg : ContDiffOn ℝ N g U)
    {x : E} (hx : x ∈ U) {n : ℕ} (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun z => B (f z) (g z)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hx hn
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using h1

private theorem norm_iteratedFDeriv_sub_le_of_bilinear_aux.{u} {E F₁ F₂ F₃ : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : E → F₁} {g : E → F₂} {U : Set E} (hU : IsOpen U)
    {n : ℕ} (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ n (fun z => B (f z) (g z)) x -
        iteratedFDeriv ℝ n (fun z => B (f z) (g z)) y‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ +
          ‖iteratedFDeriv ℝ i f y‖ *
            ‖iteratedFDeriv ℝ (n - i) g x - iteratedFDeriv ℝ (n - i) g y‖) := by
  induction n generalizing F₁ F₂ F₃ with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, zero_add, range_one, sum_singleton, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_zero]
    have hx_sub :
        B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
      simp
    rw [show ‖iteratedFDeriv ℝ 0 (fun z => B (f z) (g z)) x -
          iteratedFDeriv ℝ 0 (fun z => B (f z) (g z)) y‖ =
        ‖B (f x) (g x) - B (f y) (g y)‖ by
      let e := (continuousMultilinearCurryFin0 ℝ E F₃).symm
      change ‖e (B (f x) (g x)) - e (B (f y) (g y))‖ = _
      rw [← map_sub, e.norm_map]]
    rw [show ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y‖ = ‖f x - f y‖ by
      let e := (continuousMultilinearCurryFin0 ℝ E F₁).symm
      change ‖e (f x) - e (f y)‖ = _
      rw [← map_sub, e.norm_map]]
    rw [show ‖iteratedFDeriv ℝ 0 g x - iteratedFDeriv ℝ 0 g y‖ = ‖g x - g y‖ by
      let e := (continuousMultilinearCurryFin0 ℝ E F₂).symm
      change ‖e (g x) - e (g y)‖ = _
      rw [← map_sub, e.norm_map]]
    rw [hx_sub]
    calc ‖B (f x - f y) (g x) + B (f y) (g x - g y)‖
        ≤ ‖B (f x - f y) (g x)‖ + ‖B (f y) (g x - g y)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ + ‖B‖ * ‖f y‖ * ‖g x - g y‖ :=
          add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ = ‖B‖ * (‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖) := by ring
  | succ n ih =>
    have hn_le : (n : ℕ∞ω) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    have hn1_le : (n : ℕ∞ω) + 1 ≤ (n + 1 : ℕ) := by norm_cast
    have hfd_f : ContDiffOn ℝ n (fderiv ℝ f) U := hf.fderiv_of_isOpen hU hn1_le
    have hfd_g : ContDiffOn ℝ n (fderiv ℝ g) U := hg.fderiv_of_isOpen hU hn1_le
    have h_fderiv_eq : ∀ z ∈ U,
        fderiv ℝ (fun w => B (f w) (g w)) z =
          B.precompR E (f z) (fderiv ℝ g z) + B.precompL E (fderiv ℝ f z) (g z) := by
      intro z hz
      have hfz : DifferentiableAt ℝ f z :=
        (hf.differentiableOn (by positivity)).differentiableAt (hU.mem_nhds hz)
      have hgz : DifferentiableAt ℝ g z :=
        (hg.differentiableOn (by positivity)).differentiableAt (hU.mem_nhds hz)
      exact B.fderiv_of_bilinear hfz hgz
    have hev_x : fderiv ℝ (fun w => B (f w) (g w)) =ᶠ[𝓝 x]
        fun z => B.precompR E (f z) (fderiv ℝ g z) + B.precompL E (fderiv ℝ f z) (g z) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) h_fderiv_eq
    have hev_y : fderiv ℝ (fun w => B (f w) (g w)) =ᶠ[𝓝 y]
        fun z => B.precompR E (f z) (fderiv ℝ g z) + B.precompL E (fderiv ℝ f z) (g z) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) h_fderiv_eq
    have hA1 : ContDiffOn ℝ n (fun z => B.precompR E (f z) (fderiv ℝ g z)) U :=
      (B.precompR E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn (hf.of_le hn_le) hfd_g
    have hA2 : ContDiffOn ℝ n (fun z => B.precompL E (fderiv ℝ f z) (g z)) U :=
      (B.precompL E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hfd_f (hg.of_le hn_le)
    have hsplit : ∀ {z : E}, z ∈ U →
        fderiv ℝ (fun w => B (f w) (g w)) =ᶠ[𝓝 z]
          (fun w => B.precompR E (f w) (fderiv ℝ g w) + B.precompL E (fderiv ℝ f w) (g w)) →
        iteratedFDeriv ℝ n (fderiv ℝ (fun w => B (f w) (g w))) z =
          iteratedFDeriv ℝ n (fun w => B.precompR E (f w) (fderiv ℝ g w)) z +
            iteratedFDeriv ℝ n (fun w => B.precompL E (fderiv ℝ f w) (g w)) z := by
      intro z hz hev
      rw [(hev.iteratedFDeriv ℝ n).self_of_nhds]
      exact fun_iteratedFDeriv_add_apply (hA1.contDiffAt (hU.mem_nhds hz))
        (hA2.contDiffAt (hU.mem_nhds hz))
    have hI1 := ih (B.precompR E) (hf.of_le hn_le) hfd_g
    have hI2 := ih (B.precompL E) hfd_f (hg.of_le hn_le)
    have hterm1 :
        ‖iteratedFDeriv ℝ n (fun z => B.precompR E (f z) (fderiv ℝ g z)) x -
            iteratedFDeriv ℝ n (fun z => B.precompR E (f z) (fderiv ℝ g z)) y‖ ≤
          ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i f y‖ *
                ‖iteratedFDeriv ℝ (n + 1 - i) g x‖ +
              ‖iteratedFDeriv ℝ i f y‖ *
                ‖iteratedFDeriv ℝ (n + 1 - i) g x - iteratedFDeriv ℝ (n + 1 - i) g y‖) := by
      refine hI1.trans ?_
      refine mul_le_mul (B.norm_precompR_le E) ?_ (by positivity) (norm_nonneg B)
      refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
      have hi_le : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hi' : n - i + 1 = n + 1 - i := by omega
      rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv_sub, hi']
    have hterm2 :
        ‖iteratedFDeriv ℝ n (fun z => B.precompL E (fderiv ℝ f z) (g z)) x -
            iteratedFDeriv ℝ n (fun z => B.precompL E (fderiv ℝ f z) (g z)) y‖ ≤
          ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (‖iteratedFDeriv ℝ (i + 1) f x - iteratedFDeriv ℝ (i + 1) f y‖ *
                ‖iteratedFDeriv ℝ (n - i) g x‖ +
              ‖iteratedFDeriv ℝ (i + 1) f y‖ *
                ‖iteratedFDeriv ℝ (n - i) g x - iteratedFDeriv ℝ (n - i) g y‖) := by
      refine hI2.trans ?_
      refine mul_le_mul (B.norm_precompL_le E) ?_ (by positivity) (norm_nonneg B)
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv_sub]
    rw [← norm_iteratedFDeriv_fderiv_sub, hsplit hx hev_x, hsplit hy hev_y, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (le_of_eq ?_))
    rw [← mul_add]
    congr 1
    let term : ℕ → ℕ → ℝ := fun a b =>
      ‖iteratedFDeriv ℝ a f x - iteratedFDeriv ℝ a f y‖ * ‖iteratedFDeriv ℝ b g x‖ +
        ‖iteratedFDeriv ℝ a f y‖ * ‖iteratedFDeriv ℝ b g x - iteratedFDeriv ℝ b g y‖
    change (∑ i ∈ range (n + 1), (n.choose i : ℝ) * term i (n + 1 - i)) +
        ∑ i ∈ range (n + 1), (n.choose i : ℝ) * term (i + 1) (n - i) =
      ∑ i ∈ range (n + 2), ((n + 1).choose i : ℝ) * term i (n + 1 - i)
    rw [Finset.sum_choose_succ_mul term n]

/-- **Two-point Leibniz bound for bilinear maps.** If `f` and `g` are `Cⁿ` on an open set `U` and
`B` is continuous bilinear, then `Dⁿ(x ↦ B (f x) (g x))` satisfies the quantitative Leibniz
difference estimate on `U` across arbitrary universes. -/
theorem norm_iteratedFDeriv_sub_le_of_bilinear.{uE, u₁, u₂, u₃}
    {E : Type uE} {F₁ : Type u₁} {F₂ : Type u₂} {F₃ : Type u₃}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : E → F₁} {g : E → F₂} {U : Set E} (hU : IsOpen U)
    {n : ℕ} (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ n (fun z => B (f z) (g z)) x -
        iteratedFDeriv ℝ n (fun z => B (f z) (g z)) y‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ +
          ‖iteratedFDeriv ℝ i f y‖ *
            ‖iteratedFDeriv ℝ (n - i) g x - iteratedFDeriv ℝ (n - i) g y‖) := by
  let Eu : Type max uE u₁ u₂ u₃ := ULift.{max u₁ u₂ u₃, uE} E
  let F₁u : Type max uE u₁ u₂ u₃ := ULift.{max uE u₂ u₃, u₁} F₁
  let F₂u : Type max uE u₁ u₂ u₃ := ULift.{max uE u₁ u₃, u₂} F₂
  let F₃u : Type max uE u₁ u₂ u₃ := ULift.{max uE u₁ u₂, u₃} F₃
  let isoE : Eu ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let iso₁ : F₁u ≃ₗᵢ[ℝ] F₁ := LinearIsometryEquiv.ulift ℝ F₁
  let iso₂ : F₂u ≃ₗᵢ[ℝ] F₂ := LinearIsometryEquiv.ulift ℝ F₂
  let iso₃ : F₃u ≃ₗᵢ[ℝ] F₃ := LinearIsometryEquiv.ulift ℝ F₃
  let fu : Eu → F₁u := iso₁.symm ∘ f ∘ isoE
  let gu : Eu → F₂u := iso₂.symm ∘ g ∘ isoE
  let Bu₀ : F₁u →L[ℝ] F₂u →L[ℝ] F₃ :=
    ((B.comp (iso₁ : F₁u →L[ℝ] F₁)).flip.comp (iso₂ : F₂u →L[ℝ] F₂)).flip
  let Bu : F₁u →L[ℝ] F₂u →L[ℝ] F₃u :=
    ContinuousLinearMap.compL ℝ F₁u (F₂u →L[ℝ] F₃) (F₂u →L[ℝ] F₃u)
      (ContinuousLinearMap.compL ℝ F₂u F₃ F₃u (iso₃.symm : F₃ →L[ℝ] F₃u)) Bu₀
  have hBu : Bu = ContinuousLinearMap.compL ℝ F₁u (F₂u →L[ℝ] F₃) (F₂u →L[ℝ] F₃u)
      (ContinuousLinearMap.compL ℝ F₂u F₃ F₃u (iso₃.symm : F₃ →L[ℝ] F₃u)) Bu₀ := rfl
  have Bu_eq : (fun z => Bu (fu z) (gu z)) = iso₃.symm ∘ (fun z => B (f z) (g z)) ∘ isoE := by
    ext1 z
    simp [Eu, F₁u, F₂u, F₃u, hBu, Bu₀, fu, gu]
  have Bu_le : ‖Bu‖ ≤ ‖B‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [F₁u, F₂u, F₃u, hBu, Bu₀, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    calc ‖B (iso₁ v) (iso₂ w)‖ ≤ ‖B (iso₁ v)‖ * ‖iso₂ w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B‖ * ‖iso₁ v‖ * ‖iso₂ w‖ := by gcongr; exact ContinuousLinearMap.le_opNorm B _
      _ = ‖B‖ * ‖v‖ * ‖w‖ := by simp only [LinearIsometryEquiv.norm_map]
  let uu : Set Eu := isoE ⁻¹' U
  have hu_open : IsOpen uu := hU.preimage isoE.continuous
  let xu := isoE.symm x
  let yu := isoE.symm y
  have hxu : xu ∈ uu := by simpa [uu, xu] using hx
  have hyu : yu ∈ uu := by simpa [uu, yu] using hy
  have xux : isoE xu = x := isoE.apply_symm_apply x
  have yuy : isoE yu = y := isoE.apply_symm_apply y
  have hfu : ContDiffOn ℝ n fu uu :=
    iso₁.symm.contDiff.comp_contDiffOn (hf.comp_continuousLinearMap (isoE : Eu →L[ℝ] E))
  have hgu : ContDiffOn ℝ n gu uu :=
    iso₂.symm.contDiff.comp_contDiffOn (hg.comp_continuousLinearMap (isoE : Eu →L[ℝ] E))
  have hmain := norm_iteratedFDeriv_sub_le_of_bilinear_aux Bu hu_open hfu hgu hxu hyu
  have hL :
      ‖iteratedFDeriv ℝ n (fun z => Bu (fu z) (gu z)) xu -
          iteratedFDeriv ℝ n (fun z => Bu (fu z) (gu z)) yu‖ =
        ‖iteratedFDeriv ℝ n (fun z => B (f z) (g z)) x -
          iteratedFDeriv ℝ n (fun z => B (f z) (g z)) y‖ := by
    rw [Bu_eq, norm_iteratedFDeriv_comp_left_sub_of_equiv iso₃.symm,
      norm_iteratedFDeriv_comp_right_sub_of_equiv isoE, xux, yuy]
  rw [hL] at hmain
  have hfuN : ∀ i, ‖iteratedFDeriv ℝ i fu yu‖ = ‖iteratedFDeriv ℝ i f y‖ := fun i => by
    dsimp [fu]
    rw [iso₁.symm.norm_iteratedFDeriv_comp_left, isoE.norm_iteratedFDeriv_comp_right, yuy]
  have hguN : ∀ i, ‖iteratedFDeriv ℝ i gu xu‖ = ‖iteratedFDeriv ℝ i g x‖ := fun i => by
    dsimp [gu]
    rw [iso₂.symm.norm_iteratedFDeriv_comp_left, isoE.norm_iteratedFDeriv_comp_right, xux]
  have hfuS : ∀ i, ‖iteratedFDeriv ℝ i fu xu - iteratedFDeriv ℝ i fu yu‖ =
      ‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i f y‖ := fun i => by
    dsimp [fu]
    rw [norm_iteratedFDeriv_comp_left_sub_of_equiv iso₁.symm,
      norm_iteratedFDeriv_comp_right_sub_of_equiv isoE, xux, yuy]
  have hguS : ∀ i, ‖iteratedFDeriv ℝ i gu xu - iteratedFDeriv ℝ i gu yu‖ =
      ‖iteratedFDeriv ℝ i g x - iteratedFDeriv ℝ i g y‖ := fun i => by
    dsimp [gu]
    rw [norm_iteratedFDeriv_comp_left_sub_of_equiv iso₂.symm,
      norm_iteratedFDeriv_comp_right_sub_of_equiv isoE, xux, yuy]
  simp only [hfuN, hguN, hfuS, hguS] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right Bu_le (by positivity))

/-- Zero-order bilinear `HolderJetBound` on an arbitrary set `U` (no convexity or diameter
needed). -/
theorem HolderJetBound.bilinear_zero {E F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {κ K₁ K₂ : ℝ≥0} {f : E → F₁} {g : E → F₂} {U : Set E}
    (hf : HolderJetBound 0 κ K₁ f U) (hg : HolderJetBound 0 κ K₂ g U) :
    HolderJetBound 0 κ (2 * ‖B‖₊ * K₁ * K₂) (fun x => B (f x) (g x)) U := by
  refine HolderJetBound.of_norm_le
    (B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf.contDiffOn hg.contDiffOn) ?_ ?_
  · intro i hi x hx
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [norm_iteratedFDeriv_zero]
    have hfx : ‖f x‖ ≤ K₁ := by
      simpa [norm_iteratedFDeriv_zero] using hf.norm_iteratedFDeriv_le 0 le_rfl x hx
    have hgx : ‖g x‖ ≤ K₂ := by
      simpa [norm_iteratedFDeriv_zero] using hg.norm_iteratedFDeriv_le 0 le_rfl x hx
    calc ‖B (f x) (g x)‖ ≤ ‖B‖ * ‖f x‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (K₁ : ℝ) * (K₂ : ℝ) := by gcongr
      _ ≤ ((2 * ‖B‖₊ * K₁ * K₂ : ℝ≥0) : ℝ) := by
          push_cast [coe_nnnorm]
          nlinarith [norm_nonneg B, K₁.coe_nonneg, K₂.coe_nonneg,
            mul_nonneg (norm_nonneg B) (mul_nonneg K₁.coe_nonneg K₂.coe_nonneg)]
  · intro x hx y hy
    let e := (continuousMultilinearCurryFin0 ℝ E F₃).symm
    change ‖e (B (f x) (g x)) - e (B (f y) (g y))‖ ≤ _
    rw [← map_sub, e.norm_map]
    have hsub : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
      simp
    have hfx_y : ‖f x - f y‖ ≤ (K₁ : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by
      have h0 := hf.norm_iteratedFDeriv_sub_le hx hy
      let e₁ := (continuousMultilinearCurryFin0 ℝ E F₁).symm
      change ‖e₁ (f x) - e₁ (f y)‖ ≤ _ at h0
      rwa [← map_sub, e₁.norm_map] at h0
    have hgx_y : ‖g x - g y‖ ≤ (K₂ : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by
      have h0 := hg.norm_iteratedFDeriv_sub_le hx hy
      let e₂ := (continuousMultilinearCurryFin0 ℝ E F₂).symm
      change ‖e₂ (g x) - e₂ (g y)‖ ≤ _ at h0
      rwa [← map_sub, e₂.norm_map] at h0
    have hfy : ‖f y‖ ≤ K₁ := by
      simpa [norm_iteratedFDeriv_zero] using hf.norm_iteratedFDeriv_le 0 le_rfl y hy
    have hgx : ‖g x‖ ≤ K₂ := by
      simpa [norm_iteratedFDeriv_zero] using hg.norm_iteratedFDeriv_le 0 le_rfl x hx
    rw [hsub]
    calc ‖B (f x - f y) (g x) + B (f y) (g x - g y)‖
        ≤ ‖B (f x - f y) (g x)‖ + ‖B (f y) (g x - g y)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ + ‖B‖ * ‖f y‖ * ‖g x - g y‖ :=
          add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
      _ ≤ ‖B‖ * ((K₁ : ℝ) * ‖x - y‖ ^ (κ : ℝ)) * (K₂ : ℝ) +
            ‖B‖ * (K₁ : ℝ) * ((K₂ : ℝ) * ‖x - y‖ ^ (κ : ℝ)) := by
          gcongr
      _ = ((2 * ‖B‖₊ * K₁ * K₂ : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by
          push_cast [coe_nnnorm]
          ring

/-- **Bilinear product of `C^{m,κ}` bounds.** On a convex open set `U` of diameter at most `d`,
for `κ ≤ 1` and a continuous bilinear map `B`, if `f` and `g` have `C^{m,κ}` bounds `K₁` and
`K₂`, then `x ↦ B (f x) (g x)` has `C^{m,κ}` bound
`2 ^ (m + 1) * max 1 (d ^ (1 - κ)) * ‖B‖₊ * K₁ * K₂` on `U`. -/
theorem HolderJetBound.bilinear {E F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {m : ℕ} {κ K₁ K₂ : ℝ≥0} {d : ℝ} {f : E → F₁} {g : E → F₂}
    {U : Set E} (hκ : κ ≤ 1) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ d)
    (hf : HolderJetBound m κ K₁ f U) (hg : HolderJetBound m κ K₂ g U) :
    HolderJetBound m κ
      (2 ^ (m + 1) * Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ)))) * ‖B‖₊ * K₁ * K₂)
      (fun x => B (f x) (g x)) U := by
  let D : ℝ≥0 := Real.toNNReal (max 1 (d ^ (1 - (κ : ℝ))))
  have hD1 : (1 : ℝ≥0) ≤ D := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact le_max_left 1 _
  have hD_coe : (D : ℝ) = max 1 (d ^ (1 - (κ : ℝ))) :=
    Real.coe_toNNReal _ (by positivity)
  have hcd : ContDiffOn ℝ (m : ℕ) (fun x => B (f x) (g x)) U :=
    B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf.contDiffOn hg.contDiffOn
  refine HolderJetBound.of_norm_le hcd ?_ ?_
  · intro i hi x hx
    have hbil := norm_iteratedFDeriv_le_of_bilinear_of_isOpen B hU hf.contDiffOn hg.contDiffOn
      hx (by exact_mod_cast hi)
    have hsum :
        ‖B‖ * ∑ a ∈ Finset.range (i + 1),
          (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a f x‖ * ‖iteratedFDeriv ℝ (i - a) g x‖ ≤
        ‖B‖ * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * (K₁ : ℝ) * (K₂ : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (norm_nonneg B)
      have ha_le : a ≤ m := (Nat.lt_succ_iff.1 (mem_range.1 ha)).trans hi
      have hia_le : i - a ≤ m := (Nat.sub_le i a).trans hi
      gcongr
      · exact hf.norm_iteratedFDeriv_le a ha_le x hx
      · exact hg.norm_iteratedFDeriv_le (i - a) hia_le x hx
    have hsum_eval :
        ‖B‖ * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * (K₁ : ℝ) * (K₂ : ℝ) =
          2 ^ i * ‖B‖ * (K₁ : ℝ) * (K₂ : ℝ) := by
      simp_rw [mul_assoc, ← Finset.sum_mul]
      rw [← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (m + 1) := by
      gcongr
      · norm_num
      · omega
    calc ‖iteratedFDeriv ℝ i (fun z => B (f z) (g z)) x‖
        ≤ 2 ^ i * ‖B‖ * (K₁ : ℝ) * (K₂ : ℝ) := hbil.trans (hsum.trans_eq hsum_eval)
      _ ≤ 2 ^ (m + 1) * (D : ℝ) * ‖B‖ * (K₁ : ℝ) * (K₂ : ℝ) := by
          have h1D : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
          have h2 : (2 : ℝ) ^ i * 1 ≤ (2 : ℝ) ^ (m + 1) * (D : ℝ) :=
            mul_le_mul hpow h1D zero_le_one (by positivity)
          nlinarith [norm_nonneg B, K₁.coe_nonneg, K₂.coe_nonneg,
            mul_nonneg (norm_nonneg B) (mul_nonneg K₁.coe_nonneg K₂.coe_nonneg)]
      _ = ((2 ^ (m + 1) * D * ‖B‖₊ * K₁ * K₂ : ℝ≥0) : ℝ) := by
          push_cast [coe_nnnorm]
          rfl
  · intro x hx y hy
    have hbil := norm_iteratedFDeriv_sub_le_of_bilinear B hU hf.contDiffOn hg.contDiffOn hx hy
    have hf_hol := fun a (ha : a ≤ m) => hf.holderOnWith_of_le hU hconv hd hκ ha
    have hg_hol := fun a (ha : a ≤ m) => hg.holderOnWith_of_le hU hconv hd hκ ha
    have hsum :
        ‖B‖ * ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) *
          (‖iteratedFDeriv ℝ a f x - iteratedFDeriv ℝ a f y‖ * ‖iteratedFDeriv ℝ (m - a) g x‖ +
            ‖iteratedFDeriv ℝ a f y‖ *
              ‖iteratedFDeriv ℝ (m - a) g x - iteratedFDeriv ℝ (m - a) g y‖) ≤
        ‖B‖ * ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) *
          (2 * (D : ℝ) * (K₁ : ℝ) * (K₂ : ℝ) * ‖x - y‖ ^ (κ : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (norm_nonneg B)
      have ha_le : a ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ha)
      have hma_le : m - a ≤ m := Nat.sub_le m a
      have hfS := norm_sub_le_of_holderOnWith (hf_hol a ha_le) hx hy
      have hgS := norm_sub_le_of_holderOnWith (hg_hol (m - a) hma_le) hx hy
      have hfxN := hf.norm_iteratedFDeriv_le a ha_le y hy
      have hgxN := hg.norm_iteratedFDeriv_le (m - a) hma_le x hx
      have h1 : ‖iteratedFDeriv ℝ a f x - iteratedFDeriv ℝ a f y‖ *
            ‖iteratedFDeriv ℝ (m - a) g x‖ ≤
          ((K₁ * D : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) * (K₂ : ℝ) :=
        mul_le_mul hfS hgxN (norm_nonneg _) (by positivity)
      have h2 : ‖iteratedFDeriv ℝ a f y‖ *
            ‖iteratedFDeriv ℝ (m - a) g x - iteratedFDeriv ℝ (m - a) g y‖ ≤
          (K₁ : ℝ) * (((K₂ * D : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ)) :=
        mul_le_mul hfxN hgS (norm_nonneg _) K₁.coe_nonneg
      refine mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq ?_) (by positivity)
      push_cast
      ring
    have hsum_eval :
        ‖B‖ * ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) *
          (2 * (D : ℝ) * (K₁ : ℝ) * (K₂ : ℝ) * ‖x - y‖ ^ (κ : ℝ)) =
        ((2 ^ (m + 1) * D * ‖B‖₊ * K₁ * K₂ : ℝ≥0) : ℝ) * ‖x - y‖ ^ (κ : ℝ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast [coe_nnnorm]
      ring
    exact hbil.trans (hsum.trans_eq hsum_eval)

end Bilinear

end AnalysisBase.Holder
