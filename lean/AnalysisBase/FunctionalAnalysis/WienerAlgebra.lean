/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.WienerAlgebra

/-!
# Analytic Wiener algebras on the circle

For `ρ ≥ 0` the space `W_ρ` of sequences `c : ℤ → ℂ` with `∑ ‖c k‖ * exp (ρ * |k|) < ∞` is a
Banach algebra under convolution. This file develops the scale `W_ρ`, indexed by `ρ`:

* `WienerSummable`, `wienerNorm`: membership and norm; both are monotone in `ρ`;
* `convFourier`: convolution, with `wienerNorm ρ (a * b) ≤ wienerNorm ρ a * wienerNorm ρ b`;
* `convPow` and `expWiener`: powers and the exponential series, with
  `wienerNorm ρ (expWiener c) ≤ exp (wienerNorm ρ c)`;
* `diffFourier`: the derivative multiplier `2 π i k c_k`, which maps `W_ρ'` to `W_ρ` for
  `ρ < ρ'` with a Cauchy estimate in `1 / (ρ' - ρ)`;
* `RealFourier`: the Hermitian condition `c (-k) = conj (c k)`, preserved by all of these;
* `evalFourier`: the Fourier series `∑ c k * exp (2 π i k a)`, which is `1`-periodic, real for
  Hermitian `c`, turns convolution into product and `expWiener` into `exp`, and is
  differentiable termwise for `ρ > 0`.
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace AnalysisBase.FunctionalAnalysis


lemma wienerNorm_nonneg (ρ : ℝ) (c : ℤ → ℂ) : 0 ≤ wienerNorm ρ c :=
  tsum_nonneg fun _ ↦ by positivity
/-- The scale `W_ρ` decreases in `ρ`. -/
lemma wienerSummable_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {c : ℤ → ℂ}
    (hc : WienerSummable ρ₂ c) : WienerSummable ρ₁ c :=
  hc.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)))
      (norm_nonneg _)
/-- The Wiener norm is monotone in `ρ`. -/
lemma wienerNorm_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {c : ℤ → ℂ}
    (hc : WienerSummable ρ₂ c) : wienerNorm ρ₁ c ≤ wienerNorm ρ₂ c :=
  (wienerSummable_mono hρ hc).tsum_le_tsum (fun _ ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg _))) (norm_nonneg _)) hc
lemma wienerSummable_zero (ρ : ℝ) : WienerSummable ρ (0 : ℤ → ℂ) := by
  simp [WienerSummable, summable_zero]
lemma wienerNorm_zero (ρ : ℝ) : wienerNorm ρ (0 : ℤ → ℂ) = 0 := by simp [wienerNorm]
lemma wienerSummable_add {ρ : ℝ} {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    WienerSummable ρ (fun k ↦ a k + b k) :=
  (ha.add hb).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
    nlinarith [norm_add_le (a k) (b k), Real.exp_pos (ρ * |(k : ℝ)|)]
/-- Triangle inequality for the Wiener norm. -/
lemma wienerNorm_add_le {ρ : ℝ} {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    wienerNorm ρ (fun k ↦ a k + b k) ≤ wienerNorm ρ a + wienerNorm ρ b := by
  rw [wienerNorm, wienerNorm, wienerNorm, ← ha.tsum_add hb]
  exact (wienerSummable_add ha hb).tsum_le_tsum (fun k ↦ by
    nlinarith [norm_add_le (a k) (b k), Real.exp_pos (ρ * |(k : ℝ)|)]) (ha.add hb)
lemma wienerSummable_smul {ρ : ℝ} (c : ℂ) {a : ℤ → ℂ} (ha : WienerSummable ρ a) :
    WienerSummable ρ (fun k ↦ c * a k) := by
  simpa [WienerSummable, norm_mul, mul_assoc] using ha.const_smul ‖c‖
lemma wienerNorm_smul {ρ : ℝ} (c : ℂ) {a : ℤ → ℂ} :
    wienerNorm ρ (fun k ↦ c * a k) = ‖c‖ * wienerNorm ρ a := by
  simp only [wienerNorm, norm_mul, mul_assoc, tsum_mul_left]
lemma wienerSummable_sum {ι : Type*} {ρ : ℝ} (s : Finset ι) {f : ι → ℤ → ℂ}
    (hf : ∀ i ∈ s, WienerSummable ρ (f i)) : WienerSummable ρ (fun k ↦ ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [show (fun _ : ℤ ↦ (0 : ℂ)) = 0 from rfl] using wienerSummable_zero ρ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact wienerSummable_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
lemma wienerNorm_sum_le {ι : Type*} {ρ : ℝ} (s : Finset ι) {f : ι → ℤ → ℂ}
    (hf : ∀ i ∈ s, WienerSummable ρ (f i)) :
    wienerNorm ρ (fun k ↦ ∑ i ∈ s, f i k) ≤ ∑ i ∈ s, wienerNorm ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (wienerNorm_zero ρ).le
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    linarith [wienerNorm_add_le (hf a (Finset.mem_insert_self _ _)) (wienerSummable_sum s
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
lemma wienerSummable_of_le {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c) :
    Summable (fun k : ℤ ↦ ‖c k‖) := hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
  nlinarith [norm_nonneg (c k), Real.one_le_exp (mul_nonneg hρ (abs_nonneg (k : ℝ)))]
private lemma abs_int_le_split (k j : ℤ) : |(k : ℝ)| ≤ |(j : ℝ)| + |((k - j : ℤ) : ℝ)| := by
  rw [show (k : ℝ) = (j : ℝ) + ((k - j : ℤ) : ℝ) by push_cast; ring]; exact abs_add_le _ _
private lemma finset_sum_tsum {α β : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] {ι : Type*} (s : Finset ι) {f : ι → β → α}
    (hf : ∀ i ∈ s, Summable (f i)) : (∑ i ∈ s, ∑' x, f i x) = ∑' x, ∑ i ∈ s, f i x := by
  classical
  suffices h : (∑ i ∈ s, ∑' x, f i x) = ∑' x, ∑ i ∈ s, f i x ∧
      Summable (fun x ↦ ∑ i ∈ s, f i x) from h.1
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | @insert i s hi ih =>
    obtain ⟨ih_eq, ih_s⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    exact ⟨by rw [Finset.sum_insert hi, ih_eq, ← hfi.tsum_add ih_s]; exact tsum_congr fun x ↦
      (Finset.sum_insert (s := s) (f := fun j ↦ f j x) hi).symm,
      by simpa [Finset.sum_insert hi] using hfi.add ih_s⟩
private lemma norm_exp_two_pi_I (k : ℤ) (a : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ) =
    ((2 * Real.pi * k * a : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Majorant for the convolution estimate. -/
private def Pw (ρ : ℝ) (a b : ℤ → ℂ) (k j : ℤ) : ℝ :=
  ‖a j‖ * Real.exp (ρ * |(j : ℝ)|) * (‖b (k - j)‖ * Real.exp (ρ * |((k - j : ℤ) : ℝ)|))

private lemma wiener_conv_aux {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    WienerSummable ρ (convFourier a b) ∧
      wienerNorm ρ (convFourier a b) ≤ wienerNorm ρ a * wienerNorm ρ b := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.2, p.1 - p.2), fun q ↦ (q.1 + q.2, q.1), fun _ ↦ by ext <;> simp,
      fun _ ↦ by ext <;> simp⟩
  have hsum_major : Summable (fun p : ℤ × ℤ ↦ Pw ρ a b p.1 p.2) :=
    e.summable_iff.mpr <| ha.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hF_k : ∀ k : ℤ, Summable (fun j : ℤ ↦ Pw ρ a b k j) := fun k ↦ hsum_major.prod_factor k
  have hF_sigma := (Equiv.sigmaEquivProd ℤ ℤ).summable_iff.mpr hsum_major
  have hsum_k := hF_sigma.sigma
  have hle_k : ∀ k : ℤ,
      ‖convFourier a b k‖ * Real.exp (ρ * |(k : ℝ)|) ≤ ∑' j : ℤ, Pw ρ a b k j := fun k ↦ by
    have hterm : ∀ j : ℤ, ‖a j * b (k - j)‖ * Real.exp (ρ * |(k : ℝ)|) ≤ Pw ρ a b k j := fun j ↦ by
      have hexp : Real.exp (ρ * |(k : ℝ)|) ≤
          Real.exp (ρ * |(j : ℝ)|) * Real.exp (ρ * |((k - j : ℤ) : ℝ)|) :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_int_le_split k j) hρ)).trans_eq
          (by rw [← Real.exp_add, mul_add])
      rw [norm_mul]
      exact (by gcongr : ‖a j‖ * ‖b (k - j)‖ * Real.exp (ρ * |(k : ℝ)|) ≤ ‖a j‖ * ‖b (k - j)‖ *
        (Real.exp (ρ * |(j : ℝ)|) * Real.exp (ρ * |((k - j : ℤ) : ℝ)|))).trans_eq
          (by dsimp [Pw]; ring)
    have hnorm_k : Summable (fun j : ℤ ↦ ‖a j * b (k - j)‖) := (hF_k k).of_norm_bounded_eventually
      (Eventually.of_forall fun j ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (le_mul_of_one_le_right (norm_nonneg _)
          (Real.one_le_exp_iff.mpr (mul_nonneg hρ (abs_nonneg _)))).trans (hterm j))
    calc ‖convFourier a b k‖ * Real.exp (ρ * |(k : ℝ)|)
        ≤ (∑' j : ℤ, ‖a j * b (k - j)‖) * Real.exp (ρ * |(k : ℝ)|) :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnorm_k) (Real.exp_pos _).le
      _ = ∑' j : ℤ, ‖a j * b (k - j)‖ * Real.exp (ρ * |(k : ℝ)|) := tsum_mul_right.symm
      _ ≤ _ := (hnorm_k.mul_right _).tsum_le_tsum hterm (hF_k k)
  have hconv_sum : WienerSummable ρ (convFourier a b) :=
    hsum_k.of_nonneg_of_le (fun _ ↦ by positivity) hle_k
  exact ⟨hconv_sum, (hconv_sum.tsum_le_tsum hle_k hsum_k).trans_eq <| hF_sigma.tsum_sigma.symm.trans
    <| ((Equiv.sigmaEquivProd ℤ ℤ).tsum_eq fun p : ℤ × ℤ ↦ Pw ρ a b p.1 p.2).trans <| (e.tsum_eq
      fun q : ℤ × ℤ ↦ ‖a q.1‖ * Real.exp (ρ * |(q.1 : ℝ)|) *
        (‖b q.2‖ * Real.exp (ρ * |(q.2 : ℝ)|))).trans
      (tsum_mul_tsum_of_summable_norm ha.norm hb.norm).symm⟩

/-- `W_ρ` is closed under convolution for `ρ ≥ 0`. -/
theorem wienerSummable_conv {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    WienerSummable ρ (convFourier a b) := (wiener_conv_aux hρ ha hb).1
/-- Submultiplicativity of the Wiener norm under convolution (`ρ ≥ 0`). -/
theorem wienerNorm_conv_le {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    wienerNorm ρ (convFourier a b) ≤ wienerNorm ρ a * wienerNorm ρ b := (wiener_conv_aux hρ ha hb).2

private lemma abs_mul_exp_neg_le {δ x : ℝ} (hδ : 0 < δ) (_hx : 0 ≤ x) :
    x * Real.exp (-(δ * x)) ≤ (Real.exp 1 * δ)⁻¹ := by
  have h1 : δ * x ≤ Real.exp (δ * x - 1) := by linarith [Real.add_one_le_exp (δ * x - 1)]
  have h2 : δ * x * Real.exp 1 ≤ Real.exp (δ * x) := by
    nlinarith [Real.exp_pos 1, show Real.exp (δ * x - 1) * Real.exp 1 = Real.exp (δ * x) by
      rw [← Real.exp_add]; ring_nf]
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq'
    (by field_simp [hδ.ne', (Real.exp_pos 1).ne'])
private lemma norm_diffFourier_mul_exp {ρ ρ' : ℝ} (hρ : ρ < ρ') (c : ℤ → ℂ) (k : ℤ) :
    ‖diffFourier c k‖ * Real.exp (ρ * |(k : ℝ)|) ≤
      (2 * Real.pi / (Real.exp 1 * (ρ' - ρ))) * (‖c k‖ * Real.exp (ρ' * |(k : ℝ)|)) := by
  have hnorm_d : ‖diffFourier c k‖ = 2 * Real.pi * |(k : ℝ)| * ‖c k‖ := by
    simp only [diffFourier, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_intCast, abs_of_pos Real.pi_pos]
  rw [hnorm_d, show Real.exp (ρ * |(k : ℝ)|) = Real.exp (-((ρ' - ρ) * |(k : ℝ)|)) *
    Real.exp (ρ' * |(k : ℝ)|) by rw [← Real.exp_add]; congr 1; ring]
  have hk_bound := abs_mul_exp_neg_le (sub_pos.mpr hρ) (abs_nonneg (k : ℝ))
  calc 2 * Real.pi * |(k : ℝ)| * ‖c k‖ *
      (Real.exp (-((ρ' - ρ) * |(k : ℝ)|)) * Real.exp (ρ' * |(k : ℝ)|))
      = 2 * Real.pi * (|(k : ℝ)| * Real.exp (-((ρ' - ρ) * |(k : ℝ)|))) *
          (‖c k‖ * Real.exp (ρ' * |(k : ℝ)|)) := by ring
    _ ≤ 2 * Real.pi * (Real.exp 1 * (ρ' - ρ))⁻¹ * (‖c k‖ * Real.exp (ρ' * |(k : ℝ)|)) := by gcongr
    _ = (2 * Real.pi / (Real.exp 1 * (ρ' - ρ))) * (‖c k‖ * Real.exp (ρ' * |(k : ℝ)|)) := by
        rw [div_eq_mul_inv]
/-- Spatial derivative `∂_a` is bounded from `W_{ρ'}` to `W_ρ` (`ρ < ρ'`). -/
theorem wienerSummable_diffFourier {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℤ → ℂ}
    (hc : WienerSummable ρ' c) : WienerSummable ρ (diffFourier c) :=
  (hc.const_smul (2 * Real.pi / (Real.exp 1 * (ρ' - ρ)))).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (norm_diffFourier_mul_exp hρ c)
/-- Cauchy scale derivative bound `‖∂_a c‖_ρ ≤ (2 π / (e (ρ' - ρ))) ‖c‖_{ρ'}`. -/
theorem wienerNorm_diffFourier_le {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℤ → ℂ}
    (hc : WienerSummable ρ' c) :
    wienerNorm ρ (diffFourier c) ≤ (2 * Real.pi / (Real.exp 1 * (ρ' - ρ))) * wienerNorm ρ' c := by
  rw [wienerNorm, wienerNorm, ← tsum_mul_left]
  exact (wienerSummable_diffFourier hρ hc).tsum_le_tsum (norm_diffFourier_mul_exp hρ c)
    (hc.const_smul (2 * Real.pi / (Real.exp 1 * (ρ' - ρ))))

/-! ### 2. Real-Fourier Condition, Powers, Exponential, and Evaluation -/


lemma realFourier_zero : RealFourier (0 : ℤ → ℂ) := fun _ ↦ by simp
lemma realFourier_delta0 : RealFourier delta0 := fun k ↦ by simp [delta0]
lemma realFourier_add {a b : ℤ → ℂ} (ha : RealFourier a) (hb : RealFourier b) :
    RealFourier (a + b) := fun k ↦ by simp [ha k, hb k]
lemma realFourier_neg {a : ℤ → ℂ} (ha : RealFourier a) : RealFourier (-a) := fun k ↦ by simp [ha k]
lemma realFourier_smul_real (r : ℝ) {a : ℤ → ℂ} (ha : RealFourier a) :
    RealFourier (fun k ↦ (r : ℂ) * a k) := fun k ↦ by simp [ha k]
/-- The derivative multiplier preserves the Hermitian condition. -/
lemma realFourier_diffFourier {a : ℤ → ℂ} (ha : RealFourier a) : RealFourier (diffFourier a) :=
  fun k ↦ by
    simp only [diffFourier, Int.cast_neg, star_mul', Complex.star_def, ha k,
      Complex.conj_ofReal, map_ofNat, Complex.conj_I, map_intCast]; ring
/-- Convolution preserves the Hermitian condition. -/
lemma realFourier_convFourier {a b : ℤ → ℂ} (ha : RealFourier a) (hb : RealFourier b) :
    RealFourier (convFourier a b) := fun k ↦ by
  dsimp only [convFourier]
  have heq : (∑' j : ℤ, a j * b (-k - j)) = ∑' j : ℤ, starRingEnd ℂ (a j * b (k - j)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun j ↦ by
      simp only [Equiv.neg_apply, show -k - (-j) = -(k - j) by ring, ha j, hb (k - j),
        Complex.star_def, map_mul]
  rw [heq, ← Complex.conj_tsum, Complex.star_def]
lemma realFourier_convPow {c : ℤ → ℂ} (hc : RealFourier c) (n : ℕ) :
    RealFourier (convPow c n) := by
  induction n with
  | zero => exact realFourier_delta0 | succ _ ih => exact realFourier_convFourier hc ih
lemma wienerSummable_delta0 (ρ : ℝ) : WienerSummable ρ delta0 :=
  summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [delta0, Finset.mem_singleton.not.mp hk]
lemma wienerNorm_delta0 (ρ : ℝ) : wienerNorm ρ delta0 = 1 := by
  rw [wienerNorm, tsum_eq_single (0 : ℤ)] <;> simp [delta0]
lemma wienerSummable_convPow {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c) (n : ℕ) :
    WienerSummable ρ (convPow c n) := by
  induction n with
  | zero => exact wienerSummable_delta0 ρ | succ _ ih => exact wienerSummable_conv hρ hc ih
lemma wienerNorm_convPow_le {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c) (n : ℕ) :
    wienerNorm ρ (convPow c n) ≤ (wienerNorm ρ c) ^ n := by
  induction n with
  | zero => simp [convPow, wienerNorm_delta0]
  | succ n ih => exact (wienerNorm_conv_le hρ hc (wienerSummable_convPow hρ hc n)).trans <|
      (mul_le_mul_of_nonneg_left ih (wienerNorm_nonneg ρ c)).trans_eq (pow_succ' _ _).symm

private lemma summable_expWiener_prod {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c) :
    Summable (fun p : ℕ × ℤ ↦
      ((Nat.factorial p.1 : ℝ)⁻¹) * (‖convPow c p.1 p.2‖ * Real.exp (ρ * |(p.2 : ℝ)|))) ∧
    (∑' p : ℕ × ℤ,
      ((Nat.factorial p.1 : ℝ)⁻¹) * (‖convPow c p.1 p.2‖ * Real.exp (ρ * |(p.2 : ℝ)|))) ≤
      Real.exp (wienerNorm ρ c) := by
  let G : ℕ → ℤ → ℝ :=
    fun n k ↦ ((Nat.factorial n : ℝ)⁻¹) * (‖convPow c n k‖ * Real.exp (ρ * |(k : ℝ)|))
  have hsum_n := Real.summable_pow_div_factorial (wienerNorm ρ c)
  have hexp_eq : (∑' n : ℕ, (wienerNorm ρ c) ^ n / (Nat.factorial n : ℝ)) =
      Real.exp (wienerNorm ρ c) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (wienerNorm ρ c)).symm
  have hbd : ∀ s : Finset (ℕ × ℤ), ∑ p ∈ s, G p.1 p.2 ≤ Real.exp (wienerNorm ρ c) := fun s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
      (fun _ _ _ ↦ by dsimp [G]; positivity)).trans_eq (Finset.sum_product ..) |>.trans <|
      (Finset.sum_le_sum fun n _ ↦ by
        dsimp only [G]; rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm ((wienerNorm ρ c) ^ n)]
        exact mul_le_mul_of_nonneg_left (((wienerSummable_convPow hρ hc n).sum_le_tsum _
          fun _ _ ↦ by positivity).trans (wienerNorm_convPow_le hρ hc n)) (by positivity)).trans <|
      (hsum_n.sum_le_tsum _ fun _ _ ↦ div_nonneg (pow_nonneg (wienerNorm_nonneg ρ c) _)
        (Nat.cast_nonneg _)).trans_eq hexp_eq
  have hs := summable_of_sum_le (fun _ ↦ by dsimp [G]; positivity) hbd
  exact ⟨hs, hs.tsum_le_of_sum_le hbd⟩
/-- `exp^*` maps `W_ρ` to itself with `‖exp^* c‖_ρ ≤ exp ‖c‖_ρ` (`ρ ≥ 0`). -/
lemma wienerSummable_expWiener {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c) :
    WienerSummable ρ (expWiener c) ∧ wienerNorm ρ (expWiener c) ≤ Real.exp (wienerNorm ρ c) := by
  obtain ⟨hprod, hprod_le⟩ := summable_expWiener_prod hρ hc
  let G : ℕ → ℤ → ℝ :=
    fun n k ↦ ((Nat.factorial n : ℝ)⁻¹) * (‖convPow c n k‖ * Real.exp (ρ * |(k : ℝ)|))
  let eSig : (_ : ℤ) × ℕ ≃ ℕ × ℤ := (Equiv.sigmaEquivProd ℤ ℕ).trans (Equiv.prodComm ℤ ℕ)
  have hcol : ∀ k : ℤ, Summable (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) * convPow c n k) := fun k ↦
    ((eSig.summable_iff.mpr hprod).sigma_factor k).of_norm_bounded_eventually
      (Eventually.of_forall fun n ↦ by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _)
          (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) (by positivity))
  have hle_k : ∀ k : ℤ, ‖expWiener c k‖ * Real.exp (ρ * |(k : ℝ)|) ≤ ∑' n : ℕ, G n k := fun k ↦ by
    have hn : ‖expWiener c k‖ ≤ ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) * ‖convPow c n k‖ :=
      (norm_tsum_le_tsum_norm (hcol k).norm).trans_eq <|
        tsum_congr fun n ↦ by rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq
      (tsum_mul_right.symm.trans <| tsum_congr fun n ↦ by dsimp [G]; ring)
  have hswap : Summable (fun k : ℤ ↦ ∑' n : ℕ, G n k) ∧
      (∑' k : ℤ, ∑' n : ℕ, G n k) = ∑' p : ℕ × ℤ, G p.1 p.2 :=
    ⟨(eSig.summable_iff.mpr hprod).sigma,
      ((eSig.summable_iff.mpr hprod).tsum_sigma.symm.trans (eSig.tsum_eq fun q ↦ G q.1 q.2))⟩
  have hsum : WienerSummable ρ (expWiener c) :=
    hswap.1.of_nonneg_of_le (fun _ ↦ by positivity) hle_k
  exact ⟨hsum, (hsum.tsum_le_tsum hle_k hswap.1).trans (hswap.2 ▸ hprod_le)⟩
/-- `exp^*` preserves the Hermitian condition. -/
lemma realFourier_expWiener {c : ℤ → ℂ} (hreal : RealFourier c) : RealFourier (expWiener c) :=
  fun k ↦ by
    dsimp only [expWiener]
    rw [show (∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) * convPow c n (-k)) = ∑' n : ℕ,
      starRingEnd ℂ (((Nat.factorial n : ℂ)⁻¹) * convPow c n k) from tsum_congr fun n ↦ by
        rw [realFourier_convPow hreal n k]; simp, ← Complex.conj_tsum, Complex.star_def]
/-- The Fourier series is `1`-periodic. -/
lemma evalFourier_periodic (c : ℤ → ℂ) (a : ℝ) : evalFourier c (a + 1) = evalFourier c a :=
  tsum_congr fun k ↦ congrArg (c k * ·) <| by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((a + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ) + k * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- The Fourier series of a Hermitian sequence in `W_0` is real. -/
lemma evalFourier_real {c : ℤ → ℂ} (_hc : WienerSummable 0 c) (hreal : RealFourier c) (a : ℝ) :
    (evalFourier c a).im = 0 := by
  rw [← Complex.conj_eq_iff_im]; dsimp only [evalFourier]
  rw [Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Complex.star_def, map_mul, hreal k, Complex.conj_conj]
  congr 1; rw [← Complex.exp_conj]; congr 1
  rw [show ((-k : ℤ) : ℂ) = -((k : ℤ) : ℂ) by push_cast; rfl]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_neg, map_intCast]; ring
lemma evalFourier_add {a b : ℤ → ℂ} (ha : WienerSummable 0 a) (hb : WienerSummable 0 b) (x : ℝ) :
    evalFourier (a + b) x = evalFourier a x + evalFourier b x := by
  have ht : ∀ {f : ℤ → ℂ}, WienerSummable 0 f →
      Summable (fun k : ℤ ↦ f k * Complex.exp (2 * Real.pi * Complex.I * k * x)) := fun hf ↦
    Summable.of_norm_bounded (wienerSummable_of_le le_rfl hf) fun k ↦ by
      rw [norm_mul, norm_exp_two_pi_I k x, mul_one]
  dsimp only [evalFourier]; simp_rw [Pi.add_apply, add_mul]; exact (ht ha).tsum_add (ht hb)
lemma evalFourier_smul (α : ℂ) {a : ℤ → ℂ} (x : ℝ) :
    evalFourier (fun k ↦ α * a k) x = α * evalFourier a x := by
  dsimp only [evalFourier]; rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
lemma evalFourier_delta0 (x : ℝ) : evalFourier delta0 x = 1 := by
  rw [evalFourier, tsum_eq_single (0 : ℤ)] <;> simp [delta0]

/-- The Fourier series turns convolution into product. -/
lemma evalFourier_conv {a b : ℤ → ℂ} (ha : WienerSummable 0 a) (hb : WienerSummable 0 b) (x : ℝ) :
    evalFourier (convFourier a b) x = evalFourier a x * evalFourier b x := by
  let term : (ℤ → ℂ) → ℤ → ℂ := fun f k ↦ f k * Complex.exp (2 * Real.pi * Complex.I * k * x)
  have hterm : ∀ {f : ℤ → ℂ}, WienerSummable 0 f → Summable (term f) := fun hf ↦
    Summable.of_norm_bounded (wienerSummable_of_le le_rfl hf) fun k ↦ by
      dsimp [term]; rw [norm_mul, norm_exp_two_pi_I k x, mul_one]
  have ha0 := hterm ha; have hb0 := hterm hb
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (p.2, p.1 - p.2), fun q ↦ (q.1 + q.2, q.1),
    fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩
  have hexp_split : ∀ p : ℤ × ℤ, a p.2 * b (p.1 - p.2) *
      Complex.exp (2 * Real.pi * Complex.I * p.1 * x) =
      term a (e p).1 * term b (e p).2 := fun p ↦ by
    simp only [e, term, Equiv.coe_fn_mk]
    rw [mul_mul_mul_comm, ← Complex.exp_add, show (2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ) *
      (x : ℂ)) + (2 * Real.pi * Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * x) =
      2 * Real.pi * Complex.I * (p.1 : ℂ) * x by push_cast; ring]
  have hprod_p : Summable (fun p : ℤ × ℤ ↦
      a p.2 * b (p.1 - p.2) * Complex.exp (2 * Real.pi * Complex.I * p.1 * x)) := by
    rw [show (fun p : ℤ × ℤ ↦ _) = _ from funext hexp_split]
    exact e.summable_iff.mpr <| (ha0.norm.mul_of_nonneg hb0.norm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).of_norm_bounded fun q ↦ (norm_mul _ _).le
  calc evalFourier (convFourier a b) x
      = ∑' k : ℤ, ∑' j : ℤ, a j * b (k - j) * Complex.exp (2 * Real.pi * Complex.I * k * x) :=
        tsum_congr fun _ ↦ by rw [convFourier, ← tsum_mul_right]
    _ = ∑' q : ℤ × ℤ, term a q.1 * term b q.2 :=
        ((((Equiv.sigmaEquivProd ℤ ℤ).summable_iff.mpr hprod_p).tsum_sigma.symm).trans
          ((Equiv.sigmaEquivProd ℤ ℤ).tsum_eq fun p : ℤ × ℤ ↦
            a p.2 * b (p.1 - p.2) * Complex.exp (2 * Real.pi * Complex.I * p.1 * x))).trans
          ((tsum_congr hexp_split).trans (e.tsum_eq fun q ↦ term a q.1 * term b q.2))
    _ = evalFourier a x * evalFourier b x := (tsum_mul_tsum_of_summable_norm ha0.norm hb0.norm).symm
lemma evalFourier_convPow {c : ℤ → ℂ} (hc : WienerSummable 0 c) (n : ℕ) (x : ℝ) :
    evalFourier (convPow c n) x = (evalFourier c x) ^ n := by
  induction n with
  | zero => simp [convPow, evalFourier_delta0]
  | succ n ih =>
    rw [convPow, evalFourier_conv hc (wienerSummable_convPow le_rfl hc n) x, ih, pow_succ']
private lemma summable_expWiener_norm_prod {c : ℤ → ℂ} (hc : WienerSummable 0 c) (x : ℝ) :
    Summable (fun p : ℕ × ℤ ↦ ‖((Nat.factorial p.1 : ℂ)⁻¹) * convPow c p.1 p.2 *
      Complex.exp (2 * Real.pi * Complex.I * p.2 * x)‖) :=
  (summable_expWiener_prod le_rfl hc).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_exp_two_pi_I p.2 x, mul_one]; simp
/-- The Fourier series turns `exp^*` into `exp`. -/
lemma evalFourier_expWiener {c : ℤ → ℂ} (hc : WienerSummable 0 c) (x : ℝ) :
    evalFourier (expWiener c) x = Complex.exp (evalFourier c x) := by
  let F : ℕ → ℤ → ℂ := fun n k ↦
    ((Nat.factorial n : ℂ)⁻¹) * convPow c n k * Complex.exp (2 * Real.pi * Complex.I * k * x)
  have hprod : Summable (fun p : ℕ × ℤ ↦ F p.1 p.2) := (summable_expWiener_norm_prod hc x).of_norm
  let eSig : (_ : ℤ) × ℕ ≃ ℕ × ℤ := (Equiv.sigmaEquivProd ℤ ℕ).trans (Equiv.prodComm ℤ ℕ)
  have hswap : (∑' k : ℤ, ∑' n : ℕ, F n k) = ∑' n : ℕ, ∑' k : ℤ, F n k :=
    (((eSig.summable_iff.mpr hprod).tsum_sigma.symm).trans
      ((eSig.tsum_eq fun q ↦ F q.1 q.2).trans
        ((Equiv.sigmaEquivProd ℕ ℤ).tsum_eq fun q ↦ F q.1 q.2).symm)).trans
      ((Equiv.sigmaEquivProd ℕ ℤ).summable_iff.mpr hprod).tsum_sigma
  rw [show evalFourier (expWiener c) x = ∑' k : ℤ, ∑' n : ℕ, F n k from
    tsum_congr fun k ↦ by rw [expWiener, ← tsum_mul_right], hswap,
    show Complex.exp (evalFourier c x) = ∑' n : ℕ, (evalFourier c x) ^ n / (Nat.factorial n : ℂ)
      from by simpa [Complex.exp_eq_exp_ℂ] using
        congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) (evalFourier c x)]
  refine tsum_congr fun n ↦ ?_
  rw [show (fun k : ℤ ↦ F n k) = fun k ↦ ((Nat.factorial n : ℂ)⁻¹) *
    (convPow c n k * Complex.exp (2 * Real.pi * Complex.I * k * x)) from by ext k; dsimp [F]; ring,
    tsum_mul_left]
  change ((Nat.factorial n : ℂ)⁻¹) * evalFourier (convPow c n) x = _
  rw [evalFourier_convPow hc n x, div_eq_mul_inv, mul_comm]

/-- For `ρ > 0` the Fourier series is differentiable termwise. -/
lemma hasDerivAt_evalFourier {ρ : ℝ} (hρ : 0 < ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c)
    (a : ℝ) : HasDerivAt (evalFourier c) (evalFourier (diffFourier c) a) a := by
  have hg : ∀ k : ℤ, ∀ x ∈ (univ : Set ℝ),
      HasDerivAt (fun y : ℝ ↦ c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * y))
        (diffFourier c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * x)) x :=
    fun k x _ ↦ by simpa [diffFourier, mul_assoc, mul_left_comm, mul_comm] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
        (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))).cexp.const_mul (c k)
  exact hasDerivAt_tsum_of_isPreconnected (wienerSummable_of_le le_rfl (wienerSummable_diffFourier
      hρ hc)) isOpen_univ isPreconnected_univ hg (fun k x _ ↦ by
    rw [norm_mul, norm_exp_two_pi_I k x, mul_one]) (mem_univ 0) (Summable.of_norm_bounded
      (wienerSummable_of_le hρ.le hc) (fun _ ↦ by simp)) (mem_univ a)

end AnalysisBase.FunctionalAnalysis
