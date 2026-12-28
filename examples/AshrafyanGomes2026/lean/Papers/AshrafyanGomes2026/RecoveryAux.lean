/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RecoveryProduct

/-!
# Theorem 5.5: auxiliary facts

Finite sums of test functions, additivity of the pairing, integration by parts for a smooth
function against a test function, and the exhaustion of `Ω` by cutoffs from which the partition
of unity `φᵢ = χ_{i+1} - χᵢ` of the proof is built (line 1411: "a nonnegative, locally finite
partition of unity `φᵢ ∈ C_c^∞(Ω)`"). The partition of unity is built by hand, as the differences
of an increasing sequence of cutoffs, because a Mathlib `SmoothPartitionOfUnity` lives on all of
`ℝ²` and cannot be locally finite in `Ω` up to `∂Ω`.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

variable {Ω : Set (ℝ × ℝ)}

/-! ### Finite sums -/

theorem isTestFn_finsum {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, IsTestFn Ω (f i)) (N : ℕ) :
    IsTestFn Ω (fun p => ∑ i ∈ Finset.range N, f i p) := by
  induction N with
  | zero => simpa using (isTestFn_zero (Ω := Ω))
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact isTestFn_add ih (hf N)

theorem TD2Pairing_zero {ψ : ℝ × ℝ → ℝ} :
    TD2Pairing Ω ψ (fun _ => 0) (fun _ => 0) = 0 := by
  have := TD2Pairing_cmul (ψ := ψ) (Ω := Ω) isTestFn_zero isTestFn_zero 0
  simpa using this

/-- The pairing is additive in the test field, for finite sums. -/
theorem TD2Pairing_finsum {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω) {A B : ℕ → ℝ × ℝ → ℝ}
    (hA : ∀ i, IsTestFn Ω (A i)) (hB : ∀ i, IsTestFn Ω (B i)) (N : ℕ) :
    TD2Pairing Ω ψ (fun p => ∑ i ∈ Finset.range N, A i p)
        (fun p => ∑ i ∈ Finset.range N, B i p) =
      ∑ i ∈ Finset.range N, TD2Pairing Ω ψ (A i) (B i) := by
  induction N with
  | zero => simpa using (TD2Pairing_zero (Ω := Ω) (ψ := ψ))
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [TD2Pairing_add hψ (isTestFn_finsum hA N) (isTestFn_finsum hB N) (hA N) (hB N), ih]

/-- The pairing is additive in the function, for finite sums. -/
theorem TD2Pairing_finsum_fun {Ψ : ℕ → ℝ × ℝ → ℝ} (hΨ : ∀ i, IntegrableOn (Ψ i) Ω)
    {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) (N : ℕ) :
    TD2Pairing Ω (fun p => ∑ i ∈ Finset.range N, Ψ i p) Φ₁ Φ₂ =
      ∑ i ∈ Finset.range N, TD2Pairing Ω (Ψ i) Φ₁ Φ₂ := by
  have hk := isTestFn_kern h1 h2
  simp only [TD2Pairing_eq_kern, Finset.sum_mul]
  exact integral_finset_sum _ fun i _ => tf_integrableOn_mul hk (hΨ i)

/-! ### Vanishing off the support -/

theorem dx_eq_zero_of_notMem {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ tsupport f) : dx f p = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hp => h (tsupport_fderiv_apply_subset ℝ (1, 0) hp))

theorem dy_eq_zero_of_notMem {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ tsupport f) : dy f p = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hp => h (tsupport_fderiv_apply_subset ℝ (0, 1) hp))

theorem notMem_tsupport_dx {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ tsupport f) :
    p ∉ tsupport (dx f) := fun hp => h (tsupport_fderiv_apply_subset ℝ (1, 0) hp)

theorem notMem_tsupport_dy {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ tsupport f) :
    p ∉ tsupport (dy f) := fun hp => h (tsupport_fderiv_apply_subset ℝ (0, 1) hp)

theorem kern_eq_zero_of_notMem {Φ₁ Φ₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h1 : p ∉ tsupport Φ₁)
    (h2 : p ∉ tsupport Φ₂) : kern Φ₁ Φ₂ p = 0 := by
  simp only [kern]
  rw [dx_eq_zero_of_notMem (notMem_tsupport_dy h1), dx_eq_zero_of_notMem (notMem_tsupport_dx h2),
    dy_eq_zero_of_notMem (notMem_tsupport_dy h2)]
  ring

/-- A function that is locally constant has zero partial derivatives. -/
theorem dx_eq_zero_of_eventuallyEq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {c : ℝ}
    (h : f =ᶠ[nhds p] fun _ => c) : dx f p = 0 := by
  simp only [dx, h.fderiv_eq]
  simp

theorem dy_eq_zero_of_eventuallyEq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {c : ℝ}
    (h : f =ᶠ[nhds p] fun _ => c) : dy f p = 0 := by
  simp only [dy, h.fderiv_eq]
  simp

/-! ### Integration by parts of a smooth function against a test function -/

theorem integral_ibp_smooth {q χ : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hχ : IsTestFn Ω χ)
    (v : ℝ × ℝ) :
    ∫ p in Ω, q p * fderiv ℝ χ p v = -∫ p in Ω, fderiv ℝ q p v * χ p := by
  have cq := hq.continuous
  have cχ := hχ.1.continuous
  have cq' : Continuous fun x => fderiv ℝ q x v :=
    (contDiff_infty_iff_fderiv.mp hq).2.continuous.clm_apply continuous_const
  have cχ' : Continuous fun x => fderiv ℝ χ x v :=
    (contDiff_infty_iff_fderiv.mp hχ.1).2.continuous.clm_apply continuous_const
  have h1 : Integrable (fun x => q x * fderiv ℝ χ x v) :=
    (cq.mul cχ').integrable_of_hasCompactSupport
      (hχ.2.1.fderiv_apply (𝕜 := ℝ) v).mul_left
  have h2 : Integrable (fun x => fderiv ℝ q x v * χ x) :=
    (cq'.mul cχ).integrable_of_hasCompactSupport hχ.2.1.mul_left
  have h3 : Integrable (fun x => q x * χ x) :=
    (cq.mul cχ).integrable_of_hasCompactSupport hχ.2.1.mul_left
  have hz : ∀ x, x ∉ Ω → fderiv ℝ χ x v = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ χ y v)
      (fun h => hx (hχ.2.2 (tsupport_fderiv_apply_subset ℝ v h)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      simp [hz x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2 h))])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => (hq.differentiable (by simp)) x) (fun x _ => (hχ.1.differentiable (by simp)) x)

/-- A smooth function with integrable partial derivatives has them as weak gradient. -/
theorem hasWeakGrad_smooth {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    HasWeakGrad Ω q (dx q) (dy q) := fun χ hχ =>
  ⟨integral_ibp_smooth hq hχ (1, 0), integral_ibp_smooth hq hχ (0, 1)⟩

/-! ### The exhaustion by cutoffs -/

/-- An exhaustion of `Ω` by cutoffs: `χₙ ∈ C_c^∞(Ω)`, `0 ≤ χₙ ≤ χ_{n+1} ≤ 1`, `χ₀ = 0`, and every
compact subset of `Ω` has a neighbourhood on which `χₙ = 1` for all large `n`. -/
structure Exh (Ω : Set (ℝ × ℝ)) where
  χ : ℕ → ℝ × ℝ → ℝ
  test : ∀ n, IsTestFn Ω (χ n)
  zero : ∀ p, χ 0 p = 0
  nonneg : ∀ n p, 0 ≤ χ n p
  le_one : ∀ n p, χ n p ≤ 1
  mono : ∀ n p, χ n p ≤ χ (n + 1) p
  loc : ∀ K, IsCompact K → K ⊆ Ω → ∃ N : ℕ, ∃ W : Set (ℝ × ℝ), IsOpen W ∧ K ⊆ W ∧
    ∀ n ≥ N, ∀ x ∈ W, χ n x = 1

/-- The partition of unity `φᵢ = χ_{i+1} - χᵢ`. -/
def Exh.phi (E : Exh Ω) (i : ℕ) (p : ℝ × ℝ) : ℝ := E.χ (i + 1) p - E.χ i p

theorem Exh.isTestFn_phi (E : Exh Ω) (i : ℕ) : IsTestFn Ω (E.phi i) :=
  isTestFn_sub (E.test (i + 1)) (E.test i)

theorem Exh.phi_nonneg (E : Exh Ω) (i : ℕ) (p : ℝ × ℝ) : 0 ≤ E.phi i p :=
  sub_nonneg.mpr (E.mono i p)

theorem Exh.sum_phi (E : Exh Ω) (N : ℕ) (p : ℝ × ℝ) :
    ∑ i ∈ Finset.range N, E.phi i p = E.χ N p := by
  simp only [Exh.phi]
  rw [Finset.sum_range_sub (fun i => E.χ i p), E.zero, sub_zero]

theorem Exh.phi_eq_zero (E : Exh Ω) {N : ℕ} {W : Set (ℝ × ℝ)} (hW : ∀ n ≥ N, ∀ x ∈ W, E.χ n x = 1)
    {i : ℕ} (hi : N ≤ i) {x : ℝ × ℝ} (hx : x ∈ W) : E.phi i x = 0 := by
  simp only [Exh.phi]
  rw [hW (i + 1) (by omega) x hx, hW i hi x hx, sub_self]

end Relaxed

end CrowdCollision
