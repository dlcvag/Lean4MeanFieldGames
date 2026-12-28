/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.KernelMollify
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RelaxedRepresent
import Papers.AshrafyanGomes2026.RecoveryProduct
import Papers.AshrafyanGomes2026.RecoveryConvolution
import Papers.AshrafyanGomes2026.RecoveryMollify
import Papers.AshrafyanGomes2026.RecoveryAux

/-!
# Theorem 5.5, part (c): the energy bound

The bound `∫|TD²ψ_k| ≤ (1 + 1/k)|μ|(Ω) + 1/k` (`eq:dense_recovery_upper`, line 1580), in the dual
form in which the proof is carried out here: for every test field `Φ` with `|Φ| ≤ 1`,

`⟨TD²(Σ_{i<N} φᵢ ψ_{nᵢ}), Φ⟩ ≤ (1 + η) |μ|(Ω) + η`.

The paper bounds the `L¹` norm of `M_k = Σ φᵢ (ρ_{δᵢ} * μ̃)` by Tonelli. Here the pairing with `Φ`
is moved onto `μ` (`TD2Pairing_molU`), where it is the pairing of `μ` with the single continuous
field `Σᵢ ρ̌ₙᵢ ⋆ (φᵢ Φ)`, whose pointwise size is at most `Σ_i (ρ̌ₙᵢ ⋆ φᵢ) ≤ Σᵢ φᵢ + Σᵢ εᵢ ≤ 1 + η`
(the paper's choice (3), line 1465). No Tonelli is needed, the sup-norm bound of a vector measure
suffices (`abs_measurePairing_le`). The remainders `ℛ_{φᵢ}[ψ_{nᵢ} - ψ]` are bounded by the choice
(2) and `Σᵢ ℛ_{φᵢ}[ψ] = 0` where `Σᵢ φᵢ = 1` near the support of `Φ`.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal Pointwise

variable {Ω : Set (ℝ × ℝ)}

theorem integrable_dx_molU (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) (n : ℕ) :
    Integrable (dx (molU Ω u n)) ∧ Integrable (dy (molU Ω u n)) := by
  have loc := (hu.integrable_indicator hΩ.measurableSet).locallyIntegrable
  have hm := mol_props.1 n
  have hc := hasCompactSupport_mol n
  have hi := hu.integrable_indicator hΩ.measurableSet
  refine ⟨?_, ?_⟩
  · rw [molU, dx_conv loc hm hc]
    exact hi.integrable_convolution (lsmul ℝ ℝ)
      ((contDiff_dx hm).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dx hc))
  · rw [molU, dy_conv loc hm hc]
    exact hi.integrable_convolution (lsmul ℝ ℝ)
      ((contDiff_dy hm).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dy hc))

theorem dx_finsum {f : ℕ → ℝ × ℝ → ℝ} (hd : ∀ i, Differentiable ℝ (f i)) (N : ℕ) :
    dx (fun p => ∑ i ∈ Finset.range N, f i p) = fun p => ∑ i ∈ Finset.range N, dx (f i) p := by
  induction N with
  | zero => funext p; simp [dx]
  | succ N ih =>
    have hs : Differentiable ℝ (fun p => ∑ i ∈ Finset.range N, f i p) :=
      Differentiable.fun_sum fun i _ => hd i
    simp only [Finset.sum_range_succ]
    rw [dx_add hs (hd N), ih]

theorem dy_finsum {f : ℕ → ℝ × ℝ → ℝ} (hd : ∀ i, Differentiable ℝ (f i)) (N : ℕ) :
    dy (fun p => ∑ i ∈ Finset.range N, f i p) = fun p => ∑ i ∈ Finset.range N, dy (f i) p := by
  induction N with
  | zero => funext p; simp [dy]
  | succ N ih =>
    have hs : Differentiable ℝ (fun p => ∑ i ∈ Finset.range N, f i p) :=
      Differentiable.fun_sum fun i _ => hd i
    simp only [Finset.sum_range_succ]
    rw [dy_add hs (hd N), ih]

theorem sq_sum_le {a b s : ℕ → ℝ} (h : ∀ i, a i ^ 2 + b i ^ 2 ≤ s i ^ 2) (hs : ∀ i, 0 ≤ s i)
    (N : ℕ) : (∑ i ∈ Finset.range N, a i) ^ 2 + (∑ i ∈ Finset.range N, b i) ^ 2 ≤
      (∑ i ∈ Finset.range N, s i) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    set A := ∑ i ∈ Finset.range N, a i
    set B := ∑ i ∈ Finset.range N, b i
    set S := ∑ i ∈ Finset.range N, s i
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hs i
    have hcs : (A * a N + B * b N) ^ 2 ≤ (S * s N) ^ 2 := by
      calc (A * a N + B * b N) ^ 2 ≤ (A ^ 2 + B ^ 2) * (a N ^ 2 + b N ^ 2) := by
            nlinarith [sq_nonneg (A * b N - B * a N)]
        _ ≤ S ^ 2 * s N ^ 2 := mul_le_mul ih (h N) (by positivity) (by positivity)
        _ = (S * s N) ^ 2 := by ring
    have h2 : A * a N + B * b N ≤ S * s N :=
      (abs_le.mp (abs_le_of_sq_le_sq hcs (mul_nonneg hS (hs N)))).2
    nlinarith [h N, h2]

/-! ### One term of the sum -/

theorem remR_split (φ q q₁ q₂ u g₁ g₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    remR₁ φ q q₁ q₂ p = remR₁ φ (fun p => q p - u p) (fun p => q₁ p - g₁ p)
        (fun p => q₂ p - g₂ p) p + remR₁ φ u g₁ g₂ p ∧
    remR₂ φ q q₁ q₂ p = remR₂ φ (fun p => q p - u p) (fun p => q₁ p - g₁ p)
        (fun p => q₂ p - g₂ p) p + remR₂ φ u g₁ g₂ p := by
  constructor <;> simp only [remR₁, remR₂] <;> ring

/-- One term of the sum: `⟨TD²(φ ψₙ), Φ⟩ = ⟨TD²ψ, ρ̌ₙ ⋆ (φ Φ)⟩ + ∫ ℛ_φ[ψₙ - ψ]·Φ + ∫ ℛ_φ[ψ]·Φ`. -/
theorem single_term (hΩ : IsOpen Ω) {ψ g₁ g₂ φ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω) (hφ : IsTestFn Ω φ)
    (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) (n : ℕ) :
    TD2Pairing Ω (fun p => φ p * molU Ω ψ n p) Φ₁ Φ₂ =
      TD2Pairing Ω ψ (convG n (fun p => φ p * Φ₁ p)) (convG n (fun p => φ p * Φ₂ p)) +
      (∫ p in Ω, (remR₁ φ (fun p => molU Ω ψ n p - ψ p) (fun p => dx (molU Ω ψ n) p - g₁ p)
          (fun p => dy (molU Ω ψ n) p - g₂ p) p * Φ₁ p +
        remR₂ φ (fun p => molU Ω ψ n p - ψ p) (fun p => dx (molU Ω ψ n) p - g₁ p)
          (fun p => dy (molU Ω ψ n) p - g₂ p) p * Φ₂ p)) +
      ∫ p in Ω, (remR₁ φ ψ g₁ g₂ p * Φ₁ p + remR₂ φ ψ g₁ g₂ p * Φ₂ p) := by
  have hq := contDiff_molU hΩ.measurableSet hψ n
  have iq : IntegrableOn (molU Ω ψ n) Ω := (integrable_molU hΩ hψ n).integrableOn
  obtain ⟨ix, iy⟩ := integrable_dx_molU hΩ hψ n
  have pr := product_rule iq ix.integrableOn iy.integrableOn (hasWeakGrad_smooth hq) hφ h1 h2
  rw [pr, TD2Pairing_molU hΩ hψ (isTestFn_mul hφ h1) (isTestFn_mul hφ h2) n]
  rw [add_assoc]
  congr 1
  -- split the remainder
  set Dd : ℝ × ℝ → ℝ := fun p =>
    remR₁ φ (fun p => molU Ω ψ n p - ψ p) (fun p => dx (molU Ω ψ n) p - g₁ p)
      (fun p => dy (molU Ω ψ n) p - g₂ p) p * Φ₁ p +
    remR₂ φ (fun p => molU Ω ψ n p - ψ p) (fun p => dx (molU Ω ψ n) p - g₁ p)
      (fun p => dy (molU Ω ψ n) p - g₂ p) p * Φ₂ p with hDd
  set Bb : ℝ × ℝ → ℝ := fun p => remR₁ φ ψ g₁ g₂ p * Φ₁ p + remR₂ φ ψ g₁ g₂ p * Φ₂ p with hBb
  have tUa := isTestFn_prodUa hφ h1 h2
  have tUb := isTestFn_prodUb hφ h1 h2
  have tTc := isTestFn_prodTc hφ h1 h2
  have iB : IntegrableOn Bb Ω := by
    have : Bb = fun p => g₂ p * prodUa φ Φ₁ Φ₂ p + g₁ p * prodUb φ Φ₁ Φ₂ p +
        ψ p * prodTc φ Φ₁ Φ₂ p := funext fun p => remR_dot φ ψ g₁ g₂ Φ₁ Φ₂ p
    rw [this]
    exact ((tf_integrableOn_mul tUa h₂).add (tf_integrableOn_mul tUb h₁)).add
      (tf_integrableOn_mul tTc hψ)
  have iA : IntegrableOn (fun p => remR₁ φ (fun p => molU Ω ψ n p) (fun p => dx (molU Ω ψ n) p)
      (fun p => dy (molU Ω ψ n) p) p * Φ₁ p + remR₂ φ (fun p => molU Ω ψ n p)
      (fun p => dx (molU Ω ψ n) p) (fun p => dy (molU Ω ψ n) p) p * Φ₂ p) Ω := by
    have : (fun p => remR₁ φ (fun p => molU Ω ψ n p) (fun p => dx (molU Ω ψ n) p)
        (fun p => dy (molU Ω ψ n) p) p * Φ₁ p + remR₂ φ (fun p => molU Ω ψ n p)
        (fun p => dx (molU Ω ψ n) p) (fun p => dy (molU Ω ψ n) p) p * Φ₂ p) =
        fun p => dy (molU Ω ψ n) p * prodUa φ Φ₁ Φ₂ p + dx (molU Ω ψ n) p * prodUb φ Φ₁ Φ₂ p +
          molU Ω ψ n p * prodTc φ Φ₁ Φ₂ p :=
      funext fun p => remR_dot φ _ _ _ Φ₁ Φ₂ p
    rw [this]
    exact ((tf_integrableOn_mul tUa iy.integrableOn).add
      (tf_integrableOn_mul tUb ix.integrableOn)).add (tf_integrableOn_mul tTc iq)
  have hAD : ∀ p, remR₁ φ (fun p => molU Ω ψ n p) (fun p => dx (molU Ω ψ n) p)
      (fun p => dy (molU Ω ψ n) p) p * Φ₁ p + remR₂ φ (fun p => molU Ω ψ n p)
      (fun p => dx (molU Ω ψ n) p) (fun p => dy (molU Ω ψ n) p) p * Φ₂ p = Dd p + Bb p :=
    fun p => by
      obtain ⟨e1, e2⟩ := remR_split φ (fun p => molU Ω ψ n p) (fun p => dx (molU Ω ψ n) p)
        (fun p => dy (molU Ω ψ n) p) ψ g₁ g₂ p
      simp only [hDd, hBb]
      rw [e1, e2]
      ring
  have iD : IntegrableOn Dd Ω := by
    refine (iA.sub iB).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply]
    rw [hAD p]; ring
  exact (integral_congr_ae (ae_of_all _ hAD)).trans (integral_add iD iB)

/-! ### The remainders -/

theorem integrable_remDot {q q₁ q₂ φ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hq : IntegrableOn q Ω)
    (hq₁ : IntegrableOn q₁ Ω) (hq₂ : IntegrableOn q₂ Ω) (hφ : IsTestFn Ω φ)
    (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    IntegrableOn (fun p => remR₁ φ q q₁ q₂ p * Φ₁ p + remR₂ φ q q₁ q₂ p * Φ₂ p) Ω := by
  have tUa := isTestFn_prodUa hφ h1 h2
  have tUb := isTestFn_prodUb hφ h1 h2
  have tTc := isTestFn_prodTc hφ h1 h2
  have : (fun p => remR₁ φ q q₁ q₂ p * Φ₁ p + remR₂ φ q q₁ q₂ p * Φ₂ p) =
      fun p => q₂ p * prodUa φ Φ₁ Φ₂ p + q₁ p * prodUb φ Φ₁ Φ₂ p +
        q p * prodTc φ Φ₁ Φ₂ p := funext fun p => remR_dot φ q q₁ q₂ Φ₁ Φ₂ p
  rw [this]
  exact ((tf_integrableOn_mul tUa hq₂).add (tf_integrableOn_mul tUb hq₁)).add
    (tf_integrableOn_mul tTc hq)

theorem integrable_remR₁ {q q₁ q₂ φ : ℝ × ℝ → ℝ} (hq : IntegrableOn q Ω)
    (hq₁ : IntegrableOn q₁ Ω) (hq₂ : IntegrableOn q₂ Ω) (hφ : IsTestFn Ω φ) :
    IntegrableOn (remR₁ φ q q₁ q₂) Ω := by
  have := ((tf_integrableOn_mul (isTestFn_const_mul (isTestFn_dx hφ) 2) hq₂).add
    (tf_integrableOn_mul (isTestFn_const_mul (isTestFn_dy hφ) 2) hq₁)).add
    (tf_integrableOn_mul (isTestFn_const_mul (isTestFn_dx (isTestFn_dy hφ)) 2) hq)
  refine this.congr (ae_of_all _ fun p => ?_)
  simp only [remR₁, Pi.add_apply]
  ring

theorem integrable_remR₂ {q q₁ q₂ φ : ℝ × ℝ → ℝ} (hq : IntegrableOn q Ω)
    (hq₁ : IntegrableOn q₁ Ω) (hq₂ : IntegrableOn q₂ Ω) (hφ : IsTestFn Ω φ) :
    IntegrableOn (remR₂ φ q q₁ q₂) Ω := by
  have := ((tf_integrableOn_mul (isTestFn_const_mul (isTestFn_dx hφ) 2) hq₁).add
    (tf_integrableOn_mul (isTestFn_const_mul (isTestFn_dy hφ) (-2)) hq₂)).add
    (tf_integrableOn_mul (isTestFn_sub (isTestFn_dx (isTestFn_dx hφ))
      (isTestFn_dy (isTestFn_dy hφ))) hq)
  refine this.congr (ae_of_all _ fun p => ?_)
  simp only [remR₂, Pi.add_apply]
  ring

/-- Where the cutoffs are `1`, the derivatives of `φᵢ` sum to zero: `Σ_{i<N} ℛ_{φᵢ}[ψ] = 0`. -/
theorem sum_remR_eq_zero (E : Exh Ω) {N : ℕ} {W : Set (ℝ × ℝ)} (hWo : IsOpen W)
    (hW : ∀ n ≥ N, ∀ x ∈ W, E.χ n x = 1) {p : ℝ × ℝ} (hp : p ∈ W) (q q₁ q₂ : ℝ × ℝ → ℝ) :
    ∑ i ∈ Finset.range N, remR₁ (E.phi i) q q₁ q₂ p = 0 ∧
    ∑ i ∈ Finset.range N, remR₂ (E.phi i) q q₁ q₂ p = 0 := by
  have hd : ∀ i, Differentiable ℝ (E.phi i) := fun i => tf_differentiable (E.isTestFn_phi i)
  have hdy : ∀ i, Differentiable ℝ (dy (E.phi i)) := fun i =>
    tf_differentiable (isTestFn_dy (E.isTestFn_phi i))
  have hdx : ∀ i, Differentiable ℝ (dx (E.phi i)) := fun i =>
    tf_differentiable (isTestFn_dx (E.isTestFn_phi i))
  have hsum : (fun p => ∑ i ∈ Finset.range N, E.phi i p) = E.χ N := funext (E.sum_phi N)
  have hloc : ∀ x ∈ W, E.χ N =ᶠ[nhds x] fun _ => (1 : ℝ) := fun x hx =>
    Filter.mem_of_superset (hWo.mem_nhds hx) fun y hy => hW N le_rfl y hy
  have z1 : ∑ i ∈ Finset.range N, dx (E.phi i) p = 0 := by
    rw [← congrFun (dx_finsum hd N) p, hsum]; exact dx_eq_zero_of_eventuallyEq (hloc p hp)
  have z2 : ∑ i ∈ Finset.range N, dy (E.phi i) p = 0 := by
    rw [← congrFun (dy_finsum hd N) p, hsum]; exact dy_eq_zero_of_eventuallyEq (hloc p hp)
  have dyχ : ∀ x ∈ W, dy (E.χ N) x = 0 := fun x hx => dy_eq_zero_of_eventuallyEq (hloc x hx)
  have dxχ : ∀ x ∈ W, dx (E.χ N) x = 0 := fun x hx => dx_eq_zero_of_eventuallyEq (hloc x hx)
  have hlocy : dy (E.χ N) =ᶠ[nhds p] fun _ => (0 : ℝ) :=
    Filter.mem_of_superset (hWo.mem_nhds hp) fun y hy => dyχ y hy
  have hlocx : dx (E.χ N) =ᶠ[nhds p] fun _ => (0 : ℝ) :=
    Filter.mem_of_superset (hWo.mem_nhds hp) fun y hy => dxχ y hy
  have z3 : ∑ i ∈ Finset.range N, dx (dy (E.phi i)) p = 0 := by
    rw [← congrFun (dx_finsum hdy N) p, ← dy_finsum hd N, hsum]
    exact dx_eq_zero_of_eventuallyEq hlocy
  have z4 : ∑ i ∈ Finset.range N, dx (dx (E.phi i)) p = 0 := by
    rw [← congrFun (dx_finsum hdx N) p, ← dx_finsum hd N, hsum]
    exact dx_eq_zero_of_eventuallyEq hlocx
  have z5 : ∑ i ∈ Finset.range N, dy (dy (E.phi i)) p = 0 := by
    rw [← congrFun (dy_finsum hdy N) p, ← dy_finsum hd N, hsum]
    exact dy_eq_zero_of_eventuallyEq hlocy
  constructor
  · simp only [remR₁, ← Finset.sum_add_distrib, ← Finset.mul_sum] at *
    simp only [mul_assoc, ← Finset.sum_mul, Finset.sum_add_distrib]
    simp [mul_comm, ← Finset.sum_mul, ← Finset.mul_sum, z1, z2, z3]
  · simp only [remR₂, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [mul_comm, ← Finset.sum_mul, ← Finset.mul_sum, z1, z2, z4, z5, Finset.sum_sub_distrib]

/-! ### The energy bound -/

/-- **The dual form of `eq:dense_recovery_upper`.** Let `φᵢ = χ_{i+1} - χᵢ`, and suppose that for
each `i` the mollification index `nᵢ` is so large that
* the `1/(nᵢ+1)`-neighbourhood of `supp φᵢ` lies in `Ω`,
* `ρ̌_{nᵢ} ⋆ φᵢ ≤ φᵢ + εᵢ` (the paper's choice (3), line 1465),
* `‖ℛ_{φᵢ}[ψ_{nᵢ} - ψ]‖_{L¹(Ω)} ≤ εᵢ` (choice (2), line 1462),
with `Σ_{i<N} εᵢ ≤ η`. If `χₙ = 1` on an open `W ⊇ supp Φ` for `n ≥ N`, then for every test field
`Φ` with `|Φ| ≤ 1`,
`⟨TD²(Σ_{i<N} φᵢ ψ_{nᵢ}), Φ⟩ ≤ (1 + η) |TD²ψ|(Ω) + η`. -/
theorem pairing_bound_partial (hΩ : IsOpen Ω) (E : Exh Ω) {ψ g₁ g₂ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ Ω) (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω)
    {μ : VectorMeasure (ℝ × ℝ) Plane} (hμ : RepresentsTD2 Ω ψ μ)
    (nn : ℕ → ℕ) (ε : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hgood : ∀ i, ∀ x ∈ tsupport (E.phi i), closedBall x (1 / ((nn i : ℝ) + 1)) ⊆ Ω)
    (hε : ∀ N, ∑ i ∈ Finset.range N, ε i ≤ η)
    (hmol : ∀ i t, convG (nn i) (E.phi i) t ≤ E.phi i t + ε i)
    (hR : ∀ i, ∫ p in Ω, (|remR₁ (E.phi i) (fun p => molU Ω ψ (nn i) p - ψ p)
        (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) p| +
        |remR₂ (E.phi i) (fun p => molU Ω ψ (nn i) p - ψ p)
          (fun p => dx (molU Ω ψ (nn i)) p - g₁ p)
          (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) p|) ≤ ε i)
    {N : ℕ} {W : Set (ℝ × ℝ)} (hWo : IsOpen W) (hW : ∀ n ≥ N, ∀ x ∈ W, E.χ n x = 1)
    {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂)
    (hs₁ : tsupport Φ₁ ⊆ W) (hs₂ : tsupport Φ₂ ⊆ W) (hΦ : ∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1) :
    TD2Pairing Ω (fun p => ∑ i ∈ Finset.range N, E.phi i p * molU Ω ψ (nn i) p) Φ₁ Φ₂ ≤
      (1 + η) * (μ.variation univ).toReal + η := by
  haveI : IsFiniteMeasure μ.variation := ⟨hμ.1⟩
  have hφ := E.isTestFn_phi
  have hψn : ∀ i, ContDiff ℝ ∞ (molU Ω ψ (nn i)) := fun i =>
    contDiff_molU hΩ.measurableSet hψ _
  set G₁ : ℕ → ℝ × ℝ → ℝ := fun i => convG (nn i) (fun p => E.phi i p * Φ₁ p) with hG₁
  set G₂ : ℕ → ℝ × ℝ → ℝ := fun i => convG (nn i) (fun p => E.phi i p * Φ₂ p) with hG₂
  have tG₁ : ∀ i, IsTestFn Ω (G₁ i) := fun i =>
    isTestFn_convG (isTestFn_mul (hφ i) h1) (fun x hx => hgood i x (tsupport_mul_subset_left hx))
  have tG₂ : ∀ i, IsTestFn Ω (G₂ i) := fun i =>
    isTestFn_convG (isTestFn_mul (hφ i) h2) (fun x hx => hgood i x (tsupport_mul_subset_left hx))
  have hΨ : ∀ i, IntegrableOn (fun p => E.phi i p * molU Ω ψ (nn i) p) Ω := fun i =>
    (((hφ i).1.continuous.mul (hψn i).continuous).integrable_of_hasCompactSupport
      (hφ i).2.1.mul_right).integrableOn
  rw [TD2Pairing_finsum_fun hΨ h1 h2 N]
  rw [Finset.sum_congr rfl fun i _ => single_term hΩ hψ h₁ h₂ (hφ i) h1 h2 (nn i)]
  simp only [Finset.sum_add_distrib]
  rw [← TD2Pairing_finsum hψ tG₁ tG₂ N]
  -- the terms with `ψ`
  have iB : ∀ i, IntegrableOn (fun p => remR₁ (E.phi i) ψ g₁ g₂ p * Φ₁ p +
      remR₂ (E.phi i) ψ g₁ g₂ p * Φ₂ p) Ω := fun i => integrable_remDot hψ h₁ h₂ (hφ i) h1 h2
  have hB : ∑ i ∈ Finset.range N, ∫ p in Ω, (remR₁ (E.phi i) ψ g₁ g₂ p * Φ₁ p +
      remR₂ (E.phi i) ψ g₁ g₂ p * Φ₂ p) = 0 := by
    rw [← integral_finset_sum _ fun i _ => iB i]
    refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    simp only [Pi.zero_apply]
    by_cases hp : p ∈ W
    · obtain ⟨z1, z2⟩ := sum_remR_eq_zero E hWo hW hp ψ g₁ g₂
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, z1, z2]
      ring
    · have a1 : Φ₁ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hs₁ h))
      have a2 : Φ₂ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hs₂ h))
      simp [a1, a2]
  -- the remainders
  have hD : ∑ i ∈ Finset.range N, (∫ p in Ω,
      (remR₁ (E.phi i) (fun p => molU Ω ψ (nn i) p - ψ p)
        (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) p *
        Φ₁ p + remR₂ (E.phi i) (fun p => molU Ω ψ (nn i) p - ψ p)
        (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) p *
        Φ₂ p)) ≤ η := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hε N)
    have iq : IntegrableOn (fun p => molU Ω ψ (nn i) p - ψ p) Ω :=
      (integrable_molU hΩ hψ (nn i)).integrableOn.sub hψ
    obtain ⟨ix, iy⟩ := integrable_dx_molU hΩ hψ (nn i)
    have ix' : IntegrableOn (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) Ω := ix.integrableOn.sub h₁
    have iy' : IntegrableOn (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) Ω := iy.integrableOn.sub h₂
    refine le_trans (integral_mono (integrable_remDot iq ix' iy' (hφ i) h1 h2)
      ((integrable_remR₁ iq ix' iy' (hφ i)).abs.add (integrable_remR₂ iq ix' iy' (hφ i)).abs)
      fun p => ?_) (hR i)
    simp only [Pi.add_apply]
    have a1 : |Φ₁ p| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [hΦ p, sq_nonneg (Φ₂ p)])
    have a2 : |Φ₂ p| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [hΦ p, sq_nonneg (Φ₁ p)])
    set r₁ := remR₁ (E.phi i) (fun p => molU Ω ψ (nn i) p - ψ p)
      (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) p
    set r₂ := remR₂ (E.phi i) (fun p => molU Ω ψ (nn i) p - ψ p)
      (fun p => dx (molU Ω ψ (nn i)) p - g₁ p) (fun p => dy (molU Ω ψ (nn i)) p - g₂ p) p
    have b1 : r₁ * Φ₁ p ≤ |r₁| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) a1)
    have b2 : r₂ * Φ₂ p ≤ |r₂| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) a2)
    linarith
  -- the main term
  have tS₁ := isTestFn_finsum tG₁ N
  have tS₂ := isTestFn_finsum tG₂ N
  have hmain : TD2Pairing Ω ψ (fun p => ∑ i ∈ Finset.range N, G₁ i p)
      (fun p => ∑ i ∈ Finset.range N, G₂ i p) ≤ (1 + η) * (μ.variation univ).toReal := by
    rw [hμ.2.2 _ _ tS₁ tS₂]
    refine (le_abs_self _).trans (abs_measurePairing_le μ tS₁.1.continuous tS₁.2.1
      tS₂.1.continuous tS₂.2.1 (C := 1 + η) (fun t => ?_) (by linarith))
    have hs : ∀ i, 0 ≤ convG (nn i) (E.phi i) t := fun i => convG_nonneg (E.phi_nonneg i) t
    have hle := sq_sum_le (a := fun i => G₁ i t) (b := fun i => G₂ i t)
      (s := fun i => convG (nn i) (E.phi i) t) (fun i => ?_) hs N
    · refine hle.trans ?_
      have hsum : ∑ i ∈ Finset.range N, convG (nn i) (E.phi i) t ≤ 1 + η := by
        calc ∑ i ∈ Finset.range N, convG (nn i) (E.phi i) t
            ≤ ∑ i ∈ Finset.range N, (E.phi i t + ε i) := Finset.sum_le_sum fun i _ => hmol i t
          _ = E.χ N t + ∑ i ∈ Finset.range N, ε i := by rw [Finset.sum_add_distrib, E.sum_phi]
          _ ≤ 1 + η := add_le_add (E.le_one N t) (hε N)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hs i) hsum 2
    · exact convG_sq_le ((isTestFn_mul (hφ i) h1).1.continuous)
        ((isTestFn_mul (hφ i) h2).1.continuous) (hφ i).1.continuous
        (fun p => by nlinarith [hΦ p, sq_nonneg (E.phi i p)]) (E.phi_nonneg i) t
  linarith

end Relaxed

end CrowdCollision
