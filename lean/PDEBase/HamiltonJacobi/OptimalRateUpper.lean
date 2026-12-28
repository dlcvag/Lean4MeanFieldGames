/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateAction
import PDEBase.HamiltonJacobi.OptimalRateLegendre

/-!
# The pointwise upper bound of Lemma 6.20

The estimate behind Lemma 6.20 and Corollary 6.21 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter-convextorus.tex`, lines 1100–1167), stated without reference to
the effective solution `u`.

* `integral_lagrangian_backwardCharacteristic`: the action of a backward characteristic on
  `[a, 0]` is `⟪p, ξ 0 - ξ a⟫ + v (ξ 0) - v (ξ a) + a H̄(p)`.
* `upper_pointwise`: if `w` is a subsolution of the oscillating equation with spatial Lipschitz
  constant `Λ` and initial value the `K`-Lipschitz `u₀`, and `ξ` is a backward characteristic at
  `p` (`‖p‖ ≤ K`) with the rate `C / |s|`, then
  `w (t, x) ≤ u₀ (x - t D H̄(p)) + t (⟪p, D H̄(p)⟫ - H̄(p)) + upperConst ... * ε`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral AnalysisBase.Domains
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev EU (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Action of a backward characteristic**: for a backward characteristic `ξ` of a cell solution
`v` at `p` and `a < 0`,
`∫_a^0 L(ξ, ξ') = ⟪p, ξ 0 - ξ a⟫ + v (ξ 0) - v (ξ a) + a c`. -/
theorem integral_lagrangian_backwardCharacteristic {n : ℕ} {H : EU n → EU n → ℝ}
    {p : EU n} {c : ℝ} {v : EU n → ℝ} {x : EU n} {ξ : ℝ → EU n}
    (hξ : IsBackwardCharacteristic H p c v x ξ) {a : ℝ} (ha : a < 0) :
    ∫ τ in a..0, lagrangianOfHamiltonian H (ξ τ) (deriv ξ τ) =
      ⟪p, ξ 0 - ξ a⟫ + v (ξ 0) - v (ξ a) + a * c := by
  obtain ⟨-, -, -, h⟩ := hξ
  obtain ⟨hi, he⟩ := h 0 a ha le_rfl
  rw [intervalIntegral.integral_add hi (by simp)] at he
  simp only [intervalIntegral.integral_const, smul_eq_mul] at he
  rw [inner_sub_right]
  linarith

/-- The constant of `upper_pointwise`. -/
def upperConst (n : ℕ) (K C M Λ : ℝ) : ℝ :=
  Λ * (Real.sqrt n / 2) + K * (Real.sqrt n / 2 + 2 * C) + M

lemma upperConst_nonneg {n : ℕ} {K C M Λ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) : 0 ≤ upperConst n K C M Λ := by
  unfold upperConst
  have := Real.sqrt_nonneg (n : ℝ)
  positivity

/-- Periodicity of the Lagrangian in the first variable. -/
lemma lagrangianOfHamiltonian_add_lattice {n : ℕ} {H : EU n → EU n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (k : Fin n → ℤ) (y w : EU n) :
    lagrangianOfHamiltonian H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) w =
      lagrangianOfHamiltonian H y w := by
  unfold lagrangianOfHamiltonian
  have : (fun q => (H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) q : EReal)) =
      fun q => (H y q : EReal) := by
    funext q; rw [hH.periodic]
  rw [this]

/-- Rounding: for `z` there is a lattice vector within `√n / 2`. -/
lemma exists_lattice_near {n : ℕ} (z : EU n) :
    ∃ k : Fin n → ℤ, ‖z - WithLp.toLp 2 (fun i => (k i : ℝ))‖ ≤ Real.sqrt n / 2 := by
  refine ⟨fun i => round (z i), ?_⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h : ∀ i, ‖(z - WithLp.toLp 2 (fun i => ((round (z i) : ℤ) : ℝ))) i‖ ^ 2 ≤ 1 / 4 := by
    intro i
    have := abs_sub_round (z i)
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    have h0 : 0 ≤ |z i - round (z i)| := abs_nonneg _
    nlinarith
  calc ∑ i, ‖(z - WithLp.toLp 2 (fun i => ((round (z i) : ℤ) : ℝ))) i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = (Real.sqrt n / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      simp; ring

/-- **Lemma 6.20, pointwise form** (Tran, `chapter-convextorus.tex`, lines 1100–1167). Let `H` be
periodic, coercive and Tonelli, `ε > 0`, and `w` a subsolution of the oscillating equation, bounded
and Lipschitz on strips, with `Λ`-Lipschitz slices and initial value the `K`-Lipschitz `u₀`. Let
`ξ` be a backward characteristic at `p`, `‖p‖ ≤ K`, of a function `v` of oscillation at most `M`,
with `‖s⁻¹ (ξ s - ξ 0) - g‖ ≤ C / |s|` for `s < 0`. Then for `t > 0`,
`w (t, x) ≤ u₀ (x - t g) + t (⟪p, g⟫ - c) + upperConst n K C M Λ * ε`. -/
theorem upper_pointwise {n : ℕ} {θ : ℝ} {H : EU n → EU n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {ε : ℝ} (hε : 0 < ε) {w : ℝ × EU n → ℝ}
    (hsub : IsViscositySubsolution (Set.Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (EU n)).symm ℓ)) w)
    (hw : IsBoundedLipschitzOnStrips w) {u₀ : EU n → ℝ} {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    (hinit : ∀ x, w (0, x) = u₀ x) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ t : ℝ, 0 ≤ t → ∀ x y, |w (t, x) - w (t, y)| ≤ Λ * ‖x - y‖)
    {p g : EU n} (hp : ‖p‖ ≤ K) {c : ℝ} {v : EU n → ℝ} {M : ℝ}
    (hosc : ∀ y z, |v y - v z| ≤ M) {x₀ : EU n} {ξ : ℝ → EU n}
    (hξ : IsBackwardCharacteristic H p c v x₀ ξ) {C : ℝ}
    (hrate : ∀ s : ℝ, s < 0 → ‖s⁻¹ • (ξ s - ξ 0) - g‖ ≤ C / (-s)) :
    ∀ t : ℝ, 0 < t → ∀ x : EU n,
      w (t, x) ≤ u₀ (x - t • g) + t * (⟪p, g⟫ - c) + upperConst n K C M Λ * ε := by
  intro t ht x
  set a : ℝ := -t / ε with ha_def
  have ha : a < 0 := by rw [ha_def]; exact div_neg_of_neg_of_pos (by linarith) hε
  have hta : t / ε + a = 0 := by rw [ha_def]; ring
  obtain ⟨k, hk⟩ := exists_lattice_near (ε⁻¹ • x - ξ 0)
  set kv : EU n := WithLp.toLp 2 (fun i => (k i : ℝ)) with hkv
  set γ : ℝ → EU n := fun s => ε • (ξ (s / ε + a) + kv) with hγdef
  have hεne : ε ≠ 0 := hε.ne'
  -- regularity of `γ`
  have hφ : MapsTo (fun s : ℝ => s / ε + a) (Icc 0 t) (Iic 0) := by
    intro s hs
    have : s / ε ≤ t / ε := div_le_div_of_nonneg_right hs.2 hε.le
    simp only [mem_Iic]; linarith
  have hγ : ContDiffOn ℝ 1 γ (Icc 0 t) := by
    have h1 : ContDiffOn ℝ 1 (fun s : ℝ => ξ (s / ε + a)) (Icc 0 t) :=
      hξ.1.comp ((contDiff_id.div_const ε).add contDiff_const).contDiffOn hφ
    exact (h1.add contDiffOn_const).const_smul ε
  have hact := action_inequality_cauchy hH hT hε hsub hw (le_refl 0) ht.le hγ
  -- the integral
  have hderiv : ∀ s ∈ Ioo 0 t, derivWithin γ (Icc 0 t) s = deriv ξ (s / ε + a) := by
    intro s hs
    have hneg : s / ε + a < 0 := by
      have : s / ε < t / ε := div_lt_div_of_pos_right hs.2 hε
      linarith
    have hdξ : HasDerivAt ξ (deriv ξ (s / ε + a)) (s / ε + a) := by
      have : DifferentiableAt ℝ ξ (s / ε + a) :=
        (hξ.1.differentiableOn (by norm_num)).differentiableAt (Iic_mem_nhds hneg)
      exact this.hasDerivAt
    have hdφ : HasDerivAt (fun s : ℝ => s / ε + a) (1 / ε) s := by
      simpa using ((hasDerivAt_id s).div_const ε).add_const a
    have h2 := ((hdξ.scomp s hdφ).add_const kv).const_smul ε
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    have h3 : deriv γ s = ε • ((1 / ε) • deriv ξ (s / ε + a)) := h2.deriv
    rw [h3, smul_smul, mul_one_div_cancel hεne, one_smul]
  have hint : ∫ s in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • γ s)
        (derivWithin γ (Icc 0 t) s) =
      ε * ∫ τ in a..0, lagrangianOfHamiltonian H (ξ τ) (deriv ξ τ) := by
    have hcongr : ∫ s in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • γ s)
        (derivWithin γ (Icc 0 t) s) =
        ∫ s in (0 : ℝ)..t, (fun τ => lagrangianOfHamiltonian H (ξ τ) (deriv ξ τ))
          (s / ε + a) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume t] with s hst hs
      rw [uIoc_of_le ht.le] at hs
      have hs' : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
      simp only [hγdef]
      rw [hderiv s hs', smul_smul, inv_mul_cancel₀ hεne, one_smul,
        lagrangianOfHamiltonian_add_lattice hH k]
    rw [hcongr, intervalIntegral.integral_comp_div_add
      (fun τ => lagrangianOfHamiltonian H (ξ τ) (deriv ξ τ)) hεne a, smul_eq_mul, zero_div,
          zero_add,
      hta]
  have hcal := integral_lagrangian_backwardCharacteristic hξ ha
  have hγt : γ t = ε • (ξ 0 + kv) := by simp only [hγdef, hta]
  have hγ0 : γ 0 = ε • (ξ a + kv) := by simp only [hγdef, zero_div, zero_add]
  rw [hint, hcal, hγt, hγ0, hinit] at hact
  set D : ℝ := Real.sqrt n / 2 with hD
  set x' : EU n := ε • (ξ 0 + kv) with hx'
  set y1 : EU n := ε • (ξ a + kv) with hy1
  set e : EU n := y1 - x' + t • g with he
  have hεa : ε * a = -t := by rw [ha_def]; field_simp
  have hF1 : ‖x - x'‖ ≤ ε * D := by
    have : x - x' = ε • (ε⁻¹ • x - ξ 0 - kv) := by
      simp only [hx', smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hεne, one_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hk hε.le
  have ht' : t = -(ε * a) := by linarith
  have hF2 : ‖e‖ ≤ ε * C := by
    have h1 : e = ε • (ξ a - ξ 0 - a • g) := by
      simp only [he, hy1, hx']
      rw [ht']
      module
    have h2 : (-a) • (-(a⁻¹ • (ξ a - ξ 0) - g)) = (a * a⁻¹) • (ξ a - ξ 0) - a • g := by
      module
    rw [mul_inv_cancel₀ ha.ne, one_smul] at h2
    have h3 : ‖ξ a - ξ 0 - a • g‖ ≤ C := by
      rw [← h2, norm_smul, norm_neg, norm_neg, Real.norm_eq_abs, abs_of_neg ha]
      calc -a * ‖a⁻¹ • (ξ a - ξ 0) - g‖ ≤ -a * (C / -a) :=
            mul_le_mul_of_nonneg_left (hrate a ha) (neg_nonneg.mpr ha.le)
        _ = C := mul_div_cancel₀ C (neg_ne_zero.mpr ha.ne)
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left h3 hε.le
  have hC0 : 0 ≤ C := by
    have h := hrate (-1) (by norm_num)
    have := (norm_nonneg _).trans h
    simpa using this
  have hA : ε * ⟪p, ξ 0 - ξ a⟫ = t * ⟪p, g⟫ - ⟪p, e⟫ := by
    have hv : ε • (ξ 0 - ξ a) = t • g - e := by
      simp only [he, hy1, hx']
      rw [ht']
      module
    calc ε * ⟪p, ξ 0 - ξ a⟫ = ⟪p, ε • (ξ 0 - ξ a)⟫ := by rw [real_inner_smul_right]
      _ = t * ⟪p, g⟫ - ⟪p, e⟫ := by rw [hv, inner_sub_right, real_inner_smul_right]
  have hB : |⟪p, e⟫| ≤ K * (ε * C) :=
    (abs_real_inner_le_norm p e).trans
      (mul_le_mul hp hF2 (norm_nonneg _) (by positivity))
  have hV : ε * (v (ξ 0) - v (ξ a)) ≤ ε * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hosc _ _)) hε.le
  have hLip : u₀ y1 - u₀ (x - t • g) ≤ K * (ε * D + ε * C) := by
    have h1 : dist (u₀ y1) (u₀ (x - t • g)) ≤ K * dist y1 (x - t • g) := hu₀L.dist_le_mul _ _
    have h2 : y1 - (x - t • g) = (x' - x) + e := by simp only [he]; abel
    have h3 : dist y1 (x - t • g) ≤ ε * D + ε * C := by
      rw [dist_eq_norm, h2]
      calc ‖(x' - x) + e‖ ≤ ‖x' - x‖ + ‖e‖ := norm_add_le _ _
        _ ≤ ε * D + ε * C := by rw [norm_sub_rev]; exact add_le_add hF1 hF2
    rw [Real.dist_eq] at h1
    have := (le_abs_self _).trans h1
    have h4 := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
    linarith
  have hW : w (t, x) - w (t, x') ≤ Λ * (ε * D) :=
    ((le_abs_self _).trans (hΛ t ht.le x x')).trans
      (mul_le_mul_of_nonneg_left hF1 hΛ0)
  have hcalc : ε * (⟪p, ξ 0 - ξ a⟫ + v (ξ 0) - v (ξ a) + a * c) =
      ε * ⟪p, ξ 0 - ξ a⟫ + ε * (v (ξ 0) - v (ξ a)) - t * c := by
    have : ε * (a * c) = -(t * c) := by rw [← mul_assoc, hεa]; ring
    linarith [mul_add ε (⟪p, ξ 0 - ξ a⟫ + v (ξ 0) - v (ξ a)) (a * c)]
  have hact' : w (t, x') - u₀ y1 ≤ ε * (⟪p, ξ 0 - ξ a⟫ + v (ξ 0) - v (ξ a) + a * c) := by
    have := hact
    simp only [hx', hy1] at this ⊢
    exact this
  have hBl := (abs_le.mp hB).1
  unfold upperConst
  rw [← hD]
  nlinarith [hact', hcalc, hA, hV, hLip, hW, hBl]

end PDEBase.HamiltonJacobi
