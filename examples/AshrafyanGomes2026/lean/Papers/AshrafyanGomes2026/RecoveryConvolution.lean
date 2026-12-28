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

/-!
# Theorem 5.5, part (b): mollification and the pairing with `TD²`

The paper mollifies the zero extension `ψ̃` of `ψ` with the library's mollifier `ρₙ = mol n`
(`ψₙ = ψ̃ ⋆ ρₙ`, `molU`), and uses `TD²ψ_δ = ρ_δ * μ̃` near the support of `φᵢ`
(`eq:dense_local_convolution`, line 1425). Mathlib has no convolution of a vector measure with a
smooth kernel, so the identity is used in its dual form, which is all the proof needs:

`⟨TD²ψₙ, Φ⟩ = ⟨TD²ψ, ρ̌ₙ ⋆ Φ⟩`, with `ρ̌ₙ(w) = ρₙ(-w)`,

for every test field `Φ` (`TD2Pairing_molU`). Since `ρ̌ₙ ⋆ Φ` is again a test field once the
`1/(n+1)`-neighbourhood of `supp Φ` lies in `Ω`, the right side is the pairing of `μ = TD²ψ` with
a test field; this is `ρ_δ * μ̃` tested against `Φ`. The evenness of `ρ` is not used.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal Pointwise

variable {Ω : Set (ℝ × ℝ)}

/-! ### The reflected mollifier -/

/-- The reflected mollifier `ρ̌ₙ(w) = ρₙ(-w)`. -/
def kernR (n : ℕ) (w : ℝ × ℝ) : ℝ := mol n (-w)

theorem contDiff_kernR (n : ℕ) : ContDiff ℝ ∞ (kernR n) :=
  (mol_props.1 n).comp contDiff_neg

theorem kernR_nonneg (n : ℕ) (w : ℝ × ℝ) : 0 ≤ kernR n w := mol_props.2.2.2 n _

theorem norm_le_of_kernR_ne_zero {n : ℕ} {w : ℝ × ℝ} (hw : kernR n w ≠ 0) :
    ‖w‖ ≤ 1 / ((n : ℝ) + 1) := by
  have h1 : -w ∈ tsupport (mol n) := subset_tsupport _ (Function.mem_support.mpr hw)
  have h2 := mol_props.2.1 n h1
  rw [mem_closedBall, dist_zero_right, norm_neg] at h2
  exact h2

theorem hasCompactSupport_kernR (n : ℕ) : HasCompactSupport (kernR n) := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  refine closure_minimal (fun w hw => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  exact norm_le_of_kernR_ne_zero (Function.mem_support.mp hw)

theorem integrable_kernR (n : ℕ) : Integrable (kernR n) :=
  (contDiff_kernR n).continuous.integrable_of_hasCompactSupport (hasCompactSupport_kernR n)

theorem integral_kernR (n : ℕ) : ∫ w, kernR n w = 1 := by
  have := integral_neg_eq_self (mol n) (volume : Measure (ℝ × ℝ))
  simpa [kernR, mol_props.2.2.1 n] using this

/-! ### The dual mollification `ρ̌ₙ ⋆ F` -/

/-- The dual mollification `ρ̌ₙ ⋆ F`, `(ρ̌ₙ ⋆ F)(t) = ∫ ρₙ(z - t) F(z) dz`. -/
def convG (n : ℕ) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := kernR n ⋆[lsmul ℝ ℝ, volume] F

theorem convG_apply (n : ℕ) (F : ℝ × ℝ → ℝ) (t : ℝ × ℝ) :
    convG n F t = ∫ s, kernR n s * F (t - s) := conv_apply _ _ _

theorem integrable_kernR_mul {n : ℕ} {A : ℝ × ℝ → ℝ} (hA : Continuous A) (t : ℝ × ℝ) :
    Integrable (fun s => kernR n s * A (t - s)) := by
  refine ((contDiff_kernR n).continuous.mul (hA.comp (continuous_const.sub continuous_id)))
    |>.integrable_of_hasCompactSupport ?_
  exact (hasCompactSupport_kernR n).mul_right

theorem contDiff_convG {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : IsTestFn Ω F) : ContDiff ℝ ∞ (convG n F) :=
  hF.2.1.contDiff_convolution_right (lsmul ℝ ℝ) (contDiff_kernR n).continuous.locallyIntegrable
    hF.1

theorem hasCompactSupport_convG {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : IsTestFn Ω F) :
    HasCompactSupport (convG n F) :=
  HasCompactSupport.convolution (lsmul ℝ ℝ) (hasCompactSupport_kernR n) hF.2.1

theorem tsupport_convG_subset {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : IsTestFn Ω F)
    (hr : ∀ x ∈ tsupport F, closedBall x (1 / ((n : ℝ) + 1)) ⊆ Ω) :
    tsupport (convG n F) ⊆ Ω := by
  have hS : IsCompact (closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1)) + tsupport F) :=
    (isCompact_closedBall _ _).add hF.2.1
  have hsub : Function.support (convG n F) ⊆
      closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1)) + tsupport F := by
    refine (support_convolution_subset (lsmul ℝ ℝ) (μ := volume)).trans ?_
    refine add_subset_add (fun w hw => ?_) subset_closure
    rw [mem_closedBall, dist_zero_right]
    exact norm_le_of_kernR_ne_zero (Function.mem_support.mp hw)
  refine (closure_minimal hsub hS.isClosed).trans ?_
  rintro y ⟨a, ha, x, hx, rfl⟩
  apply hr x hx
  rw [mem_closedBall, dist_eq_norm]
  rw [mem_closedBall, dist_zero_right] at ha
  simpa using ha

theorem isTestFn_convG {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : IsTestFn Ω F)
    (hr : ∀ x ∈ tsupport F, closedBall x (1 / ((n : ℝ) + 1)) ⊆ Ω) :
    IsTestFn Ω (convG n F) :=
  ⟨contDiff_convG hF, hasCompactSupport_convG hF, tsupport_convG_subset hF hr⟩

theorem dx_convG {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : IsTestFn Ω F) :
    dx (convG n F) = convG n (dx F) :=
  dx_conv (contDiff_kernR n).continuous.locallyIntegrable hF.1 hF.2.1

theorem dy_convG {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : IsTestFn Ω F) :
    dy (convG n F) = convG n (dy F) :=
  dy_conv (contDiff_kernR n).continuous.locallyIntegrable hF.1 hF.2.1

theorem convG_lin {n : ℕ} {A B C : ℝ × ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) :
    convG n (fun p => 2 * A p + (B p - C p)) =
      fun t => 2 * convG n A t + (convG n B t - convG n C t) := by
  funext t
  simp only [convG_apply]
  have iA := integrable_kernR_mul (n := n) hA t
  have iB := integrable_kernR_mul (n := n) hB t
  have iC := integrable_kernR_mul (n := n) hC t
  have sBC : Integrable (fun s => kernR n s * B (t - s) - kernR n s * C (t - s)) := iB.sub iC
  calc ∫ s, kernR n s * (2 * A (t - s) + (B (t - s) - C (t - s)))
      = ∫ s, (2 * (kernR n s * A (t - s)) +
          (kernR n s * B (t - s) - kernR n s * C (t - s))) :=
        integral_congr_ae (ae_of_all _ fun s => by simp only; ring)
    _ = (∫ s, 2 * (kernR n s * A (t - s))) +
          ∫ s, (kernR n s * B (t - s) - kernR n s * C (t - s)) :=
        integral_add (iA.const_mul 2) sBC
    _ = _ := by rw [integral_const_mul, integral_sub iB iC]

/-- `K(ρ̌ₙ ⋆ Φ) = ρ̌ₙ ⋆ K(Φ)`. -/
theorem kern_convG {n : ℕ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    kern (convG n Φ₁) (convG n Φ₂) = convG n (kern Φ₁ Φ₂) := by
  have a1 : dx (dy (convG n Φ₁)) = convG n (dx (dy Φ₁)) := by
    rw [dy_convG h1, dx_convG (isTestFn_dy h1)]
  have a2 : dx (dx (convG n Φ₂)) = convG n (dx (dx Φ₂)) := by
    rw [dx_convG h2, dx_convG (isTestFn_dx h2)]
  have a3 : dy (dy (convG n Φ₂)) = convG n (dy (dy Φ₂)) := by
    rw [dy_convG h2, dy_convG (isTestFn_dy h2)]
  have c1 : Continuous (dx (dy Φ₁)) := (isTestFn_dx (isTestFn_dy h1)).1.continuous
  have c2 : Continuous (dx (dx Φ₂)) := (isTestFn_dx (isTestFn_dx h2)).1.continuous
  have c3 : Continuous (dy (dy Φ₂)) := (isTestFn_dy (isTestFn_dy h2)).1.continuous
  have := convG_lin (n := n) c1 c2 c3
  funext p
  simp only [kern]
  rw [a1, a2, a3]
  exact (congrFun this p).symm

/-! ### The dual identity -/

theorem integral_molU_mul {ψ H : ℝ × ℝ → ℝ} (hψ : Integrable ψ) (hHc : Continuous H)
    (hHk : HasCompactSupport H) (n : ℕ) :
    ∫ z, (ψ ⋆[lsmul ℝ ℝ, volume] mol n) z * H z = ∫ t, ψ t * convG n H t := by
  obtain ⟨C, hC⟩ := hHc.bounded_above_of_compact_support hHk
  have hmol : Integrable (mol n) :=
    (mol_props.1 n).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mol n)
  have hint0 := hψ.convolution_integrand (lsmul ℝ ℝ) hmol
  have hint : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ψ p.2 * mol n (p.1 - p.2) * H p.1)
      (volume.prod volume) := by
    have := hint0.bdd_mul (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1) (c := C)
      (hHc.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa using hC p.1)
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [lsmul_apply, smul_eq_mul]
    ring
  have step1 : ∀ z, (ψ ⋆[lsmul ℝ ℝ, volume] mol n) z * H z =
      ∫ s, ψ s * mol n (z - s) * H z := fun z => by
    rw [conv_apply, ← integral_mul_const]
  simp_rw [step1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only
  have : ∫ z, ψ s * mol n (z - s) * H z = ψ s * ∫ z, mol n (z - s) * H z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  rw [this, convG_apply]
  congr 1
  rw [← integral_sub_left_eq_self (fun z => mol n (z - s) * H z) volume s]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [kernR]
  congr 2
  ring_nf

/-- **The dual form of `TD²ψₙ = ρₙ * TD²ψ`** (`eq:dense_local_convolution`, line 1425):
`⟨TD²ψₙ, Φ⟩ = ⟨TD²ψ, ρ̌ₙ ⋆ Φ⟩`. -/
theorem TD2Pairing_molU (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    {Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) (n : ℕ) :
    TD2Pairing Ω (molU Ω ψ n) Φ₁ Φ₂ = TD2Pairing Ω ψ (convG n Φ₁) (convG n Φ₂) := by
  have hK := isTestFn_kern h1 h2
  have hψ' : Integrable (Ω.indicator ψ) := hψ.integrable_indicator hΩ.measurableSet
  rw [TD2Pairing_eq_kern, TD2Pairing_eq_kern,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx =>
      by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hK.2.2 h))])]
  unfold molU
  rw [integral_molU_mul hψ' hK.1.continuous hK.2.1, ← integral_indicator hΩ.measurableSet,
    ← kern_convG h1 h2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ω <;> simp [ht]

/-! ### Bounds for the dual mollification -/

theorem convG_nonneg {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : ∀ p, 0 ≤ F p) (t : ℝ × ℝ) :
    0 ≤ convG n F t := by
  rw [convG_apply]
  exact integral_nonneg fun s => mul_nonneg (kernR_nonneg n s) (hF _)

/-- A vector field dominated by `φ` has its dual mollification dominated by that of `φ`. -/
theorem convG_sq_le {n : ℕ} {F₁ F₂ φ : ℝ × ℝ → ℝ} (c₁ : Continuous F₁) (c₂ : Continuous F₂)
    (cφ : Continuous φ) (hφ : ∀ p, F₁ p ^ 2 + F₂ p ^ 2 ≤ φ p ^ 2) (hφ0 : ∀ p, 0 ≤ φ p)
    (t : ℝ × ℝ) : convG n F₁ t ^ 2 + convG n F₂ t ^ 2 ≤ convG n φ t ^ 2 := by
  set a := convG n F₁ t with ha
  set b := convG n F₂ t with hb
  have hφn : 0 ≤ convG n φ t := convG_nonneg hφ0 t
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · rw [hab]; positivity
  have hs : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity)
    (Ne.symm hab))
  set s := √(a ^ 2 + b ^ 2) with hsdef
  have hss : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  -- `s = ∫ ρ̌ (a F₁ + b F₂)/s ≤ ∫ ρ̌ φ`
  have key : s = ∫ r, kernR n r * ((a / s) * F₁ (t - r) + (b / s) * F₂ (t - r)) := by
    have e : ∫ r, kernR n r * ((a / s) * F₁ (t - r) + (b / s) * F₂ (t - r)) =
        (a / s) * a + (b / s) * b := by
      have i1 := integrable_kernR_mul (n := n) c₁ t
      have i2 := integrable_kernR_mul (n := n) c₂ t
      have : ∀ r, kernR n r * ((a / s) * F₁ (t - r) + (b / s) * F₂ (t - r)) =
          (a / s) * (kernR n r * F₁ (t - r)) + (b / s) * (kernR n r * F₂ (t - r)) :=
        fun r => by ring
      simp_rw [this]
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
        ← convG_apply, ← convG_apply]
    have hsne : s ≠ 0 := hs.ne'
    rw [e, show (a / s) * a + (b / s) * b = (a ^ 2 + b ^ 2) / s by ring, ← hss]
    field_simp
  have hle : s ≤ convG n φ t := by
    rw [key, convG_apply]
    have i1 := integrable_kernR_mul (n := n) c₁ t
    have i2 := integrable_kernR_mul (n := n) c₂ t
    have iS : Integrable (fun r => kernR n r * ((a / s) * F₁ (t - r) + (b / s) * F₂ (t - r))) :=
      ((i1.const_mul (a / s)).add (i2.const_mul (b / s))).congr
        (ae_of_all _ fun r => by simp only [Pi.add_apply]; ring)
    refine integral_mono iS (integrable_kernR_mul (n := n) cφ t) fun r => ?_
    simp only
    refine mul_le_mul_of_nonneg_left ?_ (kernR_nonneg n r)
    -- Cauchy–Schwarz for the unit vector `(a, b)/s`
    have h1 := hφ (t - r)
    have hu : (a / s) ^ 2 + (b / s) ^ 2 = 1 := by
      field_simp
      linarith [hss]
    have hcs : ((a / s) * F₁ (t - r) + (b / s) * F₂ (t - r)) ^ 2 ≤ φ (t - r) ^ 2 := by
      nlinarith [sq_nonneg ((a / s) * F₂ (t - r) - (b / s) * F₁ (t - r)), hu, h1]
    exact (abs_le.mp (abs_le_of_sq_le_sq hcs (hφ0 _))).2
  have : s ^ 2 ≤ convG n φ t ^ 2 := pow_le_pow_left₀ hs.le hle 2
  rw [hss] at this
  exact this

/-- `ρ̌ₙ ⋆ φ → φ` uniformly, for a compactly supported continuous `φ`. -/
theorem convG_sub_le {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ t, |convG n φ t - φ t| ≤ ε := by
  have huc : UniformContinuous φ := hc.uniformContinuous_of_tendsto_cocompact hk.is_zero_at_infty
  obtain ⟨δ, hδ, hφδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn t => ?_⟩
  have hr : 1 / ((n : ℝ) + 1) < δ := by
    refine lt_of_le_of_lt ?_ hN
    gcongr
  have e : convG n φ t - φ t = ∫ s, kernR n s * (φ (t - s) - φ t) := by
    have i1 := integrable_kernR_mul (n := n) hc t
    have i2 : Integrable (fun s => kernR n s * φ t) := (integrable_kernR n).mul_const _
    rw [convG_apply]
    simp only [mul_sub]
    rw [integral_sub i1 i2, integral_mul_const, integral_kernR, one_mul]
  rw [e]
  have i3 : Integrable (fun s => ε * kernR n s) := (integrable_kernR n).const_mul ε
  calc |∫ s, kernR n s * (φ (t - s) - φ t)| = ‖∫ s, kernR n s * (φ (t - s) - φ t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ s, ε * kernR n s := by
        refine norm_integral_le_of_norm_le i3 (ae_of_all _ fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernR_nonneg n s)]
        by_cases hs : kernR n s = 0
        · simp [hs]
        · have hs' := norm_le_of_kernR_ne_zero hs
          have : dist (t - s) t < δ := by
            rw [dist_eq_norm]; simpa using hs'.trans_lt hr
          have := hφδ this
          rw [Real.dist_eq] at this
          nlinarith [kernR_nonneg n s, abs_nonneg (φ (t - s) - φ t)]
    _ = ε := by rw [integral_const_mul, integral_kernR, mul_one]

end Relaxed

end CrowdCollision
