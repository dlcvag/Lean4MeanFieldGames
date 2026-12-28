/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.KernelBoundary

/-!
# The disk and its generator `q₀`

Facts for the proof of Proposition 4.2 of `main_lipschitz_final.tex`:

* every polynomial `α/2 (x² + y²) + βx + γy + δ` has `TD² = 0` in distributions (line 834);
* `W^{1,1}_0(Ω)` and `𝒦₀` are unchanged by a.e. equality on `Ω` and closed under scaling;
* on the Euclidean disk `B_R(c)`, `q₀ = (|x - c|² - R²)/2` is in `W^{1,1}_0`: the functions
  `q₀ χ((n+1) q₀)`, with `χ` a smooth cutoff equal to `0` on `[-1, ∞)` and `1` on `(-∞, -2]`, are
  in `C_c^∞(B_R(c))` and converge to `q₀` in `W^{1,1}` (the paper: "on this disk, `q₀` belongs to
  `𝒦₀`", line 897);
* the disk is open, bounded, connected, its boundary is the circle, and every boundary point is a
  limit of exterior points.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-! ### `TD²` of the polynomials -/

theorem integral_mul_fderiv_eq_neg {f ψ : ℝ × ℝ → ℝ} (v : ℝ × ℝ) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, f x * fderiv ℝ ψ x v = -∫ x, fderiv ℝ f x v * ψ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((continuous_fderiv_apply hf v).mul hψ.continuous).integrable_of_hasCompactSupport
      hc.mul_left)
    ((hf.continuous.mul (continuous_fderiv_apply hψ v)).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v).mul_left)
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hψ.differentiable (by simp)) x)

theorem dy_affine_fst (a b : ℝ) (p : ℝ × ℝ) : dy (fun q => a * q.1 + b) p = 0 := by
  refine dy_eq (by fun_prop) ?_
  exact hasDerivAt_const p.2 (a * p.1 + b)

theorem dx_eq_zero_of_notMem {χ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hx : x ∉ tsupport χ) : dx χ x = 0 :=
  fderiv_apply_eq_zero_of_notMem hx _

theorem dy_eq_zero_of_notMem {χ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hx : x ∉ tsupport χ) : dy χ x = 0 :=
  fderiv_apply_eq_zero_of_notMem hx _

theorem tsupport_dx_subset (χ : ℝ × ℝ → ℝ) : tsupport (dx χ) ⊆ tsupport χ :=
  tsupport_fderiv_apply_subset ℝ _

theorem tsupport_dy_subset (χ : ℝ × ℝ → ℝ) : tsupport (dy χ) ⊆ tsupport χ :=
  tsupport_fderiv_apply_subset ℝ _

/-- The polynomials `α/2 (x² + y²) + βx + γy + δ` have `TD² = 0` in distributions. -/
theorem TD2VanishesOn_kernelPoly (Ω : Set (ℝ × ℝ)) (a b c d : ℝ) :
    TD2VanishesOn Ω (kernelPoly a b c d) := by
  intro φ hφ
  set P := kernelPoly a b c d
  have hP := contDiff_kernelPoly a b c d
  have hdxP : dx P = fun q => a * q.1 + b := funext (dx_kernelPoly a b c d)
  have hdyP : dy P = fun q => a * q.2 + c := funext (dy_kernelPoly a b c d)
  have hsφ := hφ.1
  have hcφ := hφ.2.1
  have hdxφ := isTestFn_dx hφ
  have hdyφ := isTestFn_dy hφ
  -- integrals over `Ω` of functions vanishing off `tsupport φ`
  have hset : ∀ F : ℝ × ℝ → ℝ, (∀ x ∉ tsupport φ, F x = 0) →
      ∫ p in Ω, F p = ∫ p, F p := fun F hF => setIntegral_eq_of_tsupport hφ.2.2 hF
  have z1 : ∀ x ∉ tsupport φ, dx (dy φ) x = 0 := fun x hx =>
    dx_eq_zero_of_notMem fun h => hx (tsupport_dy_subset φ h)
  have z2 : ∀ x ∉ tsupport φ, dx (dx φ) x = 0 := fun x hx =>
    dx_eq_zero_of_notMem fun h => hx (tsupport_dx_subset φ h)
  have z3 : ∀ x ∉ tsupport φ, dy (dy φ) x = 0 := fun x hx =>
    dy_eq_zero_of_notMem fun h => hx (tsupport_dy_subset φ h)
  -- `∫ P ∂_v∂_wφ = ∫ (∂_w∂_v P) φ`
  have ibp2 : ∀ (v w : ℝ × ℝ), ∫ p, P p * fderiv ℝ (fun x => fderiv ℝ φ x w) p v =
      ∫ p, fderiv ℝ (fun x => fderiv ℝ P x v) p w * φ p := by
    intro v w
    have hφw : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x w) :=
      (contDiff_infty_iff_fderiv.mp hsφ).2.clm_apply contDiff_const
    have hPv : ContDiff ℝ ∞ (fun x => fderiv ℝ P x v) :=
      (contDiff_infty_iff_fderiv.mp hP).2.clm_apply contDiff_const
    rw [integral_mul_fderiv_eq_neg v hP hφw (hcφ.fderiv_apply (𝕜 := ℝ) w),
      integral_mul_fderiv_eq_neg w hPv hsφ hcφ, neg_neg]
  constructor
  · rw [hset _ (fun x hx => by rw [z1 x hx, mul_zero])]
    have := ibp2 (1, 0) (0, 1)
    change ∫ p, P p * dx (dy φ) p = ∫ p, dy (dx P) p * φ p at this
    rw [this, hdxP]
    simp [dy_affine_fst]
  · rw [hset _ (fun x hx => by rw [z2 x hx, z3 x hx, sub_zero, mul_zero])]
    have h1 := ibp2 (1, 0) (1, 0)
    have h2 := ibp2 (0, 1) (0, 1)
    change ∫ p, P p * dx (dx φ) p = ∫ p, dx (dx P) p * φ p at h1
    change ∫ p, P p * dy (dy φ) p = ∫ p, dy (dy P) p * φ p at h2
    have i1 : Integrable (fun p => P p * dx (dx φ) p) :=
      (hP.continuous.mul (contDiff_dx (contDiff_dx hsφ)).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_dx (hasCompactSupport_dx hcφ)).mul_left
    have i2 : Integrable (fun p => P p * dy (dy φ) p) :=
      (hP.continuous.mul (contDiff_dy (contDiff_dy hsφ)).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_dy (hasCompactSupport_dy hcφ)).mul_left
    have e : (fun p => P p * (dx (dx φ) p - dy (dy φ) p)) =
        fun p => P p * dx (dx φ) p - P p * dy (dy φ) p := by funext p; ring
    rw [e, integral_sub i1 i2, h1, h2, hdxP, hdyP]
    simp [dx_affine_fst, dy_affine_snd]

/-! ### `W^{1,1}_0` and `𝒦₀` under a.e. equality and scaling -/

variable {Ω : Set (ℝ × ℝ)}

theorem MemW110.congr_ae {q q' : ℝ × ℝ → ℝ} (h : MemW110 Ω q')
    (hqq : q =ᵐ[volume.restrict Ω] q') : MemW110 Ω q := by
  obtain ⟨hi, g₁, g₂, h₁, h₂, φ, hφ, hl⟩ := h
  refine ⟨hi.congr hqq.symm, g₁, g₂, h₁, h₂, φ, hφ, hl.congr fun n => ?_⟩
  refine integral_congr_ae (hqq.mono fun x hx => ?_)
  simp only [hx]

theorem TD2VanishesOn.congr_ae {q q' : ℝ × ℝ → ℝ} (h : TD2VanishesOn Ω q')
    (hqq : q =ᵐ[volume.restrict Ω] q') : TD2VanishesOn Ω q := by
  intro φ hφ
  obtain ⟨h1, h2⟩ := h φ hφ
  constructor
  · rw [← h1]; exact integral_congr_ae (hqq.mono fun x hx => by simp only [hx])
  · rw [← h2]; exact integral_congr_ae (hqq.mono fun x hx => by simp only [hx])

theorem mem_zeroTraceKernel_congr_ae {q q' : ℝ × ℝ → ℝ} (h : q' ∈ zeroTraceKernel Ω)
    (hqq : q =ᵐ[volume.restrict Ω] q') : q ∈ zeroTraceKernel Ω :=
  ⟨h.1.congr_ae hqq, h.2.congr_ae hqq⟩

theorem IsTestFn.const_mul {φ : ℝ × ℝ → ℝ} (h : IsTestFn Ω φ) (t : ℝ) :
    IsTestFn Ω (fun x => t * φ x) := by
  refine ⟨contDiff_const.mul h.1, h.2.1.mul_left (f := fun _ => t), ?_⟩
  exact (closure_mono (Function.support_mul_subset_right (fun _ => t) φ)).trans h.2.2

theorem MemW110.const_mul {q : ℝ × ℝ → ℝ} (h : MemW110 Ω q) (t : ℝ) :
    MemW110 Ω (fun x => t * q x) := by
  obtain ⟨hi, g₁, g₂, h₁, h₂, φ, hφ, hl⟩ := h
  refine ⟨hi.const_mul t, fun x => t * g₁ x, fun x => t * g₂ x, h₁.const_mul t, h₂.const_mul t,
    fun n x => t * φ n x, fun n => (hφ n).const_mul t, ?_⟩
  have e : ∀ n, ∫ p in Ω, (|t * φ n p - t * q p| + |dx (fun x => t * φ n x) p - t * g₁ p| +
      |dy (fun x => t * φ n x) p - t * g₂ p|) =
      |t| * ∫ p in Ω, (|φ n p - q p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|) := by
    intro n
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hd : DifferentiableAt ℝ (φ n) p := ((hφ n).1.differentiable (by simp)) p
    simp only
    rw [dx_const_mul hd, dy_const_mul hd, ← mul_sub, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_mul]
    ring
  simp_rw [e]
  simpa using hl.const_mul |t|

/-! ### The Euclidean disk -/

variable {c : ℝ × ℝ} {R : ℝ}

theorem isOpen_euclDisk (c : ℝ × ℝ) (R : ℝ) : IsOpen (euclDisk c R) :=
  isOpen_lt (by fun_prop) continuous_const

theorem euclDisk_subset_closedBall (hR : 0 < R) : euclDisk c R ⊆ closedBall c R := by
  intro p hp
  simp only [euclDisk, mem_setOf_eq] at hp
  rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 := sq_nonneg (p.1 - c.1)
  have h2 := sq_nonneg (p.2 - c.2)
  refine max_le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)

theorem isBounded_euclDisk (hR : 0 < R) : Bornology.IsBounded (euclDisk c R) :=
  isBounded_closedBall.subset (euclDisk_subset_closedBall hR)

theorem starConvex_euclDisk : StarConvex ℝ c (euclDisk c R) := by
  intro y hy a b ha hb hab
  simp only [euclDisk, mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hy ⊢
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hb1 : b ≤ 1 := by linarith
  have e1 : (1 - b) * c.1 + b * y.1 - c.1 = b * (y.1 - c.1) := by ring
  have e2 : (1 - b) * c.2 + b * y.2 - c.2 = b * (y.2 - c.2) := by ring
  rw [e1, e2, mul_pow, mul_pow, ← mul_add]
  have hs := add_nonneg (sq_nonneg (y.1 - c.1)) (sq_nonneg (y.2 - c.2))
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem center_mem_euclDisk (hR : 0 < R) : c ∈ euclDisk c R := by
  have h := pow_pos hR 2
  simp only [euclDisk, mem_setOf_eq, sub_self]
  linarith

theorem isConnected_euclDisk (hR : 0 < R) : IsConnected (euclDisk c R) :=
  (StarConvex.isPathConnected (starConvex_euclDisk (c := c) (R := R))
    (center_mem_euclDisk hR)).isConnected

theorem frontier_euclDisk_subset (c : ℝ × ℝ) (R : ℝ) :
    frontier (euclDisk c R) ⊆ {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = R ^ 2} := by
  intro z hz
  have hcl : closure (euclDisk c R) ⊆ {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ R ^ 2} :=
    closure_minimal (fun p hp => by simp only [euclDisk, mem_setOf_eq] at hp ⊢; exact hp.le)
      (isClosed_le (by fun_prop) continuous_const)
  have h1 : (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ R ^ 2 := hcl hz.1
  have h2 : ¬ (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < R ^ 2 := by
    have := hz.2
    rwa [(isOpen_euclDisk c R).interior_eq] at this
  exact le_antisymm h1 (not_lt.mp h2)

/-- Every boundary point of the disk is a limit of exterior points. -/
theorem frontier_euclDisk_subset_closure (hR : 0 < R) :
    frontier (euclDisk c R) ⊆ closure (interior (euclDisk c R)ᶜ) := by
  intro z hz
  have hzR := frontier_euclDisk_subset c R hz
  simp only [mem_setOf_eq] at hzR
  have hext : {p : ℝ × ℝ | R ^ 2 < (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2} ⊆
      interior (euclDisk c R)ᶜ :=
    interior_maximal (fun p hp hp' => by
      simp only [euclDisk, mem_setOf_eq] at hp hp'; linarith)
      (isOpen_lt continuous_const (by fun_prop))
  rw [Metric.mem_closure_iff]
  intro ε hε
  set w : ℝ × ℝ := z - c
  set t : ℝ := ε / (2 * (‖w‖ + 1))
  have ht : 0 < t := by positivity
  refine ⟨z + t • w, hext ?_, ?_⟩
  · simp only [mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, w, Prod.fst_sub, Prod.snd_sub]
    have e1 : z.1 + t * (z.1 - c.1) - c.1 = (1 + t) * (z.1 - c.1) := by ring
    have e2 : z.2 + t * (z.2 - c.2) - c.2 = (1 + t) * (z.2 - c.2) := by ring
    rw [e1, e2, mul_pow, mul_pow, ← mul_add, hzR]
    have : 1 < (1 + t) ^ 2 := by nlinarith
    have : 0 < R ^ 2 := by positivity
    nlinarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    have hw := norm_nonneg w
    calc t * ‖w‖ ≤ ε / 2 := by
          rw [show t * ‖w‖ = ε / 2 * (‖w‖ / (‖w‖ + 1)) by simp only [t]; field_simp]
          have : ‖w‖ / (‖w‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          nlinarith
      _ < ε := by linarith

/-! ### `q₀ ∈ W^{1,1}_0` of the disk -/

/-- The smooth cutoff `χ`, `0` on `[-1, ∞)` and `1` on `(-∞, -2]`. -/
def cutoff (s : ℝ) : ℝ := Real.smoothTransition (-s - 1)

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)

theorem cutoff_eq_zero {s : ℝ} (hs : -1 ≤ s) : cutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_eq_one {s : ℝ} (hs : s ≤ -2) : cutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_nonneg (s : ℝ) : 0 ≤ cutoff s := Real.smoothTransition.nonneg _

theorem cutoff_le_one (s : ℝ) : cutoff s ≤ 1 := Real.smoothTransition.le_one _

theorem deriv_cutoff_eq_zero {s : ℝ} (hs : s ∉ Icc (-2 : ℝ) (-1)) : deriv cutoff s = 0 := by
  rcases not_and_or.mp hs with h | h
  · have : cutoff =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
      exact cutoff_eq_one (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : cutoff =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
      exact cutoff_eq_zero (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem exists_bound_mul_deriv_cutoff : ∃ C, ∀ s, |s * deriv cutoff s| ≤ C := by
  have hc : Continuous fun s => s * deriv cutoff s :=
    continuous_id.mul (contDiff_cutoff.continuous_deriv (by simp))
  have hs : HasCompactSupport fun s => s * deriv cutoff s :=
    HasCompactSupport.intro isCompact_Icc fun s hs => by rw [deriv_cutoff_eq_zero hs, mul_zero]
  exact hc.bounded_above_of_compact_support hs

theorem contDiff_diskGenerator (c : ℝ × ℝ) (R : ℝ) : ContDiff ℝ ∞ (diskGenerator c R) := by
  unfold diskGenerator; fun_prop

theorem diskGenerator_neg_iff {p : ℝ × ℝ} : diskGenerator c R p < 0 ↔ p ∈ euclDisk c R := by
  simp only [diskGenerator, euclDisk, mem_setOf_eq]
  constructor <;> intro h <;> linarith

/-- The chain rule for `∂_x` and `∂_y` of `h ∘ g`, `h : ℝ → ℝ`. -/
theorem fderiv_comp_apply {h : ℝ → ℝ} {h' : ℝ} {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hh : HasDerivAt h h' (g p)) (hg : DifferentiableAt ℝ g p) (v : ℝ × ℝ) :
    fderiv ℝ (fun x => h (g x)) p v = h' * fderiv ℝ g p v := by
  show fderiv ℝ (h ∘ g) p v = _
  rw [(hh.comp_hasFDerivAt p hg.hasFDerivAt).fderiv]
  simp

/-- `q₀` is in `W^{1,1}_0` of its disk. -/
theorem memW110_diskGenerator (hR : 0 < R) : MemW110 (euclDisk c R) (diskGenerator c R) := by
  set D := euclDisk c R
  set q := diskGenerator c R
  have hq := contDiff_diskGenerator c R
  have hqd : Differentiable ℝ q := hq.differentiable (by simp)
  have hDm : MeasurableSet D := (isOpen_euclDisk c R).measurableSet
  have hcont : ∀ f : ℝ × ℝ → ℝ, Continuous f → IntegrableOn f D := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
      (euclDisk_subset_closedBall hR)
  have hdxq : Continuous (dx q) := (contDiff_dx hq).continuous
  have hdyq : Continuous (dy q) := (contDiff_dy hq).continuous
  obtain ⟨C, hC⟩ := exists_bound_mul_deriv_cutoff
  have hcd : Differentiable ℝ cutoff := contDiff_cutoff.differentiable (by simp)
  -- the approximations `φₙ = q χ((n+1) q)`
  set φ : ℕ → ℝ × ℝ → ℝ := fun n x => q x * cutoff (((n : ℝ) + 1) * q x) with hφdef
  -- the derivative of `s ↦ s χ((n+1) s)`
  set h' : ℕ → ℝ → ℝ := fun n s =>
    cutoff (((n : ℝ) + 1) * s) + ((n : ℝ) + 1) * s * deriv cutoff (((n : ℝ) + 1) * s)
  have hh : ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun s => s * cutoff (((n : ℝ) + 1) * s)) (h' n s) s := by
    intro n s
    have := (hasDerivAt_id s).mul
      ((hcd _).hasDerivAt.comp s ((hasDerivAt_id s).const_mul ((n : ℝ) + 1)))
    exact this.congr_deriv (by simp only [h', id, Function.comp_apply]; ring)
  have hdφ : ∀ (n : ℕ) (x v : ℝ × ℝ), fderiv ℝ (φ n) x v = h' n (q x) * fderiv ℝ q x v :=
    fun n x v =>
    fderiv_comp_apply (h := fun s => s * cutoff (((n : ℝ) + 1) * s)) (hh n (q x)) (hqd x) v
  have hbd : ∀ (n : ℕ) (s : ℝ), |h' n s - 1| ≤ 1 + C := by
    intro n s
    have h1 := cutoff_nonneg (((n : ℝ) + 1) * s)
    have h2 := cutoff_le_one (((n : ℝ) + 1) * s)
    have h3 := hC (((n : ℝ) + 1) * s)
    simp only [h']
    calc |cutoff (((n : ℝ) + 1) * s) + ((n : ℝ) + 1) * s * deriv cutoff (((n : ℝ) + 1) * s) - 1|
        ≤ |cutoff (((n : ℝ) + 1) * s) - 1| +
          |((n : ℝ) + 1) * s * deriv cutoff (((n : ℝ) + 1) * s)| := by
          rw [show cutoff (((n : ℝ) + 1) * s) +
            ((n : ℝ) + 1) * s * deriv cutoff (((n : ℝ) + 1) * s) - 1 =
            (cutoff (((n : ℝ) + 1) * s) - 1) +
            ((n : ℝ) + 1) * s * deriv cutoff (((n : ℝ) + 1) * s) by ring]
          exact abs_add_le _ _
      _ ≤ 1 + C := by
          gcongr
          · rw [abs_le]; constructor <;> linarith
  -- each `φₙ` is a test function of the disk
  have hφt : ∀ n, IsTestFn D (φ n) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set K := {x : ℝ × ℝ | q x ≤ -1 / ((n : ℝ) + 1)}
    have hKc : IsClosed K := isClosed_le hq.continuous continuous_const
    have hKD : K ⊆ D := fun x hx => diskGenerator_neg_iff.mp
      (lt_of_le_of_lt hx (by rw [neg_div]; exact neg_neg_of_pos (by positivity)))
    have hsupp : tsupport (φ n) ⊆ K := by
      refine closure_minimal (fun x hx => ?_) hKc
      by_contra hxK
      apply hx
      simp only [φ, K, mem_setOf_eq, not_le] at hxK ⊢
      rw [cutoff_eq_zero, mul_zero]
      rw [div_lt_iff₀ hn] at hxK
      nlinarith
    refine ⟨hq.mul (contDiff_cutoff.comp (contDiff_const.mul hq)), ?_, hsupp.trans hKD⟩
    exact isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((isBounded_euclDisk hR).subset (hsupp.trans hKD))
  refine ⟨hcont q hq.continuous, dx q, dy q, hcont _ hdxq, hcont _ hdyq, φ, hφt, ?_⟩
  -- dominated convergence
  set F : ℕ → ℝ × ℝ → ℝ := fun n p =>
    |φ n p - q p| + |dx (φ n) p - dx q p| + |dy (φ n) p - dy q p|
  have hlim : Tendsto (fun n => ∫ p in D, F n p) atTop (𝓝 (∫ p in D, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => |q p| + (1 + C) * (|dx q p| + |dy q p|)) (fun n => ?_) ?_ (fun n => ?_) ?_
    · have h1 : Continuous (φ n) := (hφt n).1.continuous
      have h2 : Continuous (dx (φ n)) := (contDiff_dx (hφt n).1).continuous
      have h3 : Continuous (dy (φ n)) := (contDiff_dy (hφt n).1).continuous
      exact (((h1.sub hq.continuous).abs.add (h2.sub hdxq).abs).add
        (h3.sub hdyq).abs).aestronglyMeasurable
    · exact hcont _ (by fun_prop)
    · refine Eventually.of_forall fun p => ?_
      have hC0 : 0 ≤ 1 + C := le_trans (abs_nonneg _) (hbd 0 0)
      simp only [F, Real.norm_eq_abs]
      have e1 : φ n p - q p = q p * (cutoff (((n : ℝ) + 1) * q p) - 1) := by simp only [φ]; ring
      have e2 : dx (φ n) p - dx q p = (h' n (q p) - 1) * dx q p := by
        simp only [dx]; rw [hdφ]; ring
      have e3 : dy (φ n) p - dy q p = (h' n (q p) - 1) * dy q p := by
        simp only [dy]; rw [hdφ]; ring
      rw [abs_of_nonneg (by positivity), e1, e2, e3, abs_mul, abs_mul, abs_mul]
      have c1 : |cutoff (((n : ℝ) + 1) * q p) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [cutoff_nonneg (((n : ℝ) + 1) * q p),
          cutoff_le_one (((n : ℝ) + 1) * q p)]
      have b := hbd n (q p)
      have := abs_nonneg (q p); have := abs_nonneg (dx q p); have := abs_nonneg (dy q p)
      nlinarith
    · rw [ae_restrict_iff' hDm]
      refine Eventually.of_forall fun p hp => ?_
      have hneg : q p < 0 := diskGenerator_neg_iff.mpr hp
      obtain ⟨N, hN⟩ := exists_nat_gt (-2 / q p)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : ((n : ℝ) + 1) * q p < -2 := by
        have h1 : -2 / q p < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [div_lt_iff_of_neg hneg] at h1
        linarith
      have hc1 : cutoff (((n : ℝ) + 1) * q p) = 1 := cutoff_eq_one hlt.le
      have hc2 : deriv cutoff (((n : ℝ) + 1) * q p) = 0 :=
        deriv_cutoff_eq_zero fun h => by linarith [h.1, h.2]
      have hh1 : h' n (q p) = 1 := by simp only [h', hc1, hc2, mul_zero, add_zero]
      simp only [F]
      have e2 : dx (φ n) p = dx q p := by simp only [dx]; rw [hdφ, hh1, one_mul]
      have e3 : dy (φ n) p = dy q p := by simp only [dy]; rw [hdφ, hh1, one_mul]
      rw [e2, e3]
      simp [φ, hc1]
  simpa using hlim

end CrowdCollision
