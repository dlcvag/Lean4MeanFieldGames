/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Lp.NormingField
import Papers.AshrafyanGomes2026.KernelGeometry
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Corollary 6.2: zero-energy minimizers

For a polynomial lifting `q = α/2 (x² + y²) + βx + γy + δ`, the minima of `J` on `𝒜` and of `𝒥`
on `ℬ` are `0`, and the minimizers are exactly `q + 𝒦₀`
(`cor:zero_collision_minimizers`, line 2343 of `main_lipschitz_final.tex`). As in the
paper (lines 2361–2368): both minima are `0` since `TD²q = 0` and the energies are nonnegative; a
function of either class is a minimizer iff `TD²ψ = 0`, iff `ψ - q ∈ 𝒦₀`, and such functions
lie in `𝒜`. Proposition 4.2 then gives the two cases.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

variable {Ω : Set (ℝ × ℝ)}

/-! ### Test functions -/

theorem isTestFn_zero : IsTestFn Ω (fun _ => (0 : ℝ)) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

@[simp] theorem dx_zero_fun : dx (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext p; simp [dx]

@[simp] theorem dy_zero_fun : dy (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext p; simp [dy]

theorem IsTestFn.sub {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) :
    IsTestFn Ω (fun p => f p - g p) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  refine (closure_minimal (fun x hx => ?_)
    ((isClosed_tsupport f).union (isClosed_tsupport g))).trans
    (union_subset hf.2.2 hg.2.2)
  by_contra h
  simp only [mem_union, not_or] at h
  apply hx
  simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]

theorem IsTestFn.integrableOn_mul {φ u : ℝ × ℝ → ℝ} (h : IsTestFn Ω φ) (hu : IntegrableOn u Ω) :
    IntegrableOn (fun p => u p * φ p) Ω := by
  obtain ⟨C, hC⟩ := h.1.continuous.bounded_above_of_compact_support h.2.1
  exact hu.mul_bdd h.1.continuous.aestronglyMeasurable (ae_of_all _ hC)

theorem dx_cmul {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    dx (fun p => c * f p) = fun p => c * dx f p := funext fun p => dx_const_mul (hf p) c

theorem dy_cmul {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    dy (fun p => c * f p) = fun p => c * dy f p := funext fun p => dy_const_mul (hf p) c

/-! ### The pairing `⟨TD²ψ, Φ⟩` -/

variable {ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ}

theorem TD2Pairing_eq (hψ : IntegrableOn ψ Ω) (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    TD2Pairing Ω ψ Φ₁ Φ₂ = 2 * (∫ p in Ω, ψ p * dx (dy Φ₁) p) +
      ∫ p in Ω, ψ p * (dx (dx Φ₂) p - dy (dy Φ₂) p) := by
  have t1 := isTestFn_dx (isTestFn_dy h1)
  have t2 := (isTestFn_dx (isTestFn_dx h2)).sub (isTestFn_dy (isTestFn_dy h2))
  rw [TD2Pairing, ← integral_const_mul, ← integral_add ((t1.integrableOn_mul hψ).const_mul 2)
    (t2.integrableOn_mul hψ)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem TD2VanishesOn_iff (hψ : IntegrableOn ψ Ω) :
    TD2VanishesOn Ω ψ ↔
      ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ → TD2Pairing Ω ψ Φ₁ Φ₂ = 0 := by
  constructor
  · intro h Φ₁ Φ₂ h1 h2
    rw [TD2Pairing_eq hψ h1 h2, (h Φ₁ h1).1, (h Φ₂ h2).2]
    ring
  · intro h φ hφ
    have e1 := h φ (fun _ => 0) hφ isTestFn_zero
    have e2 := h (fun _ => 0) φ isTestFn_zero hφ
    rw [TD2Pairing_eq hψ hφ isTestFn_zero] at e1
    rw [TD2Pairing_eq hψ isTestFn_zero hφ] at e2
    simp only [dx_zero_fun, dy_zero_fun, sub_self, mul_zero, integral_zero, add_zero,
      zero_add] at e1 e2
    exact ⟨by linarith, e2⟩

theorem TD2Pairing_const_mul (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) (c : ℝ) :
    TD2Pairing Ω ψ (fun p => c * Φ₁ p) (fun p => c * Φ₂ p) = c * TD2Pairing Ω ψ Φ₁ Φ₂ := by
  have d1 : Differentiable ℝ Φ₁ := h1.1.differentiable (by simp)
  have d2 : Differentiable ℝ Φ₂ := h2.1.differentiable (by simp)
  have dy1 : Differentiable ℝ (dy Φ₁) := (contDiff_dy h1.1).differentiable (by simp)
  have dx2 : Differentiable ℝ (dx Φ₂) := (contDiff_dx h2.1).differentiable (by simp)
  have dy2 : Differentiable ℝ (dy Φ₂) := (contDiff_dy h2.1).differentiable (by simp)
  rw [TD2Pairing, TD2Pairing, dy_cmul d1, dx_cmul dy1, dx_cmul d2, dx_cmul dx2, dy_cmul d2,
    dy_cmul dy2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

/-! ### The energies vanish exactly when `TD²ψ = 0` -/

theorem TD2Variation_eq_zero_iff (hψ : IntegrableOn ψ Ω) :
    TD2Variation Ω ψ = 0 ↔ TD2VanishesOn Ω ψ := by
  rw [TD2VanishesOn_iff hψ]
  simp only [TD2Variation, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
  constructor
  · intro h Φ₁ Φ₂ h1 h2
    obtain ⟨C₁, hC₁⟩ := h1.1.continuous.bounded_above_of_compact_support h1.2.1
    obtain ⟨C₂, hC₂⟩ := h2.1.continuous.bounded_above_of_compact_support h2.2.1
    set M := |C₁| + |C₂| + 1 with hM
    have hMpos : 0 < M := by positivity
    set c := M⁻¹
    have hc : 0 < c := inv_pos.mpr hMpos
    have hcM : c * M = 1 := inv_mul_cancel₀ hMpos.ne'
    have hbound : ∀ s : ℝ, s ^ 2 = c ^ 2 → ∀ p, (s * Φ₁ p) ^ 2 + (s * Φ₂ p) ^ 2 ≤ 1 := by
      intro s hs p
      have a1 : |Φ₁ p| ≤ |C₁| := (le_trans (by simpa using hC₁ p) (le_abs_self C₁))
      have a2 : |Φ₂ p| ≤ |C₂| := (le_trans (by simpa using hC₂ p) (le_abs_self C₂))
      have b1 : Φ₁ p ^ 2 ≤ |C₁| ^ 2 := by
        rw [← sq_abs (Φ₁ p)]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
      have b2 : Φ₂ p ^ 2 ≤ |C₂| ^ 2 := by
        rw [← sq_abs (Φ₂ p)]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
      have b3 : Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ M ^ 2 := by
        have := abs_nonneg C₁; have := abs_nonneg C₂
        rw [hM]; nlinarith
      calc (s * Φ₁ p) ^ 2 + (s * Φ₂ p) ^ 2 = s ^ 2 * (Φ₁ p ^ 2 + Φ₂ p ^ 2) := by ring
        _ ≤ c ^ 2 * M ^ 2 := by rw [hs]; gcongr
        _ = 1 := by rw [← mul_pow, hcM, one_pow]
    have hp := h _ _ (h1.const_mul c) (h2.const_mul c) (hbound c rfl)
    have hn := h _ _ (h1.const_mul (-c)) (h2.const_mul (-c)) (hbound (-c) (by ring))
    rw [TD2Pairing_const_mul h1 h2] at hp hn
    have e1 : TD2Pairing Ω ψ Φ₁ Φ₂ ≤ 0 := by nlinarith
    have e2 : 0 ≤ TD2Pairing Ω ψ Φ₁ Φ₂ := by nlinarith
    linarith
  · intro h Φ₁ Φ₂ h1 h2 _
    exact (h Φ₁ Φ₂ h1 h2).le

theorem energyB_eq_zero_iff (hψ : IntegrableOn ψ Ω) : energyB Ω ψ = 0 ↔ TD2VanishesOn Ω ψ := by
  have hπ : ENNReal.ofReal π⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [energyB, mul_eq_zero, or_iff_right hπ, TD2Variation_eq_zero_iff hψ]

/-- A function of `L¹(Ω)` orthogonal to `C_c^∞(Ω)` vanishes a.e. on `Ω`. -/
theorem ae_eq_zero_of_test (hΩ : IsOpen Ω) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G Ω)
    (h : ∀ Φ, IsTestFn Ω Φ → ∫ p in Ω, G p * Φ p = 0) : ∀ᵐ p ∂volume.restrict Ω, G p = 0 := by
  have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrableOn
    (fun φ hs hc ht => ?_)
  · rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [this] with p hp hpΩ using hp hpΩ
  · rw [← setIntegral_eq_of_tsupport ht (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]), ← h φ ⟨hs, hc, ht⟩]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [smul_eq_mul, mul_comm]

theorem energyA_eq_zero_iff (hΩ : IsOpen Ω) (hψ : IntegrableOn ψ Ω)
    (hd : ∃ g₁ g₂, HasTD2Density Ω ψ g₁ g₂) : energyA Ω ψ = 0 ↔ TD2VanishesOn Ω ψ := by
  have h : ∃ g : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), HasTD2Density Ω ψ g.1 g.2 := by
    obtain ⟨g₁, g₂, hg⟩ := hd
    exact ⟨(g₁, g₂), hg⟩
  rw [energyA, dif_pos h]
  obtain ⟨hg1, hg2, hpair⟩ : HasTD2Density Ω ψ (Classical.choose h).1 (Classical.choose h).2 :=
    Classical.choose_spec h
  set g := Classical.choose h
  have hint : IntegrableOn (fun p => √(g.1 p ^ 2 + g.2 p ^ 2)) Ω := by
    refine (hg1.abs.add hg2.abs).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hg1.aestronglyMeasurable.pow 2).add (hg2.aestronglyMeasurable.pow 2))
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact AnalysisBase.Lp.sqrt_sq_add_sq_le_abs_add_abs _ _
  have hnn : 0 ≤ᵐ[volume.restrict Ω] fun p => √(g.1 p ^ 2 + g.2 p ^ 2) :=
    ae_of_all _ fun p => Real.sqrt_nonneg _
  rw [mul_eq_zero, or_iff_right (inv_ne_zero pi_ne_zero),
    integral_eq_zero_iff_of_nonneg_ae hnn hint, TD2VanishesOn_iff hψ]
  constructor
  · intro h0 Φ₁ Φ₂ h1 h2
    rw [hpair Φ₁ Φ₂ h1 h2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with p hp
    have hs : g.1 p ^ 2 + g.2 p ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp hp
    have a1 : g.1 p ^ 2 = 0 := by nlinarith [sq_nonneg (g.1 p), sq_nonneg (g.2 p)]
    have a2 : g.2 p ^ 2 = 0 := by nlinarith [sq_nonneg (g.1 p), sq_nonneg (g.2 p)]
    simp [pow_eq_zero_iff two_ne_zero |>.mp a1, pow_eq_zero_iff two_ne_zero |>.mp a2]
  · intro h0
    have e1 := ae_eq_zero_of_test hΩ hg1 fun Φ hΦ => by
      have := h0 Φ (fun _ => 0) hΦ isTestFn_zero
      rw [hpair _ _ hΦ isTestFn_zero] at this
      simpa using this
    have e2 := ae_eq_zero_of_test hΩ hg2 fun Φ hΦ => by
      have := h0 (fun _ => 0) Φ isTestFn_zero hΦ
      rw [hpair _ _ isTestFn_zero hΦ] at this
      simpa using this
    filter_upwards [e1, e2] with p h1 h2
    simp [h1, h2]

/-! ### `W^{1,1}`, `W^{1,1}_0` and `TD² = 0` under sums -/

theorem MemW110.memW11 (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (h : MemW110 Ω u) : MemW11 Ω u := by
  obtain ⟨hu, g₁, g₂, h₁, h₂, φ, hφ, hl⟩ := h
  refine ⟨hu, g₁, g₂, h₁, h₂, fun χ hχ => ?_⟩
  obtain ⟨e1, e2⟩ := integral_W110_mul_eq_zero hΩ hu h₁ h₂ hφ hl hχ.1 hχ.2.1
  rw [integral_add ((isTestFn_dx hχ).integrableOn_mul hu) (hχ.integrableOn_mul h₁)] at e1
  rw [integral_add ((isTestFn_dy hχ).integrableOn_mul hu) (hχ.integrableOn_mul h₂)] at e2
  exact ⟨by linarith, by linarith⟩

theorem integrableOn_of_continuous (hb : Bornology.IsBounded Ω) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn f Ω := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR

theorem memW11_kernelPoly (hb : Bornology.IsBounded Ω) (a b c d : ℝ) :
    MemW11 Ω (kernelPoly a b c d) := by
  set P := kernelPoly a b c d
  have hP := contDiff_kernelPoly a b c d
  have hPi : IntegrableOn P Ω := integrableOn_of_continuous hb hP.continuous
  have hdx : IntegrableOn (dx P) Ω := integrableOn_of_continuous hb (contDiff_dx hP).continuous
  have hdy : IntegrableOn (dy P) Ω := integrableOn_of_continuous hb (contDiff_dy hP).continuous
  refine ⟨hPi, dx P, dy P, hdx, hdy, fun χ hχ => ?_⟩
  have ibp : ∀ v : ℝ × ℝ, ∫ p in Ω, (P p * fderiv ℝ χ p v + fderiv ℝ P p v * χ p) = 0 := by
    intro v
    rw [setIntegral_eq_of_tsupport hχ.2.2 (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, fderiv_apply_eq_zero_of_notMem hx]; ring)]
    exact integral_fderiv_mul_add v hP hχ.1 (Or.inr hχ.2.1)
  have e1 := ibp (1, 0)
  have e2 := ibp (0, 1)
  change ∫ p in Ω, (P p * dx χ p + dx P p * χ p) = 0 at e1
  change ∫ p in Ω, (P p * dy χ p + dy P p * χ p) = 0 at e2
  rw [integral_add ((isTestFn_dx hχ).integrableOn_mul hPi) (hχ.integrableOn_mul hdx)] at e1
  rw [integral_add ((isTestFn_dy hχ).integrableOn_mul hPi) (hχ.integrableOn_mul hdy)] at e2
  exact ⟨by linarith, by linarith⟩

theorem MemW11.add {u v : ℝ × ℝ → ℝ} (hu : MemW11 Ω u) (hv : MemW11 Ω v) :
    MemW11 Ω (fun p => u p + v p) := by
  obtain ⟨hu, g₁, g₂, h₁, h₂, hg⟩ := hu
  obtain ⟨hv, k₁, k₂, k₁i, k₂i, hk⟩ := hv
  refine ⟨hu.add hv, fun p => g₁ p + k₁ p, fun p => g₂ p + k₂ p, h₁.add k₁i, h₂.add k₂i,
    fun χ hχ => ?_⟩
  obtain ⟨a1, a2⟩ := hg χ hχ
  obtain ⟨b1, b2⟩ := hk χ hχ
  have tx := isTestFn_dx hχ
  have ty := isTestFn_dy hχ
  simp only [add_mul]
  constructor
  · rw [integral_add (tx.integrableOn_mul hu) (tx.integrableOn_mul hv),
      integral_add (hχ.integrableOn_mul h₁) (hχ.integrableOn_mul k₁i), a1, b1]
    ring
  · rw [integral_add (ty.integrableOn_mul hu) (ty.integrableOn_mul hv),
      integral_add (hχ.integrableOn_mul h₂) (hχ.integrableOn_mul k₂i), a2, b2]
    ring

theorem memW110_zero : MemW110 Ω (fun _ => (0 : ℝ)) :=
  ⟨integrableOn_zero, fun _ => 0, fun _ => 0, integrableOn_zero, integrableOn_zero,
    fun _ _ => 0, fun _ => isTestFn_zero, by simp⟩

theorem zero_mem_zeroTraceKernel : (fun _ => (0 : ℝ)) ∈ zeroTraceKernel Ω :=
  ⟨memW110_zero, fun φ _ => by simp⟩

theorem TD2VanishesOn.add {u v : ℝ × ℝ → ℝ} (h1 : TD2VanishesOn Ω u) (h2 : TD2VanishesOn Ω v)
    (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω) : TD2VanishesOn Ω (fun p => u p + v p) := by
  intro φ hφ
  have t1 := isTestFn_dx (isTestFn_dy hφ)
  have t2 := (isTestFn_dx (isTestFn_dx hφ)).sub (isTestFn_dy (isTestFn_dy hφ))
  obtain ⟨a1, a2⟩ := h1 φ hφ
  obtain ⟨b1, b2⟩ := h2 φ hφ
  simp only [add_mul]
  rw [integral_add (t1.integrableOn_mul hu) (t1.integrableOn_mul hv),
    integral_add (t2.integrableOn_mul hu) (t2.integrableOn_mul hv), a1, b1, a2, b2]
  simp

theorem TD2VanishesOn.sub {u v : ℝ × ℝ → ℝ} (h1 : TD2VanishesOn Ω u) (h2 : TD2VanishesOn Ω v)
    (hu : IntegrableOn u Ω) (hv : IntegrableOn v Ω) : TD2VanishesOn Ω (fun p => u p - v p) := by
  intro φ hφ
  have t1 := isTestFn_dx (isTestFn_dy hφ)
  have t2 := (isTestFn_dx (isTestFn_dx hφ)).sub (isTestFn_dy (isTestFn_dy hφ))
  obtain ⟨a1, a2⟩ := h1 φ hφ
  obtain ⟨b1, b2⟩ := h2 φ hφ
  simp only [sub_mul]
  rw [integral_sub (t1.integrableOn_mul hu) (t1.integrableOn_mul hv),
    integral_sub (t2.integrableOn_mul hu) (t2.integrableOn_mul hv), a1, b1, a2, b2]
  simp

/-! ### Corollary 6.2 -/

/-- **Corollary 6.2** (`cor:zero_collision_minimizers`, line 2343), the characterization: for
the lifting `ψ_b = q`, a polynomial `α/2 (x² + y²) + βx + γy + δ`, the minima of `J` on `𝒜` and
of `𝒥` on `ℬ` are `0`, attained at `q`, and the minimizers in both classes are exactly the
functions of `q + 𝒦₀`, all of which lie in `𝒜`. The paper assumes `Ω` bounded, simply connected
and Lipschitz; this part uses only that `Ω` is bounded and open. -/
theorem zeroEnergy_minimizers {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (α β γ δ : ℝ) :
    (kernelPoly α β γ δ ∈ classA Ω (kernelPoly α β γ δ) ∧
      energyA Ω (kernelPoly α β γ δ) = 0 ∧
      kernelPoly α β γ δ ∈ classB Ω (kernelPoly α β γ δ) ∧
      energyB Ω (kernelPoly α β γ δ) = 0) ∧
    (∀ ψ ∈ classA Ω (kernelPoly α β γ δ), 0 ≤ energyA Ω ψ) ∧
    (∀ ψ ∈ classA Ω (kernelPoly α β γ δ),
      energyA Ω ψ = 0 ↔ (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel Ω) ∧
    (∀ ψ ∈ classB Ω (kernelPoly α β γ δ),
      energyB Ω ψ = 0 ↔ (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel Ω) ∧
    (∀ ψ, (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel Ω →
      ψ ∈ classA Ω (kernelPoly α β γ δ)) := by
  set q := kernelPoly α β γ δ with hqdef
  have hqW : MemW11 Ω q := memW11_kernelPoly hb α β γ δ
  have hqi : IntegrableOn q Ω := hqW.1
  have hqT : TD2VanishesOn Ω q := TD2VanishesOn_kernelPoly Ω α β γ δ
  have hqq : MemW110 Ω (fun p => q p - q p) :=
    memW110_zero.congr_ae (Eventually.of_forall fun p => sub_self (q p))
  have hdens0 : ∀ ψ : ℝ × ℝ → ℝ, IntegrableOn ψ Ω → TD2VanishesOn Ω ψ →
      HasTD2Density Ω ψ (fun _ => 0) (fun _ => 0) := fun ψ hψ hT =>
    ⟨integrableOn_zero, integrableOn_zero, fun Φ₁ Φ₂ h1 h2 => by
      rw [(TD2VanishesOn_iff hψ).mp hT Φ₁ Φ₂ h1 h2]; simp⟩
  have hqA : q ∈ classA Ω q := ⟨hqW, ⟨_, _, hdens0 q hqi hqT⟩, hqq⟩
  have hqB : q ∈ classB Ω q := ⟨hqW, by
    rw [(TD2Variation_eq_zero_iff hqi).mpr hqT]; exact ENNReal.zero_lt_top, hqq⟩
  have key : ∀ ψ : ℝ × ℝ → ℝ, IntegrableOn ψ Ω → MemW110 Ω (fun p => ψ p - q p) →
      (TD2VanishesOn Ω ψ ↔ (fun p => ψ p - q p) ∈ zeroTraceKernel Ω) := by
    intro ψ hψ hW
    constructor
    · intro hT
      exact ⟨hW, hT.sub hqT hψ hqi⟩
    · rintro ⟨-, hT⟩
      have := hT.add hqT (hψ.sub hqi) hqi
      simpa using this
  refine ⟨⟨hqA, (energyA_eq_zero_iff hΩ hqi ⟨_, _, hdens0 q hqi hqT⟩).mpr hqT, hqB,
    (energyB_eq_zero_iff hqi).mpr hqT⟩, fun ψ _ => ?_, fun ψ hψ => ?_, fun ψ hψ => ?_,
    fun ψ hψ => ?_⟩
  · unfold energyA
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr pi_pos.le) (integral_nonneg fun p => Real.sqrt_nonneg _)
    · exact le_rfl
  · rw [energyA_eq_zero_iff hΩ hψ.1.1 hψ.2.1]
    exact key ψ hψ.1.1 hψ.2.2
  · rw [energyB_eq_zero_iff hψ.1.1]
    exact key ψ hψ.1.1 hψ.2.2
  · obtain ⟨hW, hT⟩ := hψ
    have hψW : MemW11 Ω ψ := by
      have := (hW.memW11 hΩ).add hqW
      simpa using this
    have hψT : TD2VanishesOn Ω ψ := (key ψ hψW.1 hW).mpr ⟨hW, hT⟩
    exact ⟨hψW, ⟨_, _, hdens0 ψ hψW.1 hψT⟩, hW⟩

/-- **Corollary 6.2**, off disks: `q` is the unique minimizer, up to equality a.e. -/
theorem zeroEnergy_unique_of_not_disk {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hc : IsConnected Ω) (hext : frontier Ω ⊆ closure (interior Ωᶜ))
    (hnd : ∀ c R, 0 < R → Ω ≠ euclDisk c R) (α β γ δ : ℝ) :
    (∀ ψ ∈ classA Ω (kernelPoly α β γ δ),
      energyA Ω ψ = 0 ↔ ψ =ᵐ[volume.restrict Ω] kernelPoly α β γ δ) ∧
    (∀ ψ ∈ classB Ω (kernelPoly α β γ δ),
      energyB Ω ψ = 0 ↔ ψ =ᵐ[volume.restrict Ω] kernelPoly α β γ δ) := by
  obtain ⟨-, -, hA, hB, -⟩ := zeroEnergy_minimizers hΩ hb α β γ δ
  have hK : ∀ ψ : ℝ × ℝ → ℝ, (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel Ω ↔
      ψ =ᵐ[volume.restrict Ω] kernelPoly α β γ δ := by
    intro ψ
    constructor
    · intro h
      filter_upwards [zeroTraceKernel_ae_eq_zero hΩ hb hc hext hnd h] with p hp
      simp only [Pi.zero_apply] at hp
      exact sub_eq_zero.mp hp
    · intro h
      exact mem_zeroTraceKernel_congr_ae zero_mem_zeroTraceKernel
        (h.mono fun p hp => by simp [hp])
  exact ⟨fun ψ hψ => (hA ψ hψ).trans (hK ψ), fun ψ hψ => (hB ψ hψ).trans (hK ψ)⟩

/-- **Corollary 6.2**, on a disk: the minimizers are `q + t q₀`, `t ∈ ℝ`, up to equality a.e. -/
theorem zeroEnergy_disk (c : ℝ × ℝ) {R : ℝ} (hR : 0 < R) (α β γ δ : ℝ) :
    (∀ ψ ∈ classA (euclDisk c R) (kernelPoly α β γ δ), energyA (euclDisk c R) ψ = 0 ↔
      ∃ t : ℝ, ψ =ᵐ[volume.restrict (euclDisk c R)]
        fun p => kernelPoly α β γ δ p + t * diskGenerator c R p) ∧
    (∀ ψ ∈ classB (euclDisk c R) (kernelPoly α β γ δ), energyB (euclDisk c R) ψ = 0 ↔
      ∃ t : ℝ, ψ =ᵐ[volume.restrict (euclDisk c R)]
        fun p => kernelPoly α β γ δ p + t * diskGenerator c R p) := by
  obtain ⟨-, -, hA, hB, -⟩ :=
    zeroEnergy_minimizers (isOpen_euclDisk c R) (isBounded_euclDisk hR) α β γ δ
  have hK : ∀ ψ : ℝ × ℝ → ℝ,
      (fun p => ψ p - kernelPoly α β γ δ p) ∈ zeroTraceKernel (euclDisk c R) ↔
      ∃ t : ℝ, ψ =ᵐ[volume.restrict (euclDisk c R)]
        fun p => kernelPoly α β γ δ p + t * diskGenerator c R p := by
    intro ψ
    rw [mem_zeroTraceKernel_euclDisk_iff c hR]
    refine exists_congr fun t => ⟨fun h => h.mono fun p hp => ?_, fun h => h.mono fun p hp => ?_⟩
    · simp only at hp ⊢; linarith
    · simp only at hp ⊢; linarith
  exact ⟨fun ψ hψ => (hA ψ hψ).trans (hK ψ), fun ψ hψ => (hB ψ hψ).trans (hK ψ)⟩

end CrowdCollision
