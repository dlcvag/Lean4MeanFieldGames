/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.KernelMaxPrinciple

/-!
# A polynomial of `W^{1,1}_0(Ω)` vanishes on `∂Ω`

The proof of Proposition 4.2 of `main_lipschitz_final.tex` (line 862) says that `q ∈ 𝒦₀`,
a polynomial by Lemma 4.1, "vanishes everywhere on `Γ`" by "continuity and the zero trace". With
`W^{1,1}_0(Ω)` the closure of `C_c^∞(Ω)`, this is proved here without a trace operator, for an open
`Ω` whose boundary points are limits of interior points of the complement (as for a Lipschitz
domain):

* passing to the limit in `∫_Ω ∂_i(φₙψ) = 0`, `φₙ ∈ C_c^∞(Ω)`, gives `∫_Ω ∂_i(Pψ) = 0` for every
  `ψ ∈ C_c^∞(ℝ²)`;
* near a boundary point `z` with `P(z) ≠ 0`, every `χ ∈ C_c^∞` is `Pψ` with `ψ = χ/P`, so `1_Ω` has
  zero gradient near `z`, hence is a.e. constant there (Lemma 4.1 on a small ball); but `Ω` and the
  interior of its complement both meet every neighbourhood of `z`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem isTestFn_dx {U : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} (h : IsTestFn U χ) : IsTestFn U (dx χ) :=
  ⟨contDiff_dx h.1, hasCompactSupport_dx h.2.1, (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

theorem isTestFn_dy {U : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} (h : IsTestFn U χ) : IsTestFn U (dy χ) :=
  ⟨contDiff_dy h.1, hasCompactSupport_dy h.2.1, (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

theorem fderiv_apply_eq_zero_of_notMem {χ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hx : x ∉ tsupport χ)
    (v : ℝ × ℝ) : fderiv ℝ χ x v = 0 := by
  have : fderiv ℝ χ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  simp [this]

theorem continuous_fderiv_apply {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) :
    Continuous fun x => fderiv ℝ f x v :=
  (contDiff_infty_iff_fderiv.mp hf).2.continuous.clm_apply continuous_const

/-- Integration by parts on the plane: `∫ ∂_v(fψ) = 0` if `f` or `ψ` has compact support. -/
theorem integral_fderiv_mul_add {f ψ : ℝ × ℝ → ℝ} (v : ℝ × ℝ) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport f ∨ HasCompactSupport ψ) :
    ∫ x, (f x * fderiv ℝ ψ x v + fderiv ℝ f x v * ψ x) = 0 := by
  have cf := hf.continuous
  have cψ := hψ.continuous
  have cf' := continuous_fderiv_apply hf v
  have cψ' := continuous_fderiv_apply hψ v
  have hcs : ∀ {a b : ℝ × ℝ → ℝ}, (HasCompactSupport a ∨ HasCompactSupport b) →
      (HasCompactSupport fun x => fderiv ℝ a x v) ∨ HasCompactSupport b →
      HasCompactSupport a ∨ (HasCompactSupport fun x => fderiv ℝ b x v) →
      True := fun _ _ _ => trivial
  clear hcs
  have h1 : Integrable (fun x => f x * fderiv ℝ ψ x v) := by
    refine (cf.mul cψ').integrable_of_hasCompactSupport ?_
    rcases hc with h | h
    · exact h.mul_right
    · exact (h.fderiv_apply (𝕜 := ℝ) v).mul_left
  have h2 : Integrable (fun x => fderiv ℝ f x v * ψ x) := by
    refine (cf'.mul cψ).integrable_of_hasCompactSupport ?_
    rcases hc with h | h
    · exact (h.fderiv_apply (𝕜 := ℝ) v).mul_right
    · exact h.mul_left
  have h3 : Integrable (fun x => f x * ψ x) := by
    refine (cf.mul cψ).integrable_of_hasCompactSupport ?_
    rcases hc with h | h
    · exact h.mul_right
    · exact h.mul_left
  rw [integral_add h1 h2,
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
      (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hψ.differentiable (by simp)) x)]
  ring

/-- The integral over `Ω` of a function vanishing off `Ω` is its integral over the plane. -/
theorem setIntegral_eq_of_tsupport {F : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} (hK : K ⊆ Ω)
    (hF : ∀ x ∉ K, F x = 0) : ∫ x in Ω, F x = ∫ x, F x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun h => hx (hK h)

/-- The limit step: if `∫_Ω (φₙ Dψ + Dφₙ ψ) = 0`, `φₙ → q` and `Dφₙ → g` in `L¹(Ω)`, then
`∫_Ω (q Dψ + g ψ) = 0`. -/
theorem setIntegral_limit_eq_zero {q g ψ Dψ : ℝ × ℝ → ℝ} {φ Dφ : ℕ → ℝ × ℝ → ℝ}
    (hψ : Continuous ψ) (hDψ : Continuous Dψ) (hψc : HasCompactSupport ψ)
    (hDψc : HasCompactSupport Dψ) (hq : IntegrableOn q Ω) (hg : IntegrableOn g Ω)
    (hφ : ∀ n, IntegrableOn (φ n) Ω) (hDφ : ∀ n, IntegrableOn (Dφ n) Ω)
    (hzero : ∀ n, ∫ p in Ω, (φ n p * Dψ p + Dφ n p * ψ p) = 0)
    (hlim : Tendsto (fun n => ∫ p in Ω, (|φ n p - q p| + |Dφ n p - g p|)) atTop (𝓝 0)) :
    ∫ p in Ω, (q p * Dψ p + g p * ψ p) = 0 := by
  obtain ⟨C₁, hC₁⟩ := hψ.bounded_above_of_compact_support hψc
  obtain ⟨C₂, hC₂⟩ := hDψ.bounded_above_of_compact_support hDψc
  set C := max C₁ C₂
  have hC₁' : ∀ x, |ψ x| ≤ C := fun x => (hC₁ x).trans (le_max_left _ _)
  have hC₂' : ∀ x, |Dψ x| ≤ C := fun x => (hC₂ x).trans (le_max_right _ _)
  have hF : IntegrableOn (fun p => q p * Dψ p + g p * ψ p) Ω :=
    (hq.mul_bdd hDψ.aestronglyMeasurable (ae_of_all _ hC₂)).add
      (hg.mul_bdd hψ.aestronglyMeasurable (ae_of_all _ hC₁))
  have hFn : ∀ n, IntegrableOn (fun p => φ n p * Dψ p + Dφ n p * ψ p) Ω := fun n =>
    ((hφ n).mul_bdd hDψ.aestronglyMeasurable (ae_of_all _ hC₂)).add
      ((hDφ n).mul_bdd hψ.aestronglyMeasurable (ae_of_all _ hC₁))
  have hE : ∀ n, IntegrableOn (fun p => |φ n p - q p| + |Dφ n p - g p|) Ω := fun n =>
    ((hφ n).sub hq).abs.add ((hDφ n).sub hg).abs
  have hbound : ∀ n, |∫ p in Ω, (q p * Dψ p + g p * ψ p)| ≤
      C * ∫ p in Ω, (|φ n p - q p| + |Dφ n p - g p|) := by
    intro n
    have e : ∫ p in Ω, (q p * Dψ p + g p * ψ p) = ∫ p in Ω, ((q p * Dψ p + g p * ψ p) -
        (φ n p * Dψ p + Dφ n p * ψ p)) := by
      rw [integral_sub hF (hFn n), hzero n, sub_zero]
    rw [e, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hF.sub (hFn n)).abs
      ((hE n).const_mul C) fun p => ?_)
    have h1 : |q p - φ n p| = |φ n p - q p| := abs_sub_comm _ _
    have h2 : |g p - Dφ n p| = |Dφ n p - g p| := abs_sub_comm _ _
    calc |q p * Dψ p + g p * ψ p - (φ n p * Dψ p + Dφ n p * ψ p)|
        = |(q p - φ n p) * Dψ p + (g p - Dφ n p) * ψ p| := by ring_nf
      _ ≤ |q p - φ n p| * |Dψ p| + |g p - Dφ n p| * |ψ p| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |φ n p - q p| * C + |Dφ n p - g p| * C := by
          rw [h1, h2]
          gcongr
          · exact hC₂' p
          · exact hC₁' p
      _ = C * (|φ n p - q p| + |Dφ n p - g p|) := by ring
  have hlim' : Tendsto (fun n => C * ∫ p in Ω, (|φ n p - q p| + |Dφ n p - g p|)) atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  have := ge_of_tendsto' hlim' hbound
  exact abs_nonpos_iff.mp this

/-- **Integration by parts against `W^{1,1}_0(Ω)`.** If `q ∈ W^{1,1}_0(Ω)` with gradient
`(g₁, g₂)`, then `∫_Ω (q ∂_xψ + g₁ψ) = ∫_Ω (q ∂_yψ + g₂ψ) = 0` for every `ψ ∈ C_c^∞(ℝ²)`: the
extension of `q` by zero has the weak gradient `(g₁, g₂) 1_Ω` on the whole plane. -/
theorem integral_W110_mul_eq_zero (hΩ : IsOpen Ω) {q g₁ g₂ : ℝ × ℝ → ℝ}
    {φ : ℕ → ℝ × ℝ → ℝ} (hq : IntegrableOn q Ω) (hg₁ : IntegrableOn g₁ Ω)
    (hg₂ : IntegrableOn g₂ Ω) (hφ : ∀ n, IsTestFn Ω (φ n))
    (hlim : Tendsto (fun n => ∫ p in Ω,
      (|φ n p - q p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|)) atTop (𝓝 0))
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ p in Ω, (q p * dx ψ p + g₁ p * ψ p) = 0 ∧ ∫ p in Ω, (q p * dy ψ p + g₂ p * ψ p) = 0 := by
  have hint : ∀ n, IntegrableOn (φ n) Ω := fun n =>
    ((hφ n).1.continuous.integrable_of_hasCompactSupport (hφ n).2.1).integrableOn
  have hintx : ∀ n, IntegrableOn (dx (φ n)) Ω := fun n =>
    ((contDiff_dx (hφ n).1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dx (hφ n).2.1)).integrableOn
  have hinty : ∀ n, IntegrableOn (dy (φ n)) Ω := fun n =>
    ((contDiff_dy (hφ n).1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dy (hφ n).2.1)).integrableOn
  have hzero : ∀ (v : ℝ × ℝ) n,
      ∫ p in Ω, (φ n p * fderiv ℝ ψ p v + fderiv ℝ (φ n) p v * ψ p) = 0 := by
    intro v n
    rw [setIntegral_eq_of_tsupport (hφ n).2.2 (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, fderiv_apply_eq_zero_of_notMem hx]; ring)]
    exact integral_fderiv_mul_add v (hφ n).1 hψ (Or.inl (hφ n).2.1)
  have hE : ∀ n, IntegrableOn (fun p =>
      |φ n p - q p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|) Ω := fun n =>
    (((hint n).sub hq).abs.add ((hintx n).sub hg₁).abs).add ((hinty n).sub hg₂).abs
  refine ⟨setIntegral_limit_eq_zero hψ.continuous (continuous_fderiv_apply hψ _) hψc
    (hasCompactSupport_dx hψc) hq hg₁ hint hintx (hzero _) ?_,
    setIntegral_limit_eq_zero hψ.continuous (continuous_fderiv_apply hψ _) hψc
    (hasCompactSupport_dy hψc) hq hg₂ hint hinty (hzero _) ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg fun p => by positivity) (fun n => integral_mono
        (((hint n).sub hq).abs.add ((hintx n).sub hg₁).abs) (hE n) fun p => ?_)
    have := abs_nonneg (dy (φ n) p - g₂ p)
    simp only; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg fun p => by positivity) (fun n => integral_mono
        (((hint n).sub hq).abs.add ((hinty n).sub hg₂).abs) (hE n) fun p => ?_)
    have := abs_nonneg (dx (φ n) p - g₁ p)
    simp only; linarith

theorem contDiff_kernelPoly (α β γ δ : ℝ) : ContDiff ℝ ∞ (kernelPoly α β γ δ) := by
  unfold kernelPoly; fun_prop

/-- `χ / P` is smooth if `P ≠ 0` on the support of `χ`. -/
theorem contDiff_div_of_tsupport {χ P : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P)
    (h : ∀ x ∈ tsupport χ, P x ≠ 0) : ContDiff ℝ ∞ (fun x => χ x / P x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.div hP.contDiffAt (h x hx)
  · have : (fun y => χ y / P y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem tsupport_div_subset (χ P : ℝ × ℝ → ℝ) :
    tsupport (fun x => χ x / P x) ⊆ tsupport χ :=
  closure_mono fun x hx => by
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h; apply hx; simp [h]

/-- The integral over `Ω` of `1_Ω F`, for `F` vanishing off `B`, over `B`. -/
theorem setIntegral_indicator_one_mul (hΩ : MeasurableSet Ω) {B : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ} (hF : ∀ x ∉ B, F x = 0) :
    ∫ p in B, Ω.indicator (fun _ => (1 : ℝ)) p * F p = ∫ p in Ω, F p := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hF x hx]),
    ← integral_indicator hΩ]
  congr 1
  funext p
  by_cases hp : p ∈ Ω <;> simp [hp]

/-- **A polynomial of `W^{1,1}_0(Ω)` vanishes on `∂Ω`**, when every boundary point of `Ω` is a
limit of interior points of its complement. -/
theorem kernelPoly_eq_zero_on_frontier (hΩ : IsOpen Ω)
    (hext : frontier Ω ⊆ closure (interior Ωᶜ)) {q : ℝ × ℝ → ℝ} (hq : MemW110 Ω q)
    {α β γ δ : ℝ} (hqP : q =ᵐ[volume.restrict Ω] kernelPoly α β γ δ) :
    ∀ z ∈ frontier Ω, kernelPoly α β γ δ z = 0 := by
  obtain ⟨hqi, g₁, g₂, hg₁, hg₂, φ, hφ, hlim⟩ := hq
  have hΩm := hΩ.measurableSet
  set P := kernelPoly α β γ δ with hPdef
  have hPs : ContDiff ℝ ∞ P := contDiff_kernelPoly α β γ δ
  have step1 := fun ψ (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) =>
    integral_W110_mul_eq_zero hΩ hqi hg₁ hg₂ hφ hlim hψ hψc
  -- the classical identity for `P` against a test function of `Ω`
  have hPint : ∀ (v : ℝ × ℝ) ψ, IsTestFn Ω ψ →
      ∫ p in Ω, (P p * fderiv ℝ ψ p v + fderiv ℝ P p v * ψ p) = 0 := by
    intro v ψ hψ
    rw [setIntegral_eq_of_tsupport hψ.2.2 (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, fderiv_apply_eq_zero_of_notMem hx]; ring)]
    exact integral_fderiv_mul_add v hPs hψ.1 (Or.inr hψ.2.1)
  have hcPv : ∀ v : ℝ × ℝ, Continuous fun x => fderiv ℝ P x v := continuous_fderiv_apply hPs
  -- the weak gradient of `q` is the gradient of `P`
  have hgP : ∀ (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ), IntegrableOn g Ω →
      (∀ ψ, IsTestFn Ω ψ → ∫ p in Ω, (q p * fderiv ℝ ψ p v + g p * ψ p) = 0) →
      g =ᵐ[volume.restrict Ω] fun x => fderiv ℝ P x v := by
    intro v g hg hgψ
    have hloc : LocallyIntegrableOn (fun x => g x - fderiv ℝ P x v) Ω :=
      hg.locallyIntegrableOn.sub ((hcPv v).continuousOn.locallyIntegrableOn hΩm)
    have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    · rw [EventuallyEq, ae_restrict_iff' hΩm]
      filter_upwards [hae] with x hx hxΩ
      exact sub_eq_zero.mp (hx hxΩ)
    · intro ψ hψs hψc hψΩ
      have hψt : IsTestFn Ω ψ := ⟨hψs, hψc, hψΩ⟩
      have cdψ := continuous_fderiv_apply hψs v
      obtain ⟨Cψ, hCψ⟩ := hψs.continuous.bounded_above_of_compact_support hψc
      obtain ⟨Cd, hCd⟩ := cdψ.bounded_above_of_compact_support (hψc.fderiv_apply (𝕜 := ℝ) v)
      have i1 : IntegrableOn (fun p => q p * fderiv ℝ ψ p v) Ω :=
        hqi.mul_bdd cdψ.aestronglyMeasurable (ae_of_all _ hCd)
      have i2 : IntegrableOn (fun p => g p * ψ p) Ω :=
        hg.mul_bdd hψs.continuous.aestronglyMeasurable (ae_of_all _ hCψ)
      have i3 : IntegrableOn (fun p => P p * fderiv ℝ ψ p v) Ω :=
        ((hPs.continuous.mul cdψ).integrable_of_hasCompactSupport
          ((hψc.fderiv_apply (𝕜 := ℝ) v).mul_left)).integrableOn
      have i4 : IntegrableOn (fun p => fderiv ℝ P p v * ψ p) Ω :=
        (((hcPv v).mul hψs.continuous).integrable_of_hasCompactSupport
          hψc.mul_left).integrableOn
      have e1 := hgψ ψ hψt
      have e2 := hPint v ψ hψt
      rw [integral_add i1 i2] at e1
      rw [integral_add i3 i4] at e2
      have e3 : ∫ p in Ω, q p * fderiv ℝ ψ p v = ∫ p in Ω, P p * fderiv ℝ ψ p v :=
        integral_congr_ae (hqP.mono fun x hx => by simp only [hx])
      rw [← setIntegral_eq_of_tsupport hψΩ (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])]
      have e4 : ∫ p in Ω, ψ p • (g p - fderiv ℝ P p v) =
          (∫ p in Ω, g p * ψ p) - ∫ p in Ω, fderiv ℝ P p v * ψ p := by
        refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (integral_sub i2 i4)
        simp only [smul_eq_mul]; ring
      rw [e4]
      linarith
  have hg₁P := hgP (1, 0) g₁ hg₁ (fun ψ hψ => (step1 ψ hψ.1 hψ.2.1).1)
  have hg₂P := hgP (0, 1) g₂ hg₂ (fun ψ hψ => (step1 ψ hψ.1 hψ.2.1).2)
  -- `∫_Ω ∂_i(Pψ) = 0` for every `ψ ∈ C_c^∞(ℝ²)`
  have step3 : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ p in Ω, (P p * fderiv ℝ ψ p (1, 0) + fderiv ℝ P p (1, 0) * ψ p) = 0 ∧
      ∫ p in Ω, (P p * fderiv ℝ ψ p (0, 1) + fderiv ℝ P p (0, 1) * ψ p) = 0 := by
    intro ψ hψ hψc
    obtain ⟨h1, h2⟩ := step1 ψ hψ hψc
    constructor
    · refine (integral_congr_ae ?_).trans h1
      filter_upwards [hqP, hg₁P] with x hx hgx
      simp only [dx, hx, hgx]
    · refine (integral_congr_ae ?_).trans h2
      filter_upwards [hqP, hg₂P] with x hx hgx
      simp only [dy, hx, hgx]
  -- suppose `P(z) ≠ 0` at a boundary point
  intro z hz
  by_contra hPz
  obtain ⟨ε, hε, hεP⟩ : ∃ ε > 0, ∀ x ∈ ball z ε, P x ≠ 0 :=
    Metric.eventually_nhds_iff_ball.mp (hPs.continuous.continuousAt.eventually_ne hPz)
  set B := ball z ε with hBdef
  -- every `χ ∈ C_c^∞(B)` is `Pψ`, so `∫_Ω ∂_iχ = 0`
  have step4 : ∀ χ, IsTestFn B χ → ∫ p in Ω, dx χ p = 0 ∧ ∫ p in Ω, dy χ p = 0 := by
    intro χ hχ
    set ψ : ℝ × ℝ → ℝ := fun x => χ x / P x with hψdef
    have hψs : ContDiff ℝ ∞ ψ :=
      contDiff_div_of_tsupport hχ.1 hPs (fun x hx => hεP x (hχ.2.2 hx))
    have hψc : HasCompactSupport ψ :=
      IsCompact.of_isClosed_subset hχ.2.1 (isClosed_tsupport _) (tsupport_div_subset χ P)
    have hPψ : (fun x => P x * ψ x) = χ := by
      funext x
      by_cases hx : χ x = 0
      · simp [hψdef, hx]
      · have hP : P x ≠ 0 := hεP x (hχ.2.2 (subset_tsupport _ hx))
        simp only [hψdef]
        field_simp
    have hd : ∀ (v x : ℝ × ℝ),
        fderiv ℝ χ x v = P x * fderiv ℝ ψ x v + fderiv ℝ P x v * ψ x := by
      intro v x
      rw [← hPψ, fderiv_fun_mul (hPs.differentiable (by simp) x) (hψs.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    obtain ⟨h1, h2⟩ := step3 ψ hψs hψc
    constructor
    · rw [← h1]
      exact integral_congr_ae (Eventually.of_forall fun x => hd (1, 0) x)
    · rw [← h2]
      exact integral_congr_ae (Eventually.of_forall fun x => hd (0, 1) x)
  -- so `1_Ω` has `TD² = 0` on `B`, and is a.e. a polynomial `Q` there
  set v : ℝ × ℝ → ℝ := Ω.indicator (fun _ => (1 : ℝ)) with hvdef
  have hvint : IntegrableOn v B :=
    (integrableOn_const (μ := volume) (s := B) (C := (1 : ℝ)) measure_ball_lt_top.ne).indicator hΩm
  have hFB : ∀ F : ℝ × ℝ → ℝ, tsupport F ⊆ B → ∫ p in B, v p * F p = ∫ p in Ω, F p :=
    fun F hF => setIntegral_indicator_one_mul hΩm
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hF h)))
  have hvTD : TD2VanishesOn B v := by
    intro χ hχ
    have hxx := isTestFn_dx (isTestFn_dx hχ)
    have hyy := isTestFn_dy (isTestFn_dy hχ)
    constructor
    · rw [hFB _ (isTestFn_dx (isTestFn_dy hχ)).2.2]
      exact (step4 _ (isTestFn_dy hχ)).1
    · have hts : tsupport (fun p => dx (dx χ) p - dy (dy χ) p) ⊆ B := by
        refine (closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union
          (isClosed_tsupport _))).trans (union_subset hxx.2.2 hyy.2.2)
        by_contra hn
        simp only [mem_union, not_or] at hn
        apply hx
        simp [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]
      rw [hFB _ hts, integral_sub
        (hxx.1.continuous.integrable_of_hasCompactSupport hxx.2.1).integrableOn
        (hyy.1.continuous.integrable_of_hasCompactSupport hyy.2.1).integrableOn,
        (step4 _ (isTestFn_dx hχ)).1, (step4 _ (isTestFn_dy hχ)).2, sub_zero]
  obtain ⟨a, b, c, d, hv⟩ := exists_ae_eq_kernelPoly isOpen_ball
    ((convex_ball z ε).isConnected (nonempty_ball.mpr hε)) hvint hvTD
  set Q := kernelPoly a b c d
  have hQc := continuous_kernelPoly a b c d
  -- `Q = 1` at a point of `Ω ∩ B` and `Q = 0` at a point of `B` outside `Ω`
  obtain ⟨x₁, hx₁Ω, hx₁B⟩ : ∃ x ∈ Ω, x ∈ B := by
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hz.1 ε hε
    exact ⟨x, hx, by rw [hBdef, mem_ball, dist_comm]; exact hd⟩
  obtain ⟨x₂, hx₂Ω, hx₂B⟩ : ∃ x ∈ interior Ωᶜ, x ∈ B := by
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp (hext hz) ε hε
    exact ⟨x, hx, by rw [hBdef, mem_ball, dist_comm]; exact hd⟩
  have hQ1 : Q x₁ = 1 := by
    have hU : IsOpen (Ω ∩ B) := hΩ.inter isOpen_ball
    have hae : (fun _ => (1 : ℝ)) =ᵐ[volume.restrict (Ω ∩ B)] Q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hv,
        ae_restrict_mem hU.measurableSet] with x hx hxm
      rw [← hx]
      simp [hvdef, hxm.1]
    exact (Measure.eqOn_open_of_ae_eq hae hU continuousOn_const hQc.continuousOn
      ⟨hx₁Ω, hx₁B⟩).symm
  have hQ0 : Q x₂ = 0 := by
    have hU : IsOpen (interior Ωᶜ ∩ B) := isOpen_interior.inter isOpen_ball
    have hae : (fun _ => (0 : ℝ)) =ᵐ[volume.restrict (interior Ωᶜ ∩ B)] Q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hv,
        ae_restrict_mem hU.measurableSet] with x hx hxm
      rw [← hx]
      have : x ∉ Ω := interior_subset hxm.1
      simp [hvdef, this]
    exact (Measure.eqOn_open_of_ae_eq hae hU continuousOn_const hQc.continuousOn
      ⟨hx₂Ω, hx₂B⟩).symm
  -- by the intermediate value theorem `Q` takes values in `(1/4, 3/4)` on an open set
  obtain ⟨c₀, hc₀B, hc₀⟩ : ∃ c ∈ B, Q c = 1 / 2 := by
    have := (convex_ball z ε).isPreconnected.intermediate_value hx₂B hx₁B hQc.continuousOn
    exact this (show (1 / 2 : ℝ) ∈ Icc (Q x₂) (Q x₁) from
      ⟨by rw [hQ0]; norm_num, by rw [hQ1]; norm_num⟩)
  set W := B ∩ Q ⁻¹' Ioo (1 / 4) (3 / 4)
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_Ioo.preimage hQc)
  have hae : ∀ᵐ x ∂volume.restrict W, False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hv,
      ae_restrict_mem hWo.measurableSet] with x hx hxW
    have h := hxW.2
    simp only [mem_preimage, mem_Ioo] at h
    rw [← hx] at h
    by_cases hxΩ : x ∈ Ω <;> simp [hvdef, hxΩ] at h <;> norm_num at h
  have hW0 : volume W = 0 := by
    have := ae_iff.mp hae
    simpa using this
  exact (hWo.measure_pos volume ⟨c₀, hc₀B, by
    show Q c₀ ∈ Ioo _ _; rw [hc₀]; norm_num⟩).ne' hW0

end CrowdCollision
