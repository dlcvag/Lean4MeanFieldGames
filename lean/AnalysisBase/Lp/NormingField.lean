/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualitySigmaFinite

/-!
# A norming field for pairs of `L¹` functions with the Euclidean norm

On a σ-finite measure space let `G ∈ L¹(μ)²` and let `S` be a linear subspace of `L¹(μ)²`, where
a pair `f = (f₁, f₂)` has the Euclidean norm `∫ √(f₁² + f₂²) dμ`. `exists_norming_field` gives a
field `Z = (Z₁, Z₂)` with `|Z| ≤ 1` almost everywhere that annihilates `S` and whose pairing with
`G` is the Euclidean distance of `G` to `S`. This is the Hahn–Banach theorem on `L¹/closure S`
combined with the `L¹`–`L^∞` duality, for the Euclidean norm of `ℝ²` (the dual of `L¹(μ; ℝ²)`
is `L^∞(μ; ℝ²)` with the Euclidean norm). It is proved without a quotient and without a closure:

* the Euclidean `L¹` seminorm `euclL1 f = ∫ √(f₁² + f₂²)` on `L¹ × L¹` is sublinear, and the
  real Hahn–Banach theorem (`exists_extension_of_le_sublinear`) extends the functional
  `s + t G ↦ t d` of `S ⊕ ℝ G`, with `d = inf_{s ∈ S} euclL1 (G + s)`, to a linear `Λ ≤ euclL1`
  (the infimum over `S` is the distance to its closure);
* the two partial functionals `Λ (·, 0)` and `Λ (0, ·)` are bounded on `L¹`, so
  `AnalysisBase.Lp.exists_representer_of_sigmaFinite` represents them by `Z₁` and `Z₂`, and the
  Euclidean bound `|Z| ≤ 1` is recovered by testing `Λ` against `w (r - 1)⁺ r⁻¹ Z`, where
  `r = |Z|` and `w > 0` is integrable.
-/

noncomputable section

namespace AnalysisBase.Lp

open MeasureTheory
open scoped ENNReal

section EuclL1

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Euclidean `L¹` seminorm `∫ √(f₁² + f₂²)` of a pair of `L¹` classes. -/
def euclL1 (f : Lp ℝ 1 μ × Lp ℝ 1 μ) : ℝ := ∫ x, √((f.1 x) ^ 2 + (f.2 x) ^ 2) ∂μ

theorem sqrt_sq_add_sq_le_abs_add_abs (a b : ℝ) : √(a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  calc √(a ^ 2 + b ^ 2) ≤ √((|a| + |b|) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b])
    _ = |a| + |b| := Real.sqrt_sq (by positivity)

theorem euclL1_integrand_integrable {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => √(f x ^ 2 + g x ^ 2)) μ := by
  refine (hf.abs.add hg.abs).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hf.aestronglyMeasurable.pow 2).add (hg.aestronglyMeasurable.pow 2))
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_sq_add_sq_le_abs_add_abs _ _

theorem euclL1_integrable (f : Lp ℝ 1 μ × Lp ℝ 1 μ) :
    Integrable (fun x => √((f.1 x) ^ 2 + (f.2 x) ^ 2)) μ :=
  euclL1_integrand_integrable (L1.integrable_coeFn f.1) (L1.integrable_coeFn f.2)

theorem euclL1_nonneg (f : Lp ℝ 1 μ × Lp ℝ 1 μ) : 0 ≤ euclL1 f :=
  integral_nonneg fun _ => Real.sqrt_nonneg _

theorem euclL1_smul {c : ℝ} (hc : 0 < c) (f : Lp ℝ 1 μ × Lp ℝ 1 μ) :
    euclL1 (c • f) = c * euclL1 f := by
  unfold euclL1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f.1, Lp.coeFn_smul c f.2] with x h1 h2
  simp only [Prod.smul_fst, Prod.smul_snd, h1, h2, Pi.smul_apply, smul_eq_mul]
  rw [show (c * f.1 x) ^ 2 + (c * f.2 x) ^ 2 = c ^ 2 * (f.1 x ^ 2 + f.2 x ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

theorem euclL1_neg (f : Lp ℝ 1 μ × Lp ℝ 1 μ) : euclL1 (-f) = euclL1 f := by
  unfold euclL1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg f.1, Lp.coeFn_neg f.2] with x h1 h2
  simp only [Prod.fst_neg, Prod.snd_neg, h1, h2, Pi.neg_apply]
  congr 1
  ring

theorem sqrt_add_le_add_sqrt (a b c d : ℝ) :
    √((a + c) ^ 2 + (b + d) ^ 2) ≤ √(a ^ 2 + b ^ 2) + √(c ^ 2 + d ^ 2) := by
  have hs := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
  have ht := Real.sqrt_nonneg (c ^ 2 + d ^ 2)
  have h1 := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have h2 := Real.sq_sqrt (add_nonneg (sq_nonneg c) (sq_nonneg d))
  have hcs : a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_mul (add_nonneg (sq_nonneg a) (sq_nonneg b))]
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)])
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem euclL1_add (f g : Lp ℝ 1 μ × Lp ℝ 1 μ) : euclL1 (f + g) ≤ euclL1 f + euclL1 g := by
  unfold euclL1
  rw [← integral_add (euclL1_integrable f) (euclL1_integrable g)]
  refine integral_mono_ae (euclL1_integrable (f + g)) ((euclL1_integrable f).add
    (euclL1_integrable g)) ?_
  filter_upwards [Lp.coeFn_add f.1 g.1, Lp.coeFn_add f.2 g.2] with x h1 h2
  simp only [Prod.fst_add, Prod.snd_add, h1, h2, Pi.add_apply]
  exact sqrt_add_le_add_sqrt _ _ _ _

theorem euclL1_fst_zero (f : Lp ℝ 1 μ) : euclL1 ((f, 0) : Lp ℝ 1 μ × Lp ℝ 1 μ) = ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  unfold euclL1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x h
  change √(f x ^ 2 + ((0 : Lp ℝ 1 μ) : α → ℝ) x ^ 2) = ‖f x‖
  rw [h, Pi.zero_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

theorem euclL1_snd_zero (f : Lp ℝ 1 μ) : euclL1 ((0, f) : Lp ℝ 1 μ × Lp ℝ 1 μ) = ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  unfold euclL1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x h
  change √(((0 : Lp ℝ 1 μ) : α → ℝ) x ^ 2 + f x ^ 2) = ‖f x‖
  rw [h, Pi.zero_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

end EuclL1

section Norming

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Hahn–Banach step: a linear functional on `L¹ × L¹` dominated by the Euclidean seminorm,
vanishing on `S`, and equal to `d = inf_{s ∈ S} euclL1 (G + s)` at `G`. -/
theorem exists_functional (S : Submodule ℝ (Lp ℝ 1 μ × Lp ℝ 1 μ)) (G : Lp ℝ 1 μ × Lp ℝ 1 μ) :
    ∃ Λ : (Lp ℝ 1 μ × Lp ℝ 1 μ) →ₗ[ℝ] ℝ, (∀ x, Λ x ≤ euclL1 x) ∧ (∀ s ∈ S, Λ s = 0) ∧
      Λ G = ⨅ s : S, euclL1 (G + (s : Lp ℝ 1 μ × Lp ℝ 1 μ)) := by
  set d : ℝ := ⨅ s : S, euclL1 (G + (s : Lp ℝ 1 μ × Lp ℝ 1 μ)) with hd
  have hbdd : BddBelow (Set.range fun s : S => euclL1 (G + (s : Lp ℝ 1 μ × Lp ℝ 1 μ))) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact euclL1_nonneg _⟩
  have hd0 : 0 ≤ d := le_ciInf fun s => euclL1_nonneg _
  have hdle : ∀ s ∈ S, d ≤ euclL1 (G + s) := fun s hs => ciInf_le hbdd ⟨s, hs⟩
  by_cases hG : G ∈ S
  · refine ⟨0, fun x => by simpa using euclL1_nonneg x, fun s _ => rfl, ?_⟩
    have h1 : d ≤ euclL1 (G + -G) := hdle _ (S.neg_mem hG)
    have h0 : euclL1 (0 : Lp ℝ 1 μ × Lp ℝ 1 μ) = 0 := by
      unfold euclL1
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x h
      change √(((0 : Lp ℝ 1 μ) : α → ℝ) x ^ 2 + ((0 : Lp ℝ 1 μ) : α → ℝ) x ^ 2) = 0
      rw [h]
      simp
    rw [add_neg_cancel, h0] at h1
    simp [le_antisymm h1 hd0]
  · set f₀ : (Lp ℝ 1 μ × Lp ℝ 1 μ) →ₗ.[ℝ] ℝ := (0 : (Lp ℝ 1 μ × Lp ℝ 1 μ) →ₗ[ℝ] ℝ).toPMap S
    have hG' : G ∉ f₀.domain := hG
    set f := f₀.supSpanSingleton G d hG' with hf
    have hle : ∀ x : f.domain, f x ≤ euclL1 (x : Lp ℝ 1 μ × Lp ℝ 1 μ) := by
      rintro ⟨z, hz⟩
      rcases Submodule.mem_sup.1 hz with ⟨x', hx', y', hy', rfl⟩
      rcases Submodule.mem_span_singleton.1 hy' with ⟨r, rfl⟩
      have hx'S : x' ∈ S := hx'
      have key : f ⟨x' + r • G, hz⟩ = r * d := by
        have := LinearPMap.supSpanSingleton_apply_mk f₀ G d hG' x' hx' r
        exact this.trans (by simp [f₀])
      change f ⟨x' + r • G, hz⟩ ≤ euclL1 (x' + r • G)
      rw [key]
      rcases lt_trichotomy r 0 with hr | hr | hr
      · nlinarith [euclL1_nonneg (x' + r • G)]
      · subst hr
        simpa using euclL1_nonneg x'
      · have e : x' + r • G = r • (r⁻¹ • x' + G) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        rw [e, euclL1_smul hr]
        have := hdle (r⁻¹ • x') (S.smul_mem _ hx'S)
        rw [add_comm] at this
        exact mul_le_mul_of_nonneg_left this hr.le
    obtain ⟨Λ, hΛf, hΛle⟩ := exists_extension_of_le_sublinear f euclL1
      (fun c hc x => euclL1_smul hc x) euclL1_add hle
    refine ⟨Λ, hΛle, fun s hs => ?_, ?_⟩
    · have := hΛf ⟨s + (0 : ℝ) • G, Submodule.mem_sup.2 ⟨s, hs, (0 : ℝ) • G,
        Submodule.mem_span_singleton.2 ⟨0, rfl⟩, rfl⟩⟩
      have h2 := LinearPMap.supSpanSingleton_apply_mk f₀ G d hG' s hs 0
      simp only [zero_smul, add_zero] at this h2
      rw [this]
      exact h2.trans (by simp [f₀])
    · have := hΛf ⟨(1 : ℝ) • G, Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨1, rfl⟩)⟩
      have h2 := LinearPMap.supSpanSingleton_apply_smul_self f₀ d hG' (1 : ℝ)
      simp only [one_smul] at this h2
      rw [this]
      exact h2.trans (by simp)

end Norming

section Field

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

omit [SigmaFinite μ] in
private theorem ae_bound_of_memLp_top {f : α → ℝ} (h : MemLp f ∞ μ) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have hfin : eLpNormEssSup f μ ≠ ⊤ := by
    have := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at this
    · exact this.ne
    · exact h.aestronglyMeasurable
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hx

/-- **Norming field for pairs of `L¹` functions.** For a linear subspace `S` of `L¹(μ)²` and
`G ∈ L¹(μ)²` there is a field `Z = (Z₁, Z₂)` with `|Z| ≤ 1` a.e., annihilating `S`, whose pairing
with `G` is the Euclidean distance of `G` to `S`: for every `ε > 0` some `s ∈ S` has
`∫ |G + s| ≤ ∫ Z · G + ε`, where `|·|` is the Euclidean norm of `ℝ²`. -/
theorem exists_norming_field (S : Submodule ℝ (Lp ℝ 1 μ × Lp ℝ 1 μ)) (G : Lp ℝ 1 μ × Lp ℝ 1 μ) :
    ∃ Z₁ Z₂ : α → ℝ, AEStronglyMeasurable Z₁ μ ∧ AEStronglyMeasurable Z₂ μ ∧
      (∀ᵐ x ∂μ, Z₁ x ^ 2 + Z₂ x ^ 2 ≤ 1) ∧
      (∀ s ∈ S, ∫ x, (Z₁ x * s.1 x + Z₂ x * s.2 x) ∂μ = 0) ∧
      ∀ ε > 0, ∃ s ∈ S, ∫ x, √(((G + s).1 x) ^ 2 + ((G + s).2 x) ^ 2) ∂μ ≤
        ∫ x, (Z₁ x * G.1 x + Z₂ x * G.2 x) ∂μ + ε := by
  obtain ⟨Λ, hΛle, hΛS, hΛG⟩ := exists_functional S G
  have habs : ∀ x, |Λ x| ≤ euclL1 x := fun x => by
    rw [abs_le]
    refine ⟨?_, hΛle x⟩
    have := hΛle (-x)
    rw [map_neg, euclL1_neg] at this
    linarith
  let Λ₁ : Lp ℝ 1 μ →L[ℝ] ℝ := LinearMap.mkContinuous (Λ.comp (LinearMap.inl ℝ _ _)) 1
    (fun f => by
      have := habs (f, 0)
      rw [euclL1_fst_zero] at this
      simpa using this)
  let Λ₂ : Lp ℝ 1 μ →L[ℝ] ℝ := LinearMap.mkContinuous (Λ.comp (LinearMap.inr ℝ _ _)) 1
    (fun f => by
      have := habs (0, f)
      rw [euclL1_snd_zero] at this
      simpa using this)
  obtain ⟨g₁, -, hg₁, -⟩ := AnalysisBase.Lp.exists_representer_of_sigmaFinite
    (p := 1) (q := ∞) (by simp) Λ₁
  obtain ⟨g₂, -, hg₂, -⟩ := AnalysisBase.Lp.exists_representer_of_sigmaFinite
    (p := 1) (q := ∞) (by simp) Λ₂
  have i1 : ∀ f : Lp ℝ 1 μ, Integrable (fun x => g₁ x * f x) μ := fun f =>
    Integrable.mul_of_top_right (L1.integrable_coeFn f) (Lp.memLp g₁)
  have i2 : ∀ f : Lp ℝ 1 μ, Integrable (fun x => g₂ x * f x) μ := fun f =>
    Integrable.mul_of_top_right (L1.integrable_coeFn f) (Lp.memLp g₂)
  have hΛ : ∀ f : Lp ℝ 1 μ × Lp ℝ 1 μ,
      Λ f = ∫ x, (g₁ x * f.1 x + g₂ x * f.2 x) ∂μ := by
    intro f
    have hf : f = (f.1, 0) + (0, f.2) := by ext <;> simp
    rw [integral_add (i1 f.1) (i2 f.2), ← hg₁, ← hg₂]
    conv_lhs => rw [hf, map_add]
    rfl
  have hMeas1 : AEStronglyMeasurable (g₁ : α → ℝ) μ := Lp.aestronglyMeasurable g₁
  have hMeas2 : AEStronglyMeasurable (g₂ : α → ℝ) μ := Lp.aestronglyMeasurable g₂
  have hbound : ∀ᵐ x ∂μ, g₁ x ^ 2 + g₂ x ^ 2 ≤ 1 := by
    obtain ⟨C₁, hC₁⟩ := ae_bound_of_memLp_top (Lp.memLp g₁)
    obtain ⟨C₂, hC₂⟩ := ae_bound_of_memLp_top (Lp.memLp g₂)
    obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ
      (ε := 1) one_ne_zero
    set W : α → ℝ := fun x => (w x : ℝ) with hW
    have hWint : Integrable W μ :=
      by
        have := integrable_toReal_of_lintegral_ne_top (f := fun x => (w x : ℝ≥0∞))
          hwm.coe_nnreal_ennreal.aemeasurable (hwint.trans ENNReal.one_lt_top).ne
        simpa [hW] using this
    have hWpos : ∀ x, 0 < W x := fun x => by simpa [hW] using hwpos x
    set r : α → ℝ := fun x => √(g₁ x ^ 2 + g₂ x ^ 2) with hr
    set u : α → ℝ := fun x => max (r x - 1) 0 / r x with hu
    have hr0 : ∀ x, 0 ≤ r x := fun x => Real.sqrt_nonneg _
    have hr2 : ∀ x, r x ^ 2 = g₁ x ^ 2 + g₂ x ^ 2 := fun x =>
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hu0 : ∀ x, 0 ≤ u x := fun x => div_nonneg (le_max_right _ _) (hr0 x)
    have hu1 : ∀ x, u x ≤ 1 := fun x => by
      rcases (hr0 x).eq_or_lt with h | h
      · simp [hu, ← h]
      · rw [hu]
        simp only
        rw [div_le_one h]
        exact max_le (by linarith) (hr0 x)
    have hur : ∀ x, u x * r x = max (r x - 1) 0 := fun x => by
      rcases (hr0 x).eq_or_lt with h | h
      · simp [← h]
      · simp only [hu]
        field_simp
    have huMeas : AEStronglyMeasurable u μ := by
      have hm : Measurable (fun p : ℝ × ℝ => max (√(p.1 ^ 2 + p.2 ^ 2) - 1) 0 /
          √(p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
      exact (hm.comp_aemeasurable
        (hMeas1.aemeasurable.prodMk hMeas2.aemeasurable)).aestronglyMeasurable
    have hma : Integrable (fun x => W x * (u x * g₁ x)) μ :=
      hWint.mul_bdd (huMeas.mul hMeas1) (c := C₁) (by
        filter_upwards [hC₁] with x hx
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hu0 x)]
        calc u x * ‖g₁ x‖ ≤ 1 * ‖g₁ x‖ := by gcongr; exact hu1 x
          _ ≤ C₁ := by simpa using hx)
    have hmb : Integrable (fun x => W x * (u x * g₂ x)) μ :=
      hWint.mul_bdd (huMeas.mul hMeas2) (c := C₂) (by
        filter_upwards [hC₂] with x hx
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hu0 x)]
        calc u x * ‖g₂ x‖ ≤ 1 * ‖g₂ x‖ := by gcongr; exact hu1 x
          _ ≤ C₂ := by simpa using hx)
    set F : Lp ℝ 1 μ × Lp ℝ 1 μ := (hma.toL1 _, hmb.toL1 _) with hF
    have hF1 : (F.1 : α → ℝ) =ᵐ[μ] fun x => W x * (u x * g₁ x) := hma.coeFn_toL1
    have hF2 : (F.2 : α → ℝ) =ᵐ[μ] fun x => W x * (u x * g₂ x) := hmb.coeFn_toL1
    have hle := hΛle F
    rw [hΛ F] at hle
    unfold euclL1 at hle
    -- the two integrands
    set F1 : α → ℝ := fun x => W x * u x * r x ^ 2 with hF1def
    set F2 : α → ℝ := fun x => W x * u x * r x with hF2def
    have e1 : (fun x => g₁ x * F.1 x + g₂ x * F.2 x) =ᵐ[μ] F1 := by
      filter_upwards [hF1, hF2] with x h1 h2
      rw [h1, h2, hF1def]
      simp only
      rw [hr2]
      ring
    have e2 : (fun x => √(F.1 x ^ 2 + F.2 x ^ 2)) =ᵐ[μ] F2 := by
      filter_upwards [hF1, hF2] with x h1 h2
      rw [h1, h2, hF2def]
      simp only
      have : (W x * (u x * g₁ x)) ^ 2 + (W x * (u x * g₂ x)) ^ 2 =
          (W x * u x) ^ 2 * r x ^ 2 := by rw [hr2]; ring
      rw [this, ← mul_pow, Real.sqrt_sq (mul_nonneg (mul_nonneg (hWpos x).le (hu0 x)) (hr0 x))]
    rw [integral_congr_ae e1, integral_congr_ae e2] at hle
    have iF1 : Integrable F1 μ := ((i1 F.1).add (i2 F.2)).congr e1
    have iF2 : Integrable F2 μ := (euclL1_integrable F).congr e2
    have hle' : ∫ x, F1 x ∂μ ≤ ∫ x, F2 x ∂μ := hle
    set H : α → ℝ := fun x => W x * (max (r x - 1) 0) ^ 2 with hH
    have hHeq : ∀ x, H x = F1 x - F2 x := fun x => by
      have h1 : F1 x - F2 x = W x * (u x * r x) * (r x - 1) := by rw [hF1def, hF2def]; ring
      rw [h1, hur, hH]
      simp only
      rcases le_total (r x - 1) 0 with h | h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring
    have iH : Integrable H μ := by
      have : H = fun x => F1 x - F2 x := funext hHeq
      rw [this]
      exact iF1.sub iF2
    have hH0 : ∀ x, 0 ≤ H x := fun x => mul_nonneg (hWpos x).le (sq_nonneg _)
    have hHint : ∫ x, H x ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg hH0)
      have : H = fun x => F1 x - F2 x := funext hHeq
      rw [this, integral_sub iF1 iF2]
      linarith
    have hHae : H =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hH0 iH).1 hHint
    filter_upwards [hHae] with x hx
    have hx' : W x * (max (r x - 1) 0) ^ 2 = 0 := hx
    have hm : max (r x - 1) 0 = 0 := by
      rcases mul_eq_zero.1 hx' with h | h
      · exact absurd h (hWpos x).ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    have hr1 : r x ≤ 1 := by
      have := le_max_left (r x - 1) 0
      rw [hm] at this
      linarith
    rw [← hr2]
    nlinarith [hr0 x]
  refine ⟨g₁, g₂, hMeas1, hMeas2, hbound, fun s hs => ?_, fun ε hε => ?_⟩
  · rw [← hΛ s]
    exact hΛS s hs
  · have hlt : (⨅ s : S, euclL1 (G + (s : Lp ℝ 1 μ × Lp ℝ 1 μ))) <
        (⨅ s : S, euclL1 (G + (s : Lp ℝ 1 μ × Lp ℝ 1 μ))) + ε := by linarith
    obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨s, s.2, ?_⟩
    rw [← hΛ G, hΛG]
    exact hs.le

end Field

end AnalysisBase.Lp
