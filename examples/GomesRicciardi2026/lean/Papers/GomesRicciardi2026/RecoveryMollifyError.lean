/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryMollify

/-!
# Step 2 of the recovery lemma: the error of the mollified inequality (packet P7, paper 1597-1622)

Record: `docs/proposals/GR-RECOVERY-2.md`.

The error term of `mollified_inequality` is
`∫ (H(x,ḡ(w)) - H̄(w.2, ḡ(w))) ρ(z-w) dw` (`u:convolution-error`, 1597-1612). Here it is bounded as
the paper does:

* `fold_holder_error`: `|H(x,p) - H(fold y, p)| ≤ C_H (1+|p|)^θ (√N ε)^ς` for `x ∈ Ω`, `|x-y|_∞ ≤ ε`
  (`item6.5`, the fold fixes `Ω̄` and is `1`-Lipschitz; `√N` converts the sup norm of the carrier to
  the Euclidean norm of `vnorm`);
* `rpow_average_le`: `∫ X^s k ≤ (∫ X k)^s` for `0 < s ≤ 1`, `X ≥ 1`, `k` a probability density
  (the paper's Hölder step with exponents `r/θ`, `r/(r-θ)`, 1620, in the form of Jensen's inequality
  for `t ↦ t^s`, with the tangent line of `t^s`);
* `error_integral_le`: `|err| ≤ C_H (√N ε)^ς (K_ρ ∫ (1+|ḡ|)^r)^{θ/r}`, `K_ρ ≥ sup ρ`;
* `error_bound_bump`: with `ρ` the bump kernel, `K_ρ = c/ε^{N+1}`, the bound is
  `ω(ε) = C ε^{ς - θ(N+1)/r} (∫ (1+|ḡ|)^r)^{θ/r}`, the paper's `ω(ε)` of 1613 (its `L^r` norm
  to the power `θ`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff
open AnalysisBase.Domains (boxFold boxFoldSign boxInterfaces expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ}

theorem vnorm_nonneg (p : Point N) : 0 ≤ vnorm p := Real.sqrt_nonneg _

theorem continuous_vnorm : Continuous (vnorm : Point N → ℝ) := by
  unfold vnorm dotProduct
  fun_prop

/-- The fold of a point of the expanded box off the interfaces lies in the open middle box. -/
theorem boxFold_mem_boxOpen {a b : Point N} {y : Point N} (hy : y ∈ expandedBox a b)
    (hint : y ∉ boxInterfaces a b) : boxFold a b y ∈ boxOpen a b := by
  intro i _
  have h1 := hy i (mem_univ i)
  have h2 : y i ≠ a i ∧ y i ≠ b i := by
    refine ⟨fun h => hint ?_, fun h => hint ?_⟩
    · exact mem_iUnion.2 ⟨i, Or.inl h⟩
    · exact mem_iUnion.2 ⟨i, Or.inr h⟩
  change AnalysisBase.Domains.fold1D (a i) (b i) (y i) ∈ Ioo (a i) (b i)
  unfold AnalysisBase.Domains.fold1D
  rcases lt_or_ge (y i) (a i) with h | h
  · simp only [h, ite_true]
    constructor <;> linarith [h1.1]
  · have h3 : ¬ y i < a i := not_lt.2 h
    rcases le_or_gt (y i) (b i) with h' | h'
    · simp only [h3, h', ite_false, ite_true]
      exact ⟨lt_of_le_of_ne h (Ne.symm h2.1), lt_of_le_of_ne h' h2.2⟩
    · have h4 : ¬ y i ≤ b i := not_le.2 h'
      simp only [h3, h4, ite_false]
      constructor <;> linarith [h1.2]

/-- **The Hölder error of the fold** (`item6.5` on `Ω`, transported by the fold): for `x ∈ Ω`,
`fold y ∈ Ω` and `|x - y|_∞ ≤ ε`, `|H(x,p) - H̄(y,p)| ≤ C_H (1+|p|)^θ (√N ε)^ς`. -/
theorem fold_holder_error {a b : Point N} (hab : ∀ i, a i < b i) {H : Point N → Point N → ℝ}
    {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {x y : Point N} (hx : x ∈ boxOpen a b) (hy : boxFold a b y ∈ boxOpen a b) {ε : ℝ}
    (hxy : ‖x - y‖ ≤ ε) (p : Point N) :
    |H x p - foldHam a b H y p| ≤ CH * (1 + vnorm p) ^ θ * (Real.sqrt N * ε) ^ ς := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hxy
  have h0 := hH x hx _ hy p
  have hxI : x ∈ Icc a b := AnalysisBase.Domains.boxOpen_subset_Icc a b hx
  have hcomp : ∀ i, |(x - boxFold a b y) i| ≤ ε := fun i => by
    have hfx : boxFold a b x i = x i := by rw [AnalysisBase.Domains.boxFold_of_mem_Icc hxI]
    have h1 := AnalysisBase.Domains.abs_fold1D_sub_le (hab i).le (x i) (y i)
    have h2 : |x i - y i| ≤ ε := by
      have := norm_le_pi_norm (x - y) i
      simpa [Real.norm_eq_abs] using this.trans hxy
    simp only [Pi.sub_apply]
    calc |x i - boxFold a b y i| = |boxFold a b x i - boxFold a b y i| := by rw [hfx]
      _ ≤ |x i - y i| := h1
      _ ≤ ε := h2
  have hv : vnorm (x - boxFold a b y) ≤ Real.sqrt N * ε := by
    refine (vnorm_le_sqrt_of_abs_le hcomp).trans (le_of_eq ?_)
    rw [← sq, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]
  have hv0 : 0 ≤ vnorm (x - boxFold a b y) := Real.sqrt_nonneg _
  refine h0.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv0 hv hς.le) ?_
  exact mul_nonneg hCH (Real.rpow_nonneg (by linarith [vnorm_nonneg p]) _)

/-- **Jensen for `t ↦ t^s`** against a probability density: for `X ≥ 1`, `0 < s ≤ 1`,
`∫ X^s k ≤ (∫ X k)^s` (the Hölder step of the paper, 1620, with exponents `1/s` and `1/(1-s)`;
proved with the tangent line of `t^s` at `∫ X k`). -/
theorem rpow_average_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {X k : α → ℝ}
    (hX : ∀ w, 1 ≤ X w) (hk0 : ∀ w, 0 ≤ k w) (hk1 : ∫ w, k w ∂μ = 1) (hki : Integrable k μ)
    (hXk : Integrable (fun w => X w * k w) μ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ w, X w ^ s * k w ∂μ ≤ (∫ w, X w * k w ∂μ) ^ s := by
  set I := ∫ w, X w * k w ∂μ with hIdef
  have hI : 1 ≤ I := by
    calc (1 : ℝ) = ∫ w, k w ∂μ := hk1.symm
      _ ≤ I := integral_mono hki hXk (fun w => by nlinarith [hX w, hk0 w])
  have hIpos : 0 < I := by linarith
  have hpt : ∀ w, X w ^ s * k w ≤ s * I ^ (s - 1) * (X w * k w) + (1 - s) * I ^ s * k w := by
    intro w
    have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := s) (w₂ := 1 - s)
      (p₁ := X w / I) (p₂ := 1) hs0.le (by linarith) (div_nonneg (by linarith [hX w]) hIpos.le)
      zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, Real.div_rpow (by linarith [hX w]) hIpos.le] at hw
    have hIs : 0 < I ^ s := Real.rpow_pos_of_pos hIpos _
    have e1 : X w ^ s = I ^ s * (X w ^ s / I ^ s) := by field_simp
    have e2 : I ^ s * (X w / I) = I ^ (s - 1) * X w := by
      rw [Real.rpow_sub_one hIpos.ne']; field_simp
    calc X w ^ s * k w = I ^ s * (X w ^ s / I ^ s) * k w := by rw [← e1]
      _ ≤ I ^ s * (s * (X w / I) + (1 - s) * 1) * k w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hIs.le) (hk0 w)
      _ = (s * (I ^ s * (X w / I)) + (1 - s) * I ^ s) * k w := by ring
      _ = (s * (I ^ (s - 1) * X w) + (1 - s) * I ^ s) * k w := by rw [e2]
      _ = s * I ^ (s - 1) * (X w * k w) + (1 - s) * I ^ s * k w := by ring
  have hint : Integrable (fun w => s * I ^ (s - 1) * (X w * k w) + (1 - s) * I ^ s * k w) μ :=
    (hXk.const_mul _).add (hki.const_mul _)
  have h1 : ∫ w, X w ^ s * k w ∂μ ≤
      ∫ w, (s * I ^ (s - 1) * (X w * k w) + (1 - s) * I ^ s * k w) ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun w =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hX w]) _) (hk0 w)) hint
      (Eventually.of_forall hpt)
  refine h1.trans (le_of_eq ?_)
  rw [integral_add (hXk.const_mul _) (hki.const_mul _), integral_const_mul, integral_const_mul,
    hk1, ← hIdef]
  have : I ^ (s - 1) * I = I ^ s := by
    rw [← Real.rpow_add_one hIpos.ne']; ring_nf
  calc s * I ^ (s - 1) * I + (1 - s) * I ^ s * 1 = s * (I ^ (s - 1) * I) + (1 - s) * I ^ s := by
        ring
    _ = I ^ s := by rw [this]; ring


theorem volume_ae_not_interface (a b : Point N) :
    ∀ᵐ w ∂(volume : Measure (SpaceTime N)), w.2 ∉ boxInterfaces a b := by
  have hnull : volume {w : SpaceTime N | w.2 ∈ boxInterfaces a b} = 0 := by
    have : {w : SpaceTime N | w.2 ∈ boxInterfaces a b} =
        (univ : Set ℝ) ×ˢ boxInterfaces a b := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, AnalysisBase.Domains.volume_boxInterfaces,
      mul_zero]
  exact measure_eq_zero_iff_ae_notMem.1 hnull

/-- **The error integral for an arbitrary comparison function `Φ`**: `error_integral_le` with
`H(z.2,·)` replaced by `Φ`, whose pointwise Hölder bound against the reflected Hamiltonian is the
hypothesis `hΦ`. -/
theorem error_integral_le_phi {a b : Point N} {H : Point N → Point N → ℝ} {Φ : Point N → ℝ}
    {CH θ ς r : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    {T' : ℝ} {gb : SpaceTime N → Point N}
    (hgm : AEStronglyMeasurable gb (cylMeasure (expLo a b) (expHi a b) T'))
    (hG : Integrable (fun w => (1 + vnorm (gb w)) ^ r) (cylMeasure (expLo a b) (expHi a b) T'))
    {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε) {Kρ : ℝ} (hK : ∀ x, ρ x ≤ Kρ)
    {z : SpaceTime N}
    (hΦ : ∀ w' : Point N, ‖z.2 - w'‖ ≤ ε → boxFold a b w' ∈ boxOpen a b → ∀ ξ : Point N,
      |Φ ξ - foldHam a b H w' ξ| ≤ CH * (1 + vnorm ξ) ^ θ * (Real.sqrt N * ε) ^ ς)
    (hz : Metric.closedBall z ε ⊆ cylinder (expLo a b) (expHi a b) T') :
    |∫ w, (Φ (gb w) - foldHam a b H w.2 (gb w)) * ρ (z - w)
        ∂(cylMeasure (expLo a b) (expHi a b) T')| ≤
      CH * (Real.sqrt N * ε) ^ ς *
        (Kρ * ∫ w, (1 + vnorm (gb w)) ^ r ∂(cylMeasure (expLo a b) (expHi a b) T')) ^ (θ / r) := by
  set μ := cylMeasure (expLo a b) (expHi a b) T' with hμ
  have hr : 0 < r := hθ.trans_le hθr
  have hξ := contDiff_shiftKernel hρ.smooth z
  have hξc := hasCompactSupport_shiftKernel hρ.tsupport_sub z
  have hk0 : ∀ w, 0 ≤ ρ (z - w) := fun w => hρ.nonneg _
  have hkm : Continuous fun w => ρ (z - w) := hξ.continuous
  have hk1 : ∫ w, ρ (z - w) ∂μ = 1 := integral_shiftKernel_restrict hρ (fun w hw => hz hw)
  have hki : Integrable (fun w => ρ (z - w)) μ :=
    (hkm.integrable_of_hasCompactSupport hξc).integrableOn
  have hKk0 : 0 ≤ Kρ := (hρ.nonneg 0).trans (hK 0)
  have hXm : AEStronglyMeasurable (fun w => (1 + vnorm (gb w)) ^ r) μ := hG.aestronglyMeasurable
  have hvm : AEStronglyMeasurable (fun w => (1 + vnorm (gb w)) ^ θ) μ :=
    ((continuous_const.add continuous_vnorm).rpow_const
      (fun _ => Or.inr hθ.le)).comp_aestronglyMeasurable hgm
  have hX1 : ∀ w, 1 ≤ (1 + vnorm (gb w)) ^ r := fun w =>
    Real.one_le_rpow (by linarith [vnorm_nonneg (gb w)]) hr.le
  have hXk : Integrable (fun w => (1 + vnorm (gb w)) ^ r * ρ (z - w)) μ := by
    refine Integrable.mono' (hG.const_mul Kρ) (hXm.mul hkm.aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hX1 w]) (hk0 w))]
    nlinarith [hK (z - w), hX1 w]
  have hθX : ∀ w, (1 + vnorm (gb w)) ^ θ = ((1 + vnorm (gb w)) ^ r) ^ (θ / r) := fun w => by
    rw [← Real.rpow_mul (by linarith [vnorm_nonneg (gb w)]), mul_div_cancel₀ _ hr.ne']
  have hGθ : Integrable (fun w => (1 + vnorm (gb w)) ^ θ * ρ (z - w)) μ := by
    refine Integrable.mono' (hXk.add hki) (hvm.mul hkm.aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    have h1 : (1 + vnorm (gb w)) ^ θ ≤ (1 + vnorm (gb w)) ^ r :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [vnorm_nonneg (gb w)]) hθr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (by linarith [vnorm_nonneg (gb w)]) _) (hk0 w))]
    change _ ≤ (1 + vnorm (gb w)) ^ r * ρ (z - w) + ρ (z - w)
    nlinarith [hk0 w, hX1 w]
  have hint : Integrable (fun w => CH * (Real.sqrt N * ε) ^ ς *
      ((1 + vnorm (gb w)) ^ θ * ρ (z - w))) μ := hGθ.const_mul _
  have hae : ∀ᵐ w ∂μ, ‖(Φ (gb w) - foldHam a b H w.2 (gb w)) * ρ (z - w)‖ ≤
      CH * (Real.sqrt N * ε) ^ ς * ((1 + vnorm (gb w)) ^ θ * ρ (z - w)) := by
    have h1 : ∀ᵐ w ∂μ, w ∈ cylinder (expLo a b) (expHi a b) T' :=
      ae_restrict_mem (measurableSet_cylinder _ _ _)
    have h2 : ∀ᵐ w ∂μ, w.2 ∉ boxInterfaces a b := ae_restrict_of_ae (volume_ae_not_interface a b)
    filter_upwards [h1, h2] with w hw1 hw2
    by_cases hball : w ∈ Metric.closedBall z ε
    · have hxy : ‖z.2 - w.2‖ ≤ ε := by
        have := hball
        rw [Metric.mem_closedBall, Prod.dist_eq] at this
        have h3 := (le_max_right _ _).trans this
        rwa [dist_eq_norm, norm_sub_rev] at h3
      have hy := boxFold_mem_boxOpen (a := a) (b := b) hw1.2 hw2
      have h4 := hΦ w.2 hxy hy (gb w)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hk0 w)]
      calc |Φ (gb w) - foldHam a b H w.2 (gb w)| * ρ (z - w)
          ≤ (CH * (1 + vnorm (gb w)) ^ θ * (Real.sqrt N * ε) ^ ς) * ρ (z - w) :=
            mul_le_mul_of_nonneg_right h4 (hk0 w)
        _ = CH * (Real.sqrt N * ε) ^ ς * ((1 + vnorm (gb w)) ^ θ * ρ (z - w)) := by ring
    · rw [kernel_vanishes_outside hρ.tsupport_sub z w hball]
      simp
  have h5 := norm_integral_le_of_norm_le hint hae
  rw [Real.norm_eq_abs] at h5
  refine h5.trans ?_
  rw [integral_const_mul]
  have hav := rpow_average_le (μ := μ) hX1 hk0 hk1 hki hXk (s := θ / r) (div_pos hθ hr)
    ((div_le_one hr).2 hθr)
  have hconv : (∫ w, (1 + vnorm (gb w)) ^ θ * ρ (z - w) ∂μ) =
      ∫ w, ((1 + vnorm (gb w)) ^ r) ^ (θ / r) * ρ (z - w) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun w => by simp only [hθX w])
  have hI : (∫ w, (1 + vnorm (gb w)) ^ r * ρ (z - w) ∂μ) ≤
      Kρ * ∫ w, (1 + vnorm (gb w)) ^ r ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hXk (hG.const_mul Kρ) (fun w => ?_)
    nlinarith [hK (z - w), hX1 w]
  have hI0 : 0 ≤ ∫ w, (1 + vnorm (gb w)) ^ r * ρ (z - w) ∂μ :=
    integral_nonneg fun w => mul_nonneg (by linarith [hX1 w]) (hk0 w)
  have hpos : 0 ≤ CH * (Real.sqrt N * ε) ^ ς :=
    mul_nonneg hCH (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hρ.pos.le) _)
  refine mul_le_mul_of_nonneg_left ?_ hpos
  rw [hconv]
  exact hav.trans (Real.rpow_le_rpow hI0 hI (div_pos hθ hr).le)

/-- **The error integral** (`u:convolution-error`, paper 1597-1620): with `ρ ≤ K_ρ`,
`|∫ (H(x,ḡ(w)) - H̄(w.2,ḡ(w))) ρ(z-w) dw| ≤ C_H (√N ε)^ς (K_ρ ∫ (1+|ḡ|)^r)^{θ/r}`
(`x = z.2 ∈ Ω`, `closedBall z ε` inside the extension domain, `0 < θ ≤ r`). -/
theorem error_integral_le {a b : Point N} (hab : ∀ i, a i < b i) {H : Point N → Point N → ℝ}
    {CH θ ς r : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {T' : ℝ} {gb : SpaceTime N → Point N}
    (hgm : AEStronglyMeasurable gb (cylMeasure (expLo a b) (expHi a b) T'))
    (hG : Integrable (fun w => (1 + vnorm (gb w)) ^ r) (cylMeasure (expLo a b) (expHi a b) T'))
    {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε) {Kρ : ℝ} (hK : ∀ x, ρ x ≤ Kρ)
    {z : SpaceTime N} (hx : z.2 ∈ boxOpen a b)
    (hz : Metric.closedBall z ε ⊆ cylinder (expLo a b) (expHi a b) T') :
    |∫ w, (H z.2 (gb w) - foldHam a b H w.2 (gb w)) * ρ (z - w)
        ∂(cylMeasure (expLo a b) (expHi a b) T')| ≤
      CH * (Real.sqrt N * ε) ^ ς *
        (Kρ * ∫ w, (1 + vnorm (gb w)) ^ r ∂(cylMeasure (expLo a b) (expHi a b) T')) ^ (θ / r) :=
  error_integral_le_phi (Φ := H z.2) hCH hθ hθr hς hgm hG hρ hK
    (fun _ hxy hy ξ => fold_holder_error hab hCH hς hH hx hy hxy ξ) hz


theorem finrank_spaceTime (N : ℕ) : Module.finrank ℝ (SpaceTime N) = N + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  ring

/-- **The error bound with the bump kernel for an arbitrary comparison function `Φ`**:
`error_bound_bump` with `H(z.2,·)` replaced by `Φ` (hypothesis `hΦ`, as in
`error_integral_le_phi`). -/
theorem error_bound_bump_phi {a b : Point N} {H : Point N → Point N → ℝ} {Φ : Point N → ℝ}
    {CH θ ς r : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    {T' : ℝ} {gb : SpaceTime N → Point N}
    (hgm : AEStronglyMeasurable gb (cylMeasure (expLo a b) (expHi a b) T'))
    (hG : Integrable (fun w => (1 + vnorm (gb w)) ^ r) (cylMeasure (expLo a b) (expHi a b) T'))
    {ε : ℝ} (hε : 0 < ε) {z : SpaceTime N}
    (hΦ : ∀ w' : Point N, ‖z.2 - w'‖ ≤ ε → boxFold a b w' ∈ boxOpen a b → ∀ ξ : Point N,
      |Φ ξ - foldHam a b H w' ξ| ≤ CH * (1 + vnorm ξ) ^ θ * (Real.sqrt N * ε) ^ ς)
    (hz : Metric.closedBall z ε ⊆ cylinder (expLo a b) (expHi a b) T') :
    |∫ w, (Φ (gb w) - foldHam a b H w.2 (gb w)) *
        AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε (z - w)
        ∂(cylMeasure (expLo a b) (expHi a b) T')| ≤
      CH * Real.sqrt N ^ ς * AnalysisBase.Lp.bumpConst (volume : Measure (SpaceTime N)) ^ (θ / r) *
        ε ^ (ς - θ * ((N : ℝ) + 1) / r) *
        (∫ w, (1 + vnorm (gb w)) ^ r ∂(cylMeasure (expLo a b) (expHi a b) T')) ^ (θ / r) := by
  have hr : 0 < r := hθ.trans_le hθr
  have hmain := error_integral_le_phi hCH hθ hθr hς hgm hG (isKernel_bumpKernel (N := N) ε hε)
    (fun x => AnalysisBase.Lp.bumpKernel_le (volume : Measure (SpaceTime N)) ε hε x) hΦ hz
  refine hmain.trans (le_of_eq ?_)
  rw [finrank_spaceTime]
  set Λ := ∫ w, (1 + vnorm (gb w)) ^ r ∂(cylMeasure (expLo a b) (expHi a b) T') with hΛ
  have hΛ0 : 0 ≤ Λ :=
    integral_nonneg fun w => Real.rpow_nonneg (by linarith [vnorm_nonneg (gb w)]) _
  have hKc := AnalysisBase.Lp.bumpConst_pos (volume : Measure (SpaceTime N))
  set Kc := AnalysisBase.Lp.bumpConst (volume : Measure (SpaceTime N))
  have hεd : 0 < ε ^ (N + 1) := pow_pos hε _
  have e1 : (Real.sqrt N * ε) ^ ς = Real.sqrt N ^ ς * ε ^ ς :=
    Real.mul_rpow (Real.sqrt_nonneg _) hε.le
  have e2 : (Kc / ε ^ (N + 1) * Λ) ^ (θ / r) =
      Kc ^ (θ / r) * Λ ^ (θ / r) * (ε ^ (((N : ℝ) + 1) * (θ / r)))⁻¹ := by
    rw [div_mul_eq_mul_div, Real.div_rpow (mul_nonneg hKc.le hΛ0) hεd.le, Real.mul_rpow hKc.le hΛ0,
      ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    push_cast
    rw [div_eq_mul_inv]
  have e3 : ε ^ (ς - θ * ((N : ℝ) + 1) / r) = ε ^ ς * (ε ^ (((N : ℝ) + 1) * (θ / r)))⁻¹ := by
    rw [Real.rpow_sub hε, div_eq_mul_inv]
    congr 3
    ring
  rw [e1, e2, e3]
  ring

/-- **The error bound with the bump kernel: the paper's `ω(ε)`** (1613-1622). With
`ρ = bumpKernel ε` (so `ρ ≤ c/ε^{N+1}`), `0 < θ ≤ r`:
`|err| ≤ C_H (√N)^ς c^{θ/r} · ε^{ς - θ(N+1)/r} · (∫ (1+|ḡ|)^r)^{θ/r}`.
The exponent `ς - θ(N+1)/r` is positive exactly when `θ(N+1) < rς` (`HypothesisHolder`). -/
theorem error_bound_bump {a b : Point N} (hab : ∀ i, a i < b i) {H : Point N → Point N → ℝ}
    {CH θ ς r : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {T' : ℝ} {gb : SpaceTime N → Point N}
    (hgm : AEStronglyMeasurable gb (cylMeasure (expLo a b) (expHi a b) T'))
    (hG : Integrable (fun w => (1 + vnorm (gb w)) ^ r) (cylMeasure (expLo a b) (expHi a b) T'))
    {ε : ℝ} (hε : 0 < ε) {z : SpaceTime N} (hx : z.2 ∈ boxOpen a b)
    (hz : Metric.closedBall z ε ⊆ cylinder (expLo a b) (expHi a b) T') :
    |∫ w, (H z.2 (gb w) - foldHam a b H w.2 (gb w)) *
        AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε (z - w)
        ∂(cylMeasure (expLo a b) (expHi a b) T')| ≤
      CH * Real.sqrt N ^ ς * AnalysisBase.Lp.bumpConst (volume : Measure (SpaceTime N)) ^ (θ / r) *
        ε ^ (ς - θ * ((N : ℝ) + 1) / r) *
        (∫ w, (1 + vnorm (gb w)) ^ r ∂(cylMeasure (expLo a b) (expHi a b) T')) ^ (θ / r) :=
  error_bound_bump_phi (Φ := H z.2) hCH hθ hθr hς hgm hG hε
    (fun _ hxy hy ξ => fold_holder_error hab hCH hς hH hx hy hxy ξ) hz

end GomesRicciardiChallenge

end
