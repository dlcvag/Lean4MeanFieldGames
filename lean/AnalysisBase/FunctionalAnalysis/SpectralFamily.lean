/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.PositiveOperators
import AnalysisBase.FunctionalAnalysis.SelfAdjointOrderHelpers
import AnalysisBase.FunctionalAnalysis.PositivePartProjection

/-!
# Spectral families of bounded self-adjoint operators

Following Friedman, *Foundations of Modern Analysis* (Dover 1982), Sections 6.6–6.7 (pp. 224–229),
for bounded linear operators on a Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`, expressed via
`RCLike 𝕜`):

* `SpectralFamily`: structure encoding a spectral family (resolution of the identity) supported in
  `[m, M]` (Friedman, §6.7, p. 226): a monotone, strongly left-continuous family of orthogonal
  projections with `E λ = 0` for `λ < m` and `E λ = 1` for `λ > M`.
* `norm_le_of_selfAdjoint_bounds`: Problem 6.6.4 (p. 225), if `T` is self-adjoint and
  `-η • 1 ≤ T ≤ η • 1` with `η ≥ 0`, then `‖T‖ ≤ η`.
* `orthogonalProjection_ker_sub_selfAdjoint_sq_eq`: Lemma 6.6.5 (p. 224), properties of the
  orthogonal projection `P` onto `ker (A - B)` for commuting self-adjoint `A`, `B` with `A² = B²`.
* `exists_spectralFamily_of_isSelfAdjoint`: existence part of Theorem 6.7.2 (pp. 227–229),
  constructing the spectral family `{E_λ}` of a bounded self-adjoint operator `A` with lower and
  upper bounds `m`, `M`, together with commutativity with the commutant of `A`, existence of strong
  right limits, and the interval sandwich estimate `λ E(Δ) ≤ A E(Δ) ≤ μ E(Δ)`.

Problem 6.6.4 is in `SelfAdjointOrderHelpers`, and Lemma 6.6.5 and the positive-part projection of
Lemma 6.6.6 are in `PositivePartProjection`; both are imported here.
-/

open scoped InnerProductSpace Topology
open Filter Set

namespace AnalysisBase.FunctionalAnalysis

/-! ## 1. Spectral family (resolution of the identity), Friedman §6.7 (p. 226) -/

/-- A **spectral family** (or **resolution of the identity**) supported in `[m, M]` on a Hilbert
space `H` over `𝕜` (`ℝ` or `ℂ`), following Friedman, *Foundations of Modern Analysis*, §6.7
(p. 226):
- each `E λ` is an orthogonal projection (`IsStarProjection`);
- `E` is monotone increasing in the Loewner order (`E λ ≤ E μ` for `λ ≤ μ`);
- `E` is strongly continuous from the left (`E λ x → E μ x` as `λ ↗ μ` for every `x ∈ H`);
- `E λ = 0` for `λ < m` and `E λ = 1` for `λ > M`. -/
structure SpectralFamily (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (m M : ℝ) where
  /-- The family of bounded operators `E λ` for `λ ∈ ℝ`. -/
  proj : ℝ → H →L[𝕜] H
  /-- Each `E λ` is an orthogonal projection. -/
  isStarProjection : ∀ lam : ℝ, IsStarProjection (proj lam)
  /-- Monotonicity in the Loewner order: `E λ ≤ E μ` whenever `λ ≤ μ`. -/
  mono : Monotone proj
  /-- Strong continuity from the left: `E λ x → E μ x` as `λ ↗ μ` for all `x ∈ H`. -/
  tendsto_left : ∀ (μ : ℝ) (x : H), Tendsto (fun lam => proj lam x) (𝓝[<] μ) (𝓝 (proj μ x))
  /-- `E λ = 0` for `λ < m`. -/
  eq_zero_of_lt : ∀ lam : ℝ, lam < m → proj lam = 0
  /-- `E λ = 1` for `λ > M`. -/
  eq_one_of_gt : ∀ lam : ℝ, M < lam → proj lam = 1

namespace SpectralFamily

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {m M : ℝ}

instance : CoeFun (SpectralFamily 𝕜 H m M) (fun _ => ℝ → H →L[𝕜] H) :=
  ⟨SpectralFamily.proj⟩

/-- By strong left-continuity and `E λ = 0` for `λ < m`, we have `E m = 0`. -/
theorem apply_left_eq_zero (E : SpectralFamily 𝕜 H m M) : E m = 0 := by
  ext x
  have h1 : Tendsto (fun lam => E lam x) (𝓝[<] m) (𝓝 (E m x)) := E.tendsto_left m x
  have h2 : Tendsto (fun lam => E lam x) (𝓝[<] m) (𝓝 (0 : H)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    simp [E.eq_zero_of_lt lam hlam]
  exact tendsto_nhds_unique h1 h2

/-- For `λ ≤ μ`, `E μ * E λ = E λ` and `E λ * E μ = E λ`. -/
theorem mul_eq_of_le (E : SpectralFamily 𝕜 H m M) {lam μ : ℝ} (h : lam ≤ μ) :
    E μ * E lam = E lam ∧ E lam * E μ = E lam :=
  mul_eq_of_isStarProjection_le (E.isStarProjection lam) (E.isStarProjection μ) (E.mono h)

/-- Any two projections `E λ` and `E μ` in a spectral family commute. -/
theorem commute (E : SpectralFamily 𝕜 H m M) (lam μ : ℝ) : Commute (E lam) (E μ) := by
  rcases le_total lam μ with h | h
  · rw [Commute, SemiconjBy, (E.mul_eq_of_le h).2, (E.mul_eq_of_le h).1]
  · rw [Commute, SemiconjBy, (E.mul_eq_of_le h).1, (E.mul_eq_of_le h).2]

/-- For `λ ≤ μ`, the increment `E μ - E λ` is an orthogonal projection. -/
theorem isStarProjection_sub (E : SpectralFamily 𝕜 H m M) {lam μ : ℝ} (h : lam ≤ μ) :
    IsStarProjection (E μ - E lam) := by
  refine ⟨?_, (E.isStarProjection μ).isSelfAdjoint.sub (E.isStarProjection lam).isSelfAdjoint⟩
  rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, (E.isStarProjection μ).isIdempotentElem.eq,
    (E.isStarProjection lam).isIdempotentElem.eq, (E.mul_eq_of_le h).1, (E.mul_eq_of_le h).2]
  abel

/-- Increments over disjoint intervals `a ≤ b ≤ c ≤ d` are mutually orthogonal:
`(E b - E a) * (E d - E c) = 0`. -/
theorem sub_mul_sub_eq_zero (E : SpectralFamily 𝕜 H m M) {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (E b - E a) * (E d - E c) = 0 := by
  rw [sub_mul, mul_sub, mul_sub,
    (E.mul_eq_of_le (hbc.trans hcd)).2, (E.mul_eq_of_le hbc).2,
    (E.mul_eq_of_le (hab.trans (hbc.trans hcd))).2, (E.mul_eq_of_le (hab.trans hbc)).2]
  abel

end SpectralFamily

/-! ## 4. Existence part of Theorem 6.7.2 (Friedman, pp. 227–229) -/

/-- **Friedman, Theorem 6.7.2, existence part (pp. 227–229)**:
Every bounded self-adjoint operator `A` on a Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`) with lower
and upper bounds `m`, `M` (meaning `m * ‖x‖² ≤ re ⟪A x, x⟫ ≤ M * ‖x‖²` for all `x ∈ H`) admits a
spectral family `E : SpectralFamily 𝕜 H m M` such that:
1. every bounded operator commuting with `A` commutes with every `E λ`;
2. strong right limits `lim_{λ ↘ μ} E λ x` exist for all `μ ∈ ℝ` and `x ∈ H`;
3. for every `λ ≤ μ`, `λ • (E μ - E λ) ≤ A * (E μ - E λ) ≤ μ • (E μ - E λ)` (eq. (6.7.4)).

(The integral representation `A = ∫_m^{M+ε} λ dE_λ` is proved in `SpectralIntegral.lean`.) -/
theorem exists_spectralFamily_of_isSelfAdjoint {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {m M : ℝ}
    (hm : ∀ x : H, m * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜)
    (hM : ∀ x : H, RCLike.re ⟪A x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2) :
    ∃ E : SpectralFamily 𝕜 H m M,
      (∀ D : H →L[𝕜] H, Commute D A → ∀ lam : ℝ, Commute D (E lam)) ∧
      (∀ (μ : ℝ) (x : H), ∃ y : H, Tendsto (fun lam => E lam x) (𝓝[>] μ) (𝓝 y)) ∧
      (∀ {lam μ : ℝ}, lam ≤ μ →
        ((lam : 𝕜) • (E μ - E lam) ≤ A * (E μ - E lam) ∧
          A * (E μ - E lam) ≤ (μ : 𝕜) • (E μ - E lam))) := by
  have hshift_sa : ∀ lam : ℝ, IsSelfAdjoint (A - (lam : 𝕜) • (1 : H →L[𝕜] H)) :=
    fun lam => hA.sub (isSelfAdjoint_ofReal_smul_one lam)
  choose Eplus hEplus_spec using fun lam : ℝ => exists_posPart_projection (hshift_sa lam)
  let Efun : ℝ → H →L[𝕜] H := fun lam => 1 - Eplus lam
  have hE_proj : ∀ lam : ℝ, IsStarProjection (Efun lam) :=
    fun lam => isStarProjection_one_sub (hEplus_spec lam).1
  have hE_comm : ∀ D : H →L[𝕜] H, Commute D A → ∀ lam : ℝ, Commute D (Efun lam) := by
    intro D hDA lam
    have hDshift : Commute D (A - (lam : 𝕜) • (1 : H →L[𝕜] H)) :=
      hDA.sub_right ((Commute.one_right D).smul_right _)
    exact (Commute.one_right D).sub_right ((hEplus_spec lam).2.1 D hDshift)
  have hEE : ∀ lam μ : ℝ, Commute (Efun lam) (Efun μ) :=
    fun lam μ => hE_comm (Efun lam) (hE_comm A (Commute.refl A) lam).symm μ
  have hAE : ∀ lam : ℝ, Commute A (Efun lam) :=
    fun lam => hE_comm A (Commute.refl A) lam
  -- Key positivity inequalities (6.7.3):
  -- `((A - λ I) E_λ) ≤ 0` and `(A - μ I)(I - E_μ) ≥ 0`.
  have h673_le : ∀ lam : ℝ, (-((A - (lam : 𝕜) • (1 : H →L[𝕜] H)) * Efun lam)).IsPositive :=
    fun lam => (hEplus_spec lam).2.2.2.1
  have h673_ge : ∀ μ : ℝ, ((A - (μ : 𝕜) • (1 : H →L[𝕜] H)) * (1 - Efun μ)).IsPositive := by
    intro μ
    have h1sub : 1 - Efun μ = Eplus μ := by dsimp only [Efun]; abel
    rw [h1sub]
    exact (hEplus_spec μ).2.2.1
  -- (ii) Monotonicity: `E_λ ≤ E_μ` for `λ ≤ μ`.
  have hmono : Monotone Efun := by
    intro lam μ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    -- Show `P = E_λ (1 - E_μ) = 0`.
    let P := Efun lam * (1 - Efun μ)
    have hEP : Efun lam * P = P := by
      dsimp only [P]
      rw [← mul_assoc, (hE_proj lam).isIdempotentElem.eq]
    have h1EP : (1 - Efun μ) * P = P := by
      dsimp only [P]
      rw [← mul_assoc, ((Commute.one_left (Efun lam)).sub_left (hEE μ lam)).eq, mul_assoc,
        (isStarProjection_one_sub (hE_proj μ)).isIdempotentElem.eq]
    have hP0 : P = 0 := by
      ext x
      let y := P x
      have hy1 : Efun lam y = y := by
        simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun U => U x) hEP
      have hy2 : (1 - Efun μ) y = y := by
        simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun U => U x) h1EP
      have h1 : RCLike.re ⟪(A - (lam : 𝕜) • (1 : H →L[𝕜] H)) y, y⟫_𝕜 ≤ 0 := by
        have hnn := (h673_le lam).re_inner_nonneg_left y
        rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, hy1,
          inner_neg_left, map_neg] at hnn
        linarith
      have h2 : 0 ≤ RCLike.re ⟪(A - (μ : 𝕜) • (1 : H →L[𝕜] H)) y, y⟫_𝕜 := by
        have hnn := (h673_ge μ).re_inner_nonneg_left y
        rwa [ContinuousLinearMap.mul_apply, hy2] at hnn
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub,
        re_inner_ofReal_smul_one] at h1 h2
      have hnorm0 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖]
      have : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
      exact norm_eq_zero.mp this
    have hmul : Efun μ * Efun lam = Efun lam := by
      rw [(hEE μ lam).eq]
      have : Efun lam - Efun lam * Efun μ = 0 := by
        simpa only [P, mul_sub, mul_one] using hP0
      exact (sub_eq_zero.mp this).symm
    exact isStarProjection_le_of_mul_eq (hE_proj lam) (hE_proj μ) hmul
  -- Sandwich estimate (6.7.4): for `lam ≤ μ`, `lam • E(Δ) ≤ A * E(Δ) ≤ μ • E(Δ)`.
  have h674 : ∀ {lam μ : ℝ}, lam ≤ μ →
      (lam : 𝕜) • (Efun μ - Efun lam) ≤ A * (Efun μ - Efun lam) ∧
        A * (Efun μ - Efun lam) ≤ (μ : 𝕜) • (Efun μ - Efun lam) := by
    intro lam μ hle
    let Δ := Efun μ - Efun lam
    have hΔ_proj : IsStarProjection Δ := by
      have hmul := mul_eq_of_isStarProjection_le (hE_proj lam) (hE_proj μ) (hmono hle)
      refine ⟨?_, (hE_proj μ).isSelfAdjoint.sub (hE_proj lam).isSelfAdjoint⟩
      dsimp only [Δ]
      rw [IsIdempotentElem, sub_mul, mul_sub (Efun μ), mul_sub (Efun lam),
        (hE_proj μ).isIdempotentElem.eq, (hE_proj lam).isIdempotentElem.eq, hmul.1, hmul.2]
      abel
    have hΔ_pos : Δ.IsPositive := isPositive_of_isStarProjection hΔ_proj
    have hmul_le := mul_eq_of_isStarProjection_le (hE_proj lam) (hE_proj μ) (hmono hle)
    have hEμΔ : Efun μ * Δ = Δ := by
      dsimp only [Δ]; rw [mul_sub, (hE_proj μ).isIdempotentElem.eq, hmul_le.1]
    have h1ElamΔ : (1 - Efun lam) * Δ = Δ := by
      dsimp only [Δ]
      rw [sub_mul, one_mul, mul_sub, hmul_le.2, (hE_proj lam).isIdempotentElem.eq]
      abel
    have hcomm_Δ : ∀ T : H →L[𝕜] H, Commute T (Efun μ) → Commute T (Efun lam) → Commute T Δ :=
      fun T h1 h2 => h1.sub_right h2
    have hAΔ : Commute A Δ := hcomm_Δ A (hAE μ) (hAE lam)
    constructor
    · rw [ContinuousLinearMap.le_def]
      have heq : A * Δ - (lam : 𝕜) • Δ =
          ((A - (lam : 𝕜) • (1 : H →L[𝕜] H)) * (1 - Efun lam)) * Δ := by
        rw [mul_assoc, h1ElamΔ, sub_mul, smul_mul_assoc, one_mul]
      rw [heq]
      refine isPositive_mul_of_commute (h673_ge lam) hΔ_pos ?_
      have hc1 : Commute (A - (lam : 𝕜) • (1 : H →L[𝕜] H)) Δ :=
        hAΔ.sub_left ((Commute.one_left Δ).smul_left _)
      have hc2 : Commute (1 - Efun lam) Δ :=
        (Commute.one_left Δ).sub_left ((hEE lam μ).sub_right (Commute.refl _))
      exact hc1.mul_left hc2
    · rw [ContinuousLinearMap.le_def]
      have heq : (μ : 𝕜) • Δ - A * Δ =
          (-((A - (μ : 𝕜) • (1 : H →L[𝕜] H)) * Efun μ)) * Δ := by
        rw [neg_mul, mul_assoc, hEμΔ, sub_mul, smul_mul_assoc, one_mul, neg_sub]
      rw [heq]
      refine isPositive_mul_of_commute (h673_le μ) hΔ_pos ?_
      have hc1 : Commute (A - (μ : 𝕜) • (1 : H →L[𝕜] H)) Δ :=
        hAΔ.sub_left ((Commute.one_left Δ).smul_left _)
      have hc2 : Commute (Efun μ) Δ := (Commute.refl _).sub_right (hEE μ lam)
      exact (hc1.mul_left hc2).neg_left
  -- Helper: strong limits from the left and from the right exist.
  have hnorm_diff_sq : ∀ {a b : ℝ} (hab : a ≤ b) (x : H),
      ‖Efun b x - Efun a x‖ ^ 2 = RCLike.re ⟪Efun b x, x⟫_𝕜 - RCLike.re ⟪Efun a x, x⟫_𝕜 := by
    intro a b hab x
    have hmul := mul_eq_of_isStarProjection_le (hE_proj a) (hE_proj b) (hmono hab)
    have hsub_proj : IsStarProjection (Efun b - Efun a) := by
      refine ⟨?_, (hE_proj b).isSelfAdjoint.sub (hE_proj a).isSelfAdjoint⟩
      rw [IsIdempotentElem, sub_mul, mul_sub (Efun b), mul_sub (Efun a),
        (hE_proj b).isIdempotentElem.eq, (hE_proj a).isIdempotentElem.eq, hmul.1, hmul.2]
      abel
    have h1 := re_inner_sq_self hsub_proj.isSelfAdjoint x
    rw [sq, hsub_proj.isIdempotentElem.eq, ContinuousLinearMap.sub_apply, inner_sub_left,
      map_sub] at h1
    exact h1.symm
  have hre_bdd : ∀ (lam : ℝ) (x : H), 0 ≤ RCLike.re ⟪Efun lam x, x⟫_𝕜 ∧
      RCLike.re ⟪Efun lam x, x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
    intro lam x
    constructor
    · exact (isPositive_of_isStarProjection (hE_proj lam)).re_inner_nonneg_left x
    · have hle1 : Efun lam ≤ 1 := by
        rw [ContinuousLinearMap.le_def]
        exact isPositive_of_isStarProjection (isStarProjection_one_sub (hE_proj lam))
      simpa only [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq] using
        re_inner_le_of_le hle1 x
  have hexists_left : ∀ (μ : ℝ) (x : H),
      ∃ y : H, Tendsto (fun lam => Efun lam x) (𝓝[<] μ) (𝓝 y) := by
    intro μ x
    let g : ℝ → ℝ := fun lam => RCLike.re ⟪Efun lam x, x⟫_𝕜
    have hg_mono : Monotone g := fun a b hab => re_inner_le_of_le (hmono hab) x
    let S_vals : Set ℝ := g '' Iio μ
    have hS_ne : S_vals.Nonempty := ⟨g (μ - 1), μ - 1, show μ - 1 < μ by linarith, rfl⟩
    have hS_bdd : BddAbove S_vals := ⟨‖x‖ ^ 2, by rintro _ ⟨lam, _, rfl⟩; exact (hre_bdd lam x).2⟩
    have hcauchy : Cauchy (Filter.map (fun lam => Efun lam x) (𝓝[<] μ)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨_, ⟨lam₀, hlam₀, rfl⟩, hgt⟩ :=
        exists_lt_of_lt_csSup hS_ne (show sSup S_vals - ε ^ 2 / 2 < sSup S_vals by
          have : 0 < ε ^ 2 / 2 := by positivity
          linarith)
      refine ⟨(fun lam => Efun lam x) '' Ioo lam₀ μ,
        Filter.image_mem_map (Ioo_mem_nhdsLT hlam₀), ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [dist_eq_norm]
      have hga : g a ≤ sSup S_vals := le_csSup hS_bdd ⟨a, ha.2, rfl⟩
      have hgb : g b ≤ sSup S_vals := le_csSup hS_bdd ⟨b, hb.2, rfl⟩
      have hga_lo : g lam₀ ≤ g a := hg_mono ha.1.le
      have hgb_lo : g lam₀ ≤ g b := hg_mono hb.1.le
      have hsq : ‖Efun a x - Efun b x‖ ^ 2 < ε ^ 2 := by
        rcases le_total a b with hab | hba
        · rw [norm_sub_rev, hnorm_diff_sq hab x]
          dsimp only [g] at hga_lo hgb hgt
          nlinarith
        · rw [hnorm_diff_sq hba x]
          dsimp only [g] at hgb_lo hga hgt
          nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
    exact cauchy_iff_exists_le_nhds.mp hcauchy
  have hexists_right : ∀ (μ : ℝ) (x : H),
      ∃ y : H, Tendsto (fun lam => Efun lam x) (𝓝[>] μ) (𝓝 y) := by
    intro μ x
    let g : ℝ → ℝ := fun lam => RCLike.re ⟪Efun lam x, x⟫_𝕜
    have hg_mono : Monotone g := fun a b hab => re_inner_le_of_le (hmono hab) x
    let S_vals : Set ℝ := g '' Ioi μ
    have hS_ne : S_vals.Nonempty := ⟨g (μ + 1), μ + 1, show μ < μ + 1 by linarith, rfl⟩
    have hS_bdd : BddBelow S_vals := ⟨0, by rintro _ ⟨lam, _, rfl⟩; exact (hre_bdd lam x).1⟩
    have hcauchy : Cauchy (Filter.map (fun lam => Efun lam x) (𝓝[>] μ)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨_, ⟨lam₀, hlam₀, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt hS_ne (show sInf S_vals < sInf S_vals + ε ^ 2 / 2 by
          have : 0 < ε ^ 2 / 2 := by positivity
          linarith)
      refine ⟨(fun lam => Efun lam x) '' Ioo μ lam₀,
        Filter.image_mem_map (Ioo_mem_nhdsGT hlam₀), ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [dist_eq_norm]
      have hga : sInf S_vals ≤ g a := csInf_le hS_bdd ⟨a, ha.1, rfl⟩
      have hgb : sInf S_vals ≤ g b := csInf_le hS_bdd ⟨b, hb.1, rfl⟩
      have hga_hi : g a ≤ g lam₀ := hg_mono ha.2.le
      have hgb_hi : g b ≤ g lam₀ := hg_mono hb.2.le
      have hsq : ‖Efun a x - Efun b x‖ ^ 2 < ε ^ 2 := by
        rcases le_total a b with hab | hba
        · rw [norm_sub_rev, hnorm_diff_sq hab x]
          dsimp only [g] at hga hgb_hi hlt
          nlinarith
        · rw [hnorm_diff_sq hba x]
          dsimp only [g] at hgb hga_hi hlt
          nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
    exact cauchy_iff_exists_le_nhds.mp hcauchy
  -- (iii) Strong continuity from the left: `E_λ x → E_μ x` as `λ ↗ μ`.
  have htend_left : ∀ (μ : ℝ) (x : H),
      Tendsto (fun lam => Efun lam x) (𝓝[<] μ) (𝓝 (Efun μ x)) := by
    intro μ
    choose Em hEm using hexists_left μ
    -- Construct `Δ₀ : H →L[𝕜] H` with `Δ₀ x = Efun μ x - Em x`.
    have hΔ_tend : ∀ x : H, Tendsto (fun lam => (Efun μ - Efun lam) x) (𝓝[<] μ)
        (𝓝 (Efun μ x - Em x)) := fun x => tendsto_const_nhds.sub (hEm x)
    have hΔ_add : ∀ x y : H, Efun μ (x + y) - Em (x + y) =
        (Efun μ x - Em x) + (Efun μ y - Em y) := by
      intro x y
      have h1 := hΔ_tend (x + y)
      have h2 := (hΔ_tend x).add (hΔ_tend y)
      have heq : (fun lam => (Efun μ - Efun lam) (x + y)) =
          fun lam => (Efun μ - Efun lam) x + (Efun μ - Efun lam) y := by
        ext lam; simp only [map_add]
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hΔ_smul : ∀ (c : 𝕜) (x : H), Efun μ (c • x) - Em (c • x) = c • (Efun μ x - Em x) := by
      intro c x
      have h1 := hΔ_tend (c • x)
      have h2 := (hΔ_tend x).const_smul c
      have heq : (fun lam => (Efun μ - Efun lam) (c • x)) =
          fun lam => c • (Efun μ - Efun lam) x := by ext lam; simp
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hΔ_bound : ∀ x : H, ‖Efun μ x - Em x‖ ≤ 1 * ‖x‖ := by
      intro x
      have h1 : Tendsto (fun lam => ‖(Efun μ - Efun lam) x‖) (𝓝[<] μ)
          (𝓝 ‖Efun μ x - Em x‖) := (hΔ_tend x).norm
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hle : lam ≤ μ := le_of_lt hlam
      have h1sub : ‖Efun μ x - Efun lam x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hnorm_diff_sq hle x]
        linarith [(hre_bdd μ x).2, (hre_bdd lam x).1]
      rw [ContinuousLinearMap.sub_apply, one_mul]
      nlinarith [norm_nonneg (Efun μ x - Efun lam x), norm_nonneg x]
    let Δ₀ : H →L[𝕜] H := LinearMap.mkContinuous
      { toFun := fun x => Efun μ x - Em x
        map_add' := hΔ_add
        map_smul' := hΔ_smul } 1 hΔ_bound
    have hΔ₀_tend : ∀ x : H, Tendsto (fun lam => (Efun μ - Efun lam) x) (𝓝[<] μ) (𝓝 (Δ₀ x)) :=
      hΔ_tend
    have hΔ₀_sa : IsSelfAdjoint Δ₀ := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      simp only [ContinuousLinearMap.coe_coe]
      have h1 : Tendsto (fun lam => ⟪(Efun μ - Efun lam) x, y⟫_𝕜) (𝓝[<] μ) (𝓝 ⟪Δ₀ x, y⟫_𝕜) :=
        (hΔ₀_tend x).inner tendsto_const_nhds
      have h2 : Tendsto (fun lam => ⟪x, (Efun μ - Efun lam) y⟫_𝕜) (𝓝[<] μ) (𝓝 ⟪x, Δ₀ y⟫_𝕜) :=
        tendsto_const_nhds.inner (hΔ₀_tend y)
      have heq : (fun lam => ⟪(Efun μ - Efun lam) x, y⟫_𝕜) =
          fun lam => ⟪x, (Efun μ - Efun lam) y⟫_𝕜 := by
        ext lam
        exact inner_selfAdjoint_left
          ((hE_proj μ).isSelfAdjoint.sub (hE_proj lam).isSelfAdjoint) x y
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hAΔ₀ : Commute A Δ₀ := by
      ext x
      have h1 : Tendsto (fun lam => A ((Efun μ - Efun lam) x)) (𝓝[<] μ) (𝓝 (A (Δ₀ x))) :=
        (A.continuous.tendsto _).comp (hΔ₀_tend x)
      have h2 : Tendsto (fun lam => (Efun μ - Efun lam) (A x)) (𝓝[<] μ) (𝓝 (Δ₀ (A x))) :=
        hΔ₀_tend (A x)
      have heq : (fun lam => A ((Efun μ - Efun lam) x)) =
          fun lam => (Efun μ - Efun lam) (A x) := by
        ext lam
        have hc : Commute A (Efun μ - Efun lam) := (hAE μ).sub_right (hAE lam)
        simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun U => U x) hc.eq
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    -- Show `((μ : 𝕜) • 1 - A) * Δ₀ = 0` via (6.7.4) and Problem 6.6.4.
    have hT0 : (((μ : 𝕜) • (1 : H →L[𝕜] H) - A) * Δ₀) = 0 := by
      let T := ((μ : 𝕜) • (1 : H →L[𝕜] H) - A) * Δ₀
      have hT_sa : IsSelfAdjoint T := by
        rw [IsSelfAdjoint, star_mul, hΔ₀_sa.star_eq,
          ((isSelfAdjoint_ofReal_smul_one μ).sub hA).star_eq]
        exact ((Commute.one_left Δ₀).smul_left _ |>.sub_left hAΔ₀).symm.eq
      have hT_re : ∀ x : H, RCLike.re ⟪T x, x⟫_𝕜 = 0 := by
        intro x
        have hlim_A : Tendsto (fun lam => RCLike.re ⟪A ((Efun μ - Efun lam) x), x⟫_𝕜)
            (𝓝[<] μ) (𝓝 (RCLike.re ⟪A (Δ₀ x), x⟫_𝕜)) :=
          (RCLike.continuous_re.tendsto _).comp
            (((A.continuous.tendsto _).comp (hΔ₀_tend x)).inner tendsto_const_nhds)
        have hlim_Δ : Tendsto (fun lam => RCLike.re ⟪(Efun μ - Efun lam) x, x⟫_𝕜)
            (𝓝[<] μ) (𝓝 (RCLike.re ⟪Δ₀ x, x⟫_𝕜)) :=
          (RCLike.continuous_re.tendsto _).comp ((hΔ₀_tend x).inner tendsto_const_nhds)
        have hlim_lo : Tendsto (fun lam => lam * RCLike.re ⟪(Efun μ - Efun lam) x, x⟫_𝕜)
            (𝓝[<] μ) (𝓝 (μ * RCLike.re ⟪Δ₀ x, x⟫_𝕜)) :=
          (continuous_id.continuousWithinAt.tendsto).mul hlim_Δ
        have hlim_hi : Tendsto (fun lam => μ * RCLike.re ⟪(Efun μ - Efun lam) x, x⟫_𝕜)
            (𝓝[<] μ) (𝓝 (μ * RCLike.re ⟪Δ₀ x, x⟫_𝕜)) :=
          tendsto_const_nhds.mul hlim_Δ
        have hle_lo : μ * RCLike.re ⟪Δ₀ x, x⟫_𝕜 ≤ RCLike.re ⟪A (Δ₀ x), x⟫_𝕜 := by
          refine le_of_tendsto_of_tendsto hlim_lo hlim_A ?_
          filter_upwards [self_mem_nhdsWithin] with lam hlam
          have h := re_inner_le_of_le (h674 (le_of_lt hlam)).1 x
          simpa only [ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal,
            RCLike.re_ofReal_mul, ContinuousLinearMap.mul_apply] using h
        have hle_hi : RCLike.re ⟪A (Δ₀ x), x⟫_𝕜 ≤ μ * RCLike.re ⟪Δ₀ x, x⟫_𝕜 := by
          refine le_of_tendsto_of_tendsto hlim_A hlim_hi ?_
          filter_upwards [self_mem_nhdsWithin] with lam hlam
          have h := re_inner_le_of_le (h674 (le_of_lt hlam)).2 x
          simpa only [ContinuousLinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal,
            RCLike.re_ofReal_mul, ContinuousLinearMap.mul_apply] using h
        have heq_re : RCLike.re ⟪A (Δ₀ x), x⟫_𝕜 = μ * RCLike.re ⟪Δ₀ x, x⟫_𝕜 :=
          le_antisymm hle_hi hle_lo
        dsimp only [T]
        rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_sub_left,
          inner_smul_left, map_sub, RCLike.conj_ofReal, RCLike.re_ofReal_mul, heq_re, sub_self]
      have hT_norm : ‖T‖ ≤ 0 := by
        refine norm_le_of_selfAdjoint_bounds hT_sa le_rfl ?_ ?_
        · rw [le_iff_re_inner_le (IsSelfAdjoint.neg (by simp)) hT_sa]
          intro x; simp [hT_re x]
        · rw [le_iff_re_inner_le hT_sa (by simp)]
          intro x; simp [hT_re x]
      exact norm_le_zero_iff.mp hT_norm
    -- Hence `Efun μ (Δ₀ x) = 0` (by Lemma 6.6.6(iii)), while `Efun μ (Δ₀ x) = Δ₀ x` by limit.
    have hΔ₀_zero : ∀ x : H, Δ₀ x = 0 := by
      intro x
      have hker : (A - (μ : 𝕜) • (1 : H →L[𝕜] H)) (Δ₀ x) = 0 := by
        have h := congrArg (fun U => U x) hT0
        rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.sub_apply] at h
        rw [ContinuousLinearMap.sub_apply]
        exact neg_eq_zero.mp (by simpa [neg_sub] using h)
      have hEplus_eq : Eplus μ (Δ₀ x) = Δ₀ x := (hEplus_spec μ).2.2.2.2 (Δ₀ x) hker
      have hEμ_zero : Efun μ (Δ₀ x) = 0 := by
        dsimp only [Efun]
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hEplus_eq, sub_self]
      have hEμ_self : Efun μ (Δ₀ x) = Δ₀ x := by
        have h1 : Tendsto (fun lam => Efun μ ((Efun μ - Efun lam) x)) (𝓝[<] μ)
            (𝓝 (Efun μ (Δ₀ x))) := ((Efun μ).continuous.tendsto _).comp (hΔ₀_tend x)
        have h2 : Tendsto (fun lam => (Efun μ - Efun lam) x) (𝓝[<] μ) (𝓝 (Δ₀ x)) := hΔ₀_tend x
        have heq : (fun lam => Efun μ ((Efun μ - Efun lam) x)) =ᶠ[𝓝[<] μ]
            fun lam => (Efun μ - Efun lam) x := by
          filter_upwards [self_mem_nhdsWithin] with lam hlam
          have hmul := mul_eq_of_isStarProjection_le (hE_proj lam) (hE_proj μ)
            (hmono (le_of_lt hlam))
          have hmul' : Efun μ * (Efun μ - Efun lam) = Efun μ - Efun lam := by
            rw [mul_sub, (hE_proj μ).isIdempotentElem.eq, hmul.1]
          simpa only [ContinuousLinearMap.mul_apply] using congrArg (fun U => U x) hmul'
        exact tendsto_nhds_unique (h1.congr' heq) h2
      rw [← hEμ_self, hEμ_zero]
    intro x
    have hEm_eq : Em x = Efun μ x := (sub_eq_zero.mp (hΔ₀_zero x)).symm
    have h := hEm x
    rwa [hEm_eq] at h
  -- (iv) `E_λ = 0` for `λ < m` and `E_λ = 1` for `λ > M`.
  have hzero_lt : ∀ lam : ℝ, lam < m → Efun lam = 0 := by
    intro lam hlam
    ext x
    by_contra hne
    let y := Efun lam x
    have hy_ne : y ≠ 0 := hne
    have hEy : Efun lam y = y := by
      dsimp only [y]
      rw [← ContinuousLinearMap.mul_apply, (hE_proj lam).isIdempotentElem.eq]
    have h1 : RCLike.re ⟪A y, y⟫_𝕜 ≤ lam * ‖y‖ ^ 2 := by
      have hnn := (h673_le lam).re_inner_nonneg_left y
      rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, hEy,
        ContinuousLinearMap.sub_apply, inner_neg_left, inner_sub_left, map_neg, map_sub,
        re_inner_ofReal_smul_one] at hnn
      linarith
    have h2 : m * ‖y‖ ^ 2 ≤ RCLike.re ⟪A y, y⟫_𝕜 := hm y
    have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
    nlinarith
  have hone_gt : ∀ lam : ℝ, M < lam → Efun lam = 1 := by
    intro lam hlam
    ext x
    by_contra hne
    let z := (1 - Efun lam) x
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hne
      dsimp only [z] at h0
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at h0
      exact h0.symm
    have h1Ez : (1 - Efun lam) z = z := by
      dsimp only [z]
      rw [← ContinuousLinearMap.mul_apply,
        (isStarProjection_one_sub (hE_proj lam)).isIdempotentElem.eq]
    have h1 : lam * ‖z‖ ^ 2 ≤ RCLike.re ⟪A z, z⟫_𝕜 := by
      have hnn := (h673_ge lam).re_inner_nonneg_left z
      rw [ContinuousLinearMap.mul_apply, h1Ez, ContinuousLinearMap.sub_apply, inner_sub_left,
        map_sub, re_inner_ofReal_smul_one] at hnn
      linarith
    have h2 : RCLike.re ⟪A z, z⟫_𝕜 ≤ M * ‖z‖ ^ 2 := hM z
    have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    nlinarith
  exact ⟨⟨Efun, hE_proj, hmono, htend_left, hzero_lt, hone_gt⟩, hE_comm, hexists_right, h674⟩

end AnalysisBase.FunctionalAnalysis
