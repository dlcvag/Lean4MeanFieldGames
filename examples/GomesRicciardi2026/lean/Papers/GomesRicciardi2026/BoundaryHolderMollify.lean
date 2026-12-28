/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.BoundaryHolderExtend

/-!
# `BoundaryHolder`, step (b2): the mollified inequality on the enlarged box

Record: `docs/proposals/GR-BOUNDARY-HOLDER.md`.

`mollU_inequality` (recovery lemma) is the mollified Hamilton–Jacobi inequality at points `z` with
`z.2 ∈ Ω`. The smooth Hölder lemma applied to the reflected pair needs it at every point of the
enlarged box `V = ∏(aᵢ - ℓᵢ/2, bᵢ + ℓᵢ/2)`, for the reflected Hamiltonian
`H̃(x,p) = H^∘(fold x, p)` (`Hext`, the continuous extension of `H` to `Ω̄`). The proofs of
`mollified_inequality` and `error_integral_le` use `H(z.2,·)` only through: convex, continuous, with
growth; and through the Hölder bound against `H(fold w.2, ·)`. They are therefore proved for an
arbitrary function `Φ` in place of `H(z.2,·)` (`mollified_inequality_phi` in
`RecoveryMollify.lean`, `error_integral_le_phi` and `error_bound_bump_phi` in
`RecoveryMollifyError.lean`), and used here with `Φ = H^∘(fold z.2, ·)`.

* `enlargedBox`, `ball_subset_extension_V`: the ranges;
* `Hext_fold_error`: the Hölder bound of `Φ` against the reflected Hamiltonian;
* `mollU_inequality_V`: `-ũ_t + H̃(x,∇ũ) ≤ ᾱ ⋆ ρ_ε + ω(ε)` on `(0,T) × V`, `ε ≤ min ℓᵢ / 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff
open AnalysisBase.Domains (boxFold boxFoldSign boxInterfaces expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ}

section Enlarged

variable {a b : Point N} {T ε : ℝ}

/-- The enlarged open box `V = ∏(aᵢ - ℓᵢ/2, bᵢ + ℓᵢ/2)`, `ℓᵢ = bᵢ - aᵢ`: it contains `Ω̄` at
distance
`minᵢ ℓᵢ / 2` from its boundary, and lies in the expanded box `U`. -/
def enlargedBox (a b : Point N) : Set (Point N) :=
  boxOpen (fun i => a i - (b i - a i) / 2) (fun i => b i + (b i - a i) / 2)

theorem Icc_subset_enlargedBox (hab : ∀ i, a i < b i) : Icc a b ⊆ enlargedBox a b := by
  intro x hx i _
  have := hab i
  exact ⟨by linarith [hx.1 i], by linarith [hx.2 i]⟩

theorem enlargedBox_subset_Icc_exp (hab : ∀ i, a i < b i) {x : Point N} (hx : x ∈ enlargedBox a b) :
    x ∈ Icc (fun i => 2 * a i - b i) (fun i => 2 * b i - a i) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (hx i (mem_univ i)).1
    have := hab i
    change 2 * a i - b i ≤ x i
    linarith
  · have := (hx i (mem_univ i)).2
    have := hab i
    change x i ≤ 2 * b i - a i
    linarith

theorem enlargedBox_subset_expanded (hab : ∀ i, a i < b i) :
    enlargedBox a b ⊆ expandedBox a b := by
  intro x hx i _
  have h1 := (hx i (mem_univ i)).1
  have h2 := (hx i (mem_univ i)).2
  have := hab i
  exact ⟨by change 2 * a i - b i < x i; linarith, by change x i < 2 * b i - a i; linarith⟩

/-- **The ranges on the enlarged box**: for `z.1 ∈ (0,T)`, `z.2 ∈ V` and `0 < ε`, `2ε ≤ ℓᵢ`, the
closed `ε`-ball of the shifted point `z + (2ε, 0)` lies in the extension domain `(0,T+4ε) × U`. -/
theorem ball_subset_extension_V (hε : 0 < ε) (hεab : ∀ i, 2 * ε ≤ b i - a i) {z : SpaceTime N}
    (ht : z.1 ∈ Ioo 0 T) (hx : z.2 ∈ enlargedBox a b) :
    Metric.closedBall (z + ((2 * ε, 0) : SpaceTime N)) ε ⊆
      cylinder (expLo a b) (expHi a b) (T + 4 * ε) := by
  intro w hw
  rw [Metric.mem_closedBall, Prod.dist_eq] at hw
  have h1 : |w.1 - (z.1 + 2 * ε)| ≤ ε := by
    have := (le_max_left _ _).trans hw
    rwa [Real.dist_eq] at this
  have h2 : ‖w.2 - z.2‖ ≤ ε := by
    have := (le_max_right _ _).trans hw
    simpa [dist_eq_norm] using this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_le.1 h1).1, ht.1]
  · linarith [(abs_le.1 h1).2, ht.2]
  · intro i _
    have h3 : |w.2 i - z.2 i| ≤ ε := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (w.2 - z.2) i).trans h2
    have h4 := hx i (mem_univ i)
    have h5 := hεab i
    constructor
    · change 2 * a i - b i < w.2 i
      linarith [(abs_le.1 h3).1, h4.1]
    · change w.2 i < 2 * b i - a i
      linarith [(abs_le.1 h3).2, h4.2]

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

/-- **The Hölder bound of `Φ = H^∘(fold x₀, ·)` against the reflected Hamiltonian**: for
`‖x₀ - w'‖ ≤ ε` and `fold w' ∈ Ω`,
`|H^∘(fold x₀, ξ) - H(fold w', ξ)| ≤ C_H (1+|ξ|)^θ (√N ε)^ς`. -/
theorem Hext_fold_error (hab : ∀ i, a i < b i) {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {x₀ w' : Point N} (hx₀ : x₀ ∈ Icc (fun i => 2 * a i - b i) fun i => 2 * b i - a i)
    (hw' : boxFold a b w' ∈ boxOpen a b) {ε : ℝ} (hxy : ‖x₀ - w'‖ ≤ ε) (ξ : Point N) :
    |Hext a b H (boxFold a b x₀) ξ - foldHam a b H w' ξ| ≤
      CH * (1 + vnorm ξ) ^ θ * (Real.sqrt N * ε) ^ ς := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hxy
  have hfx : boxFold a b x₀ ∈ Icc a b :=
    AnalysisBase.Domains.mapsTo_boxFold (fun i => (hab i).le) hx₀
  have h0 := Hext_holder hab hCH hς hH hfx hw' ξ
  have hcomp : ∀ i, |(boxFold a b x₀ - boxFold a b w') i| ≤ ε := fun i => by
    have h1 := AnalysisBase.Domains.abs_fold1D_sub_le (hab i).le (x₀ i) (w' i)
    have h2 : |x₀ i - w' i| ≤ ε := by
      have := norm_le_pi_norm (x₀ - w') i
      simpa [Real.norm_eq_abs] using this.trans hxy
    exact h1.trans h2
  have hv : vnorm (boxFold a b x₀ - boxFold a b w') ≤ Real.sqrt N * ε := by
    refine (vnorm_le_sqrt_of_abs_le hcomp).trans (le_of_eq ?_)
    rw [← sq, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]
  have hv0 : 0 ≤ vnorm (boxFold a b x₀ - boxFold a b w') := Real.sqrt_nonneg _
  refine h0.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv0 hv hς.le) ?_
  exact mul_nonneg hCH (Real.rpow_nonneg (by linarith [vnorm_nonneg ξ]) _)

/-- **The mollified inequality on the enlarged box** (`eq:tildeveps`, paper 1590-1622, at points
of `V ⊇ Ω̄`): for `0 < ε`, `2ε ≤ ℓᵢ`, `z.1 ∈ (0,T)`, `z.2 ∈ V`, with the reflected Hamiltonian
`H̃(x,p) = H^∘(fold x, p)`,
`-ũ_t + H̃(x,∇ũ) ≤ (ᾱ ⋆ ρ_ε) + ω(ε)`. -/
theorem mollU_inequality_V (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r)
    (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0)
    (hε : 0 < ε) (hεab : ∀ i, 2 * ε ≤ b i - a i) {z : SpaceTime N} (ht : z.1 ∈ Ioo 0 T)
    (hx : z.2 ∈ enlargedBox a b) :
    -(fderiv ℝ (mollU a b T ε lam hε uT d) z (1, 0)) +
      foldHam a b (Hext a b H) z.2
        (fun i => fderiv ℝ (mollU a b T ε lam hε uT d) z (0, Pi.single i 1)) ≤
      mollA a b T ε hε d z + omegaBound a b T ε lam uT d CH θ ς r := by
  have hrec := recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam
  have hext := hrec.toExtPair hp.q_gt hp.r_gt
  have hab := hp.box_nondeg
  set zz : SpaceTime N := z + ((2 * ε, 0) : SpaceTime N) with hzz
  have e : zz.2 = z.2 := by simp [hzz]
  have hball : Metric.closedBall zz ε ⊆ cylinder (expLo a b) (expHi a b) (T + 4 * ε) :=
    ball_subset_extension_V hε hεab ht hx
  have hx₀ := enlargedBox_subset_Icc_exp hab hx
  have hfold : boxFold a b z.2 ∈ Icc a b :=
    AnalysisBase.Domains.mapsTo_boxFold (fun i => (hab i).le) hx₀
  have hconvH : ∀ y ∈ boxOpen a b, ConvexOn ℝ univ (H y) :=
    fun y hy => (hp.H_strictConvex y hy).convexOn
  have hconv : ConvexOn ℝ univ (Hext a b H (boxFold a b zz.2)) := by
    rw [e]; exact Hext_convex hab hCH hς hH hconvH hfold
  have hcont : Continuous (Hext a b H (boxFold a b zz.2)) := by
    rw [e]; exact Hext_continuous hab hCH hς hH hconvH hfold
  have hgrow : ∀ p, |Hext a b H (boxFold a b zz.2) p| ≤ 3 * C * (1 + vnorm p) ^ r := by
    rw [e]
    exact fun p => Hext_abs_le hab hCH hς hH (G := fun p => 3 * C * (1 + vnorm p) ^ r)
      (fun y hy p => H_abs_le_growth hp hy p) hfold p
  have hG : Integrable (fun w => (1 + vnorm (extG a b T uT d w)) ^ r)
      (cylMeasure (expLo a b) (expHi a b) (T + 4 * ε)) :=
    integrable_one_add_vnorm_rpow hp.r_gt.le hrec.grad_mem
  have hgm : AEStronglyMeasurable (extG a b T uT d)
      (cylMeasure (expLo a b) (expHi a b) (T + 4 * ε)) :=
    (aemeasurable_pi_iff.mpr fun i => (hext.integrable_g i).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable
  have hmain := mollified_inequality_phi (H := H) (vb := extV a b T lam uT d)
    (αb := extA a b T d) (gb := extG a b T uT d) (Φ := Hext a b H (boxFold a b zz.2)) hext
    (isKernel_bumpKernel (N := N) ε hε) hball (Cg := 3 * C) (r := r) hconv hcont hgrow hG
  have hΦ : ∀ w' : Point N, ‖zz.2 - w'‖ ≤ ε → boxFold a b w' ∈ boxOpen a b → ∀ ξ : Point N,
      |Hext a b H (boxFold a b zz.2) ξ - foldHam a b H w' ξ| ≤
        CH * (1 + vnorm ξ) ^ θ * (Real.sqrt N * ε) ^ ς := fun w' hw' hw'' ξ => by
    rw [e] at hw' ⊢
    exact Hext_fold_error hab hCH hς hH hx₀ hw'' hw' ξ
  have herr := error_bound_bump_phi (H := H) hCH hθ hθr hς hgm hG hε hΦ hball
  have hdu : fderiv ℝ (mollU a b T ε lam hε uT d) z = fderiv ℝ (moll
      (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
      ((cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator (extV a b T lam uT d))) zz := by
    unfold mollU; exact fderiv_comp_add_right _
  simp only [foldHam]
  rw [hdu, ← e]
  have := (abs_le.1 herr).2
  unfold mollA omegaBound
  linarith

end Enlarged

end GomesRicciardiChallenge

end
