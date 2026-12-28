/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.PointwiseGradient
import Papers.GomesRicciardi2026.DualityMeasurable
import Papers.GomesRicciardi2026.NormalizationSolutions
import Papers.GomesRicciardi2026.DualityUnique

/-!
# The flux `w = -m H_p(x,∇u)` is in `L^β` (`gap:gradient-growth`, 819–825, 2136)

Record: `docs/proposals/GR-POINTWISE.md`.

* `Hp_measurable`: `(x,p) ↦ H_p(x,p)` is jointly measurable (cut off outside the open box). The
  paper does not say; it is needed to integrate anything containing `H_p(x,∇u)`, and `Hp` of the
  hypotheses is only a pointwise derivative witness. It is a pointwise limit of difference
  quotients of the continuous function `H`.
* `young_flux`: the pointwise inequality `(m y^{r-1})^β ≤ m y^r + m^q` (`m, y ≥ 0`), which is
  the replacement for the division by `m` in the paper.
* `flux_memLp`: for `m ≥ 0` in `L^q` and `(1+m)|∇u|^r ∈ L¹`, `m H_p(x,∇u) ∈ L^β`, where
  `β = qr/(qr-q+1)`; and `flux_integrable_component`, the componentwise integrability used for the
  transport equation and the admissibility of `(m, w)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

section Measurability

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
include hp

/-- `H` cut off outside the open box is jointly measurable. -/
theorem Hcut_measurable : Measurable (fun w : Point N × Point N =>
    open scoped Classical in if w.1 ∈ boxOpen a b then H w.1 w.2 else 0) := by
  classical
  have hS : IsOpen (boxOpen a b ×ˢ (univ : Set (Point N))) :=
    (isOpen_boxOpen a b).prod isOpen_univ
  have := (hp.H_continuous).measurable_piecewise (s := boxOpen a b ×ˢ (univ : Set (Point N)))
    (g := fun _ => 0) continuousOn_const hS.measurableSet
  convert this using 1
  funext w
  simp [Set.piecewise]

/-- **Measurability of `H_p`**: `(x,p) ↦ H_p(x,p)` cut off outside the open box is Borel
measurable. -/
theorem Hp_measurable : Measurable (fun w : Point N × Point N =>
    open scoped Classical in if w.1 ∈ boxOpen a b then Hp w.1 w.2 else 0) := by
  classical
  refine measurable_pi_iff.mpr fun i => ?_
  set Hc : Point N × Point N → ℝ := fun w => if w.1 ∈ boxOpen a b then H w.1 w.2 else 0 with hHc
  have hHcm : Measurable Hc := Hcut_measurable hp
  set e : Point N := Pi.single i 1 with he
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hcpos : ∀ n : ℕ, 0 < c n := fun n => by simp only [hc]; positivity
  have hf : ∀ n : ℕ, Measurable (fun w : Point N × Point N =>
      ((n : ℝ) + 1) * (Hc (w.1, w.2 + c n • e) - Hc w)) := by
    intro n
    exact measurable_const.mul
      ((hHcm.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hHcm)
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun w => ?_)
  by_cases hw : w.1 ∈ boxOpen a b
  · have hderiv : HasDerivAt (fun s : ℝ => H w.1 (w.2 + s • e)) (Hp w.1 w.2 i) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => w.2 + s • e) e 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w.2
        simpa using this
      have h2 : HasFDerivAt (H w.1) (dotFunctional (Hp w.1 w.2)) (w.2 + (0 : ℝ) • e) := by
        simpa using hp.H_deriv w.1 hw w.2
      have := h2.comp_hasDerivAt (0 : ℝ) h1
      rw [dotFunctional_apply, he, dotProduct_single, mul_one] at this
      exact this
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hseq : Tendsto c atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => (hcpos n).ne'⟩
    have hcomp := hslope.comp hseq
    rw [ite_eq_left hw]
    refine hcomp.congr fun n => ?_
    have h1 : Hc (w.1, w.2 + c n • e) = H w.1 (w.2 + c n • e) := by simp [hHc, hw]
    have h2 : Hc w = H w.1 w.2 := by simp [hHc, hw]
    have h3 : (c n)⁻¹ = (n : ℝ) + 1 := by simp [hc]
    simp only [Function.comp_apply, smul_eq_mul, zero_add, zero_smul, add_zero, h1, h2, h3]
  · have h0 : ∀ n : ℕ, ((n : ℝ) + 1) * (Hc (w.1, w.2 + c n • e) - Hc w) = 0 := by
      intro n
      simp [hHc, hw]
    simp only [h0, ite_eq_right hw]
    exact tendsto_const_nhds

end Measurability

/-- `‖v‖ ≤ |v|`: the supremum norm is dominated by the Euclidean norm. -/
theorem norm_le_vnorm (v : Point N) : ‖v‖ ≤ vnorm v := by
  rw [vnorm_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact PiLp.norm_apply_le (toE v) i

/-- **The pointwise replacement for dividing by `m`** (`gap:gradient-growth`): for `m, y ≥ 0`,
`(m y^{r-1})^β ≤ m y^r + m^q` with `β = qr/(qr-q+1)`. -/
theorem young_flux {m y : ℝ} (hq : 1 < q) (hr : 1 < r) (hm : 0 ≤ m) (hy : 0 ≤ y) :
    (m * y ^ (r - 1)) ^ fluxExp q r ≤ m * y ^ r + m ^ q := by
  have hDpos : 0 < q * r - q + 1 := fluxDenom_pos hq hr
  have hDne : q * r - q + 1 ≠ 0 := hDpos.ne'
  have hβ : fluxExp q r = q * r / (q * r - q + 1) := rfl
  have hβpos : 0 < fluxExp q r := by rw [hβ]; apply div_pos <;> nlinarith
  rcases eq_or_lt_of_le hm with h0 | hmpos
  · subst h0
    rw [zero_mul, Real.zero_rpow hβpos.ne', zero_mul, zero_add]
    exact Real.rpow_nonneg le_rfl _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (r - 1) * q / (q * r - q + 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; apply div_pos <;> nlinarith
  have hs1 : 1 - s = 1 / (q * r - q + 1) := by rw [hs]; field_simp; ring
  have hs1' : 0 < 1 - s := by rw [hs1]; positivity
  have e1 : r * s = (r - 1) * fluxExp q r := by rw [hs, hβ]; field_simp
  have e2 : s + q * (1 - s) = fluxExp q r := by rw [hs1, hs, hβ]; field_simp; ring
  have hy' : 0 ≤ y ^ r := Real.rpow_nonneg hy r
  have hmq : 0 ≤ m ^ q := Real.rpow_nonneg hm q
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hs0.le hs1'.le
    (mul_nonneg hm hy') hmq (by ring)
  have a1 : (m * y ^ r) ^ s = m ^ s * y ^ (r * s) := by
    rw [Real.mul_rpow hm hy', ← Real.rpow_mul hy]
  have a2 : (m ^ q) ^ (1 - s) = m ^ (q * (1 - s)) := by rw [← Real.rpow_mul hm]
  have a3 : (m * y ^ (r - 1)) ^ fluxExp q r = m ^ fluxExp q r * y ^ ((r - 1) * fluxExp q r) := by
    rw [Real.mul_rpow hm (Real.rpow_nonneg hy _), ← Real.rpow_mul hy]
  have a4 : m ^ fluxExp q r = m ^ s * m ^ (q * (1 - s)) := by
    rw [← Real.rpow_add hmpos, e2]
  have hid : (m * y ^ r) ^ s * (m ^ q) ^ (1 - s) = (m * y ^ (r - 1)) ^ fluxExp q r := by
    rw [a1, a2, a3, a4, e1]; ring
  rw [← hid]
  refine hamgm.trans ?_
  nlinarith [mul_nonneg hs1'.le (mul_nonneg hm hy'), mul_nonneg hs0.le hmq]

section Flux

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
include hp

/-- `z ↦ H_p(x, g(z))` is a.e. strongly measurable on the cylinder when `g` is. -/
theorem Hp_comp_aestronglyMeasurable {g : SpaceTime N → Point N}
    (hg : AEStronglyMeasurable g (cylMeasure a b T)) :
    AEStronglyMeasurable (fun z : SpaceTime N => Hp z.2 (g z)) (cylMeasure a b T) := by
  classical
  have hm := (Hp_measurable hp).comp_aemeasurable
    (measurable_snd.aemeasurable.prodMk hg.aemeasurable (μ := cylMeasure a b T))
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_cylMeasure_mem_box a b T] with z hz
  simp [hz]

/-- **The flux is in `L^β`** (`gap:gradient-growth`, 819–825, 2136): for `m ≥ 0` in `L^q` and
`(1+m)|∇u|^r ∈ L¹`, `m H_p(x,∇u) ∈ L^β` with `β = qr/(qr-q+1)`, with no division by `m`. -/
theorem flux_memLp {m : SpaceTime N → ℝ} {g : SpaceTime N → Point N}
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (hg : AEStronglyMeasurable g (cylMeasure a b T))
    (hint : Integrable (fun z => (1 + m z) * vnorm (g z) ^ r) (cylMeasure a b T)) :
    MemLp (fun z => m z • Hp z.2 (g z)) (ENNReal.ofReal (fluxExp q r)) (cylMeasure a b T) := by
  have hq := hp.q_gt
  have hr := hp.r_gt
  have hβ1 := one_lt_fluxExp hq hr
  have hβpos : 0 < fluxExp q r := by linarith
  have hmeas : AEStronglyMeasurable (fun z => m z • Hp z.2 (g z)) (cylMeasure a b T) :=
    hmq.aestronglyMeasurable.smul (Hp_comp_aestronglyMeasurable hp hg)
  refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hβpos).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hβpos.le]
  set K : ℝ := C * (2 ^ r + 2) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) r
    have := hp.C_pos
    positivity
  have hm1 : Integrable m (cylMeasure a b T) :=
    hmq.integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have hmqi : Integrable (fun z => m z ^ q) (cylMeasure a b T) := by
    have := hmq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    refine this.congr ?_
    filter_upwards [hm0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hG : Integrable (fun z => K ^ fluxExp q r *
      (2 ^ r * (m z + (1 + m z) * vnorm (g z) ^ r) + m z ^ q)) (cylMeasure a b T) :=
    ((((hm1.add hint).const_mul _).add hmqi).const_mul _)
  refine hG.mono' (hmeas.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hm0, ae_cylMeasure_mem_box a b T] with z hz hzx
  set y : ℝ := vnorm (g z) with hy
  have hy0 : 0 ≤ y := vnorm_nonneg _
  have h1 : ‖m z • Hp z.2 (g z)‖ ≤ K * (m z * (1 + y) ^ (r - 1)) := by
    rw [norm_smul, Real.norm_of_nonneg hz]
    calc m z * ‖Hp z.2 (g z)‖ ≤ m z * vnorm (Hp z.2 (g z)) :=
          mul_le_mul_of_nonneg_left (norm_le_vnorm _) hz
      _ ≤ m z * (K * (1 + y) ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left (Hp_norm_le hp hzx (g z)) hz
      _ = _ := by ring
  have h2 : ‖m z • Hp z.2 (g z)‖ ^ fluxExp q r ≤
      K ^ fluxExp q r * (m z * (1 + y) ^ (r - 1)) ^ fluxExp q r := by
    rw [← Real.mul_rpow hK0 (mul_nonneg hz (Real.rpow_nonneg (by linarith) _))]
    exact Real.rpow_le_rpow (norm_nonneg _) h1 hβpos.le
  have h3 := young_flux (q := q) (r := r) hq hr hz (show 0 ≤ 1 + y by linarith)
  have h4 := one_add_rpow_le hy0 (show 0 ≤ r by linarith)
  have h5 : m z * (1 + y) ^ r ≤ 2 ^ r * (m z + (1 + m z) * y ^ r) := by
    have h6 := mul_le_mul_of_nonneg_left h4 hz
    have h7 : 0 ≤ y ^ r := Real.rpow_nonneg hy0 r
    have h8 : 0 ≤ (2 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) r
    nlinarith [mul_nonneg hz h7, mul_nonneg h8 (mul_nonneg hz h7)]
  have hKβ : 0 ≤ K ^ fluxExp q r := Real.rpow_nonneg hK0 _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖m z • Hp z.2 (g z)‖ ^ fluxExp q r
      ≤ K ^ fluxExp q r * (m z * (1 + y) ^ (r - 1)) ^ fluxExp q r := h2
    _ ≤ K ^ fluxExp q r * (m z * (1 + y) ^ r + m z ^ q) := mul_le_mul_of_nonneg_left h3 hKβ
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hKβ

/-- The components of the flux are integrable (`L^β ⊂ L¹` on a finite measure space). -/
theorem flux_integrable_component {m : SpaceTime N → ℝ} {g : SpaceTime N → Point N}
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (hg : AEStronglyMeasurable g (cylMeasure a b T))
    (hint : Integrable (fun z => (1 + m z) * vnorm (g z) ^ r) (cylMeasure a b T)) (i : Fin N) :
    Integrable (fun z => (m z • Hp z.2 (g z)) i) (cylMeasure a b T) := by
  have h := flux_memLp hp hmq hm0 hg hint
  have hi := h.integrable (ENNReal.one_le_ofReal.mpr (one_lt_fluxExp hp.q_gt hp.r_gt).le)
  refine hi.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => norm_le_pi_norm _ i

end Flux

end GomesRicciardiChallenge
end
