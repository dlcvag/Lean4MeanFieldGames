/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceMain
import AnalysisBase.BoundedVariation.DeformationStrainMass
import AnalysisBase.Domains.OuterNormal
import AnalysisBase.Lp.SignedPositivity

/-! # Extension by zero of a field of bounded deformation

On a bounded open set `Ω` with Lipschitz boundary, the extension by zero of a field of bounded
deformation has bounded deformation on the whole space, and
`|ε(ū)|(ℝ^d) ≤ C ‖u‖_{BD(Ω)}` (Temam and Strang, *Functions of bounded deformation*, 1980).

For a test field `Φ`, the Gauss–Green formula of the trace theorem applied to each component
`Φᵢⱼ` gives
`∫_Ω ∑ uᵢ ∂ⱼΦᵢⱼ = -∑ ∫ Φᵢⱼ dεᵢⱼ + ∑ ∫_{∂Ω} Φᵢⱼ (γuᵢ νⱼ + γuⱼ νᵢ)/2 dH`.
The strain term is at most `d² |ε(u)|(Ω)`, since `|Φᵢⱼ| ≤ 1` and `|εᵢⱼ|(ℝ^d) ≤ |ε(u)|(Ω)`, and
the boundary term is at most `d² ‖γu‖_{L¹(∂Ω)}`, since `|ν| = 1` almost everywhere.

* `exists_zeroExtend_bound`: the extension by zero is of bounded deformation, with the bound.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation.ZeroExtend

noncomputable section

variable {n : ℕ}

/-- The entries of a unit symmetric tensor test field are at most `1` in absolute value. -/
theorem abs_entry_le {Ω : Set (E n)} (Φ : SymUnitTensorField n Ω) (x : E n) (i j : Fin n) :
    |Φ.val i j x| ≤ 1 := by
  have h : Φ.val i j x ^ 2 ≤ 1 :=
    calc Φ.val i j x ^ 2 ≤ ∑ j, Φ.val i j x ^ 2 :=
          Finset.single_le_sum (f := fun j => Φ.val i j x ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, Φ.val i j x ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ j, Φ.val i j x ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ 1 := Φ.bound x
  exact sq_le_one_iff_abs_le_one _ |>.1 h

/-- A double sum of terms bounded by `c` is at most `d² c`. -/
theorem sum_sum_le {d : ℕ} (f : Fin d → Fin d → ℝ) {c : ℝ} (h : ∀ i j, f i j ≤ c) :
    ∑ i, ∑ j, f i j ≤ ((d ^ 2 : ℕ) : ℝ) * c := by
  calc ∑ i, ∑ j, f i j ≤ ∑ _i : Fin d, ∑ _j : Fin d, c :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ((d ^ 2 : ℕ) : ℝ) * c := by
        simp [Finset.sum_const, sq, mul_assoc]

/-- The strain term: `|∫ Φᵢⱼ dεᵢⱼ| ≤ |ε(u)|(Ω)`. -/
theorem abs_strain_integral_le {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → E n}
    {ε : Fin n → Fin n → SignedMeasure (E n)} (hε : HasBDDerivative Ω u ε)
    (Φ : SymUnitTensorField n univ) (i j : Fin n) :
    |∫ᵛ x, Φ.val i j x ∂• ε i j| ≤ (deformationVariation Ω u).toReal := by
  have hfin : deformationVariation Ω u ≠ ⊤ := (memBD_of_hasBDDerivative hε).2.ne
  have h1 := AnalysisBase.Lp.abs_signed_integral_le_of_ae_le (ε i j) (h := Φ.val i j) (ε := 1)
    (Eventually.of_forall fun x => abs_entry_le Φ x i j)
  have h2 : (ε i j).variation.real univ ≤ (deformationVariation Ω u).toReal :=
    ENNReal.toReal_mono hfin (hε.variation_le hΩ i j)
  linarith

/-- The boundary term: `|∫ Φᵢⱼ (aᵢ νⱼ + aⱼ νᵢ)/2 dH| ≤ ∫ ‖a‖ dH`. -/
theorem abs_boundary_integral_le {Ω : Set (E (n + 1))} {ν a : E (n + 1) → E (n + 1)}
    (hν : ∀ᵐ x ∂Sobolev.boundaryMeasure Ω, ‖ν x‖ = 1)
    (ha : Integrable a (Sobolev.boundaryMeasure Ω)) (Φ : SymUnitTensorField (n + 1) univ)
    (i j : Fin (n + 1)) :
    |∫ x, Φ.val i j x * ((a x i * ν x j + a x j * ν x i) / 2) ∂Sobolev.boundaryMeasure Ω| ≤
      ∫ x, ‖a x‖ ∂Sobolev.boundaryMeasure Ω := by
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) ha.norm ?_
  filter_upwards [hν] with x hx
  have hai : ∀ k, |a x k| ≤ ‖a x‖ := fun k => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a x) k
  have hνj : ∀ k, |ν x k| ≤ 1 := fun k => by
    simpa [Real.norm_eq_abs, hx] using PiLp.norm_apply_le (ν x) k
  have h1 : ∀ k l, |a x k * ν x l| ≤ ‖a x‖ := fun k l => by
    rw [abs_mul]
    calc |a x k| * |ν x l| ≤ ‖a x‖ * 1 :=
          mul_le_mul (hai k) (hνj l) (abs_nonneg _) (norm_nonneg _)
      _ = ‖a x‖ := mul_one _
  have h2 : |(a x i * ν x j + a x j * ν x i) / 2| ≤ ‖a x‖ := by
    have e1 := abs_le.mp (h1 i j)
    have e2 := abs_le.mp (h1 j i)
    exact abs_le.mpr ⟨by linarith [e1.1, e2.1], by linarith [e1.2, e2.2]⟩
  rw [abs_mul]
  calc |Φ.val i j x| * |(a x i * ν x j + a x j * ν x i) / 2| ≤ 1 * ‖a x‖ :=
        mul_le_mul (abs_entry_le Φ x i j) h2 (abs_nonneg _) zero_le_one
    _ = ‖a x‖ := one_mul _

/-- **The pairing of the zero extension, in real numbers.** -/
theorem pairing_le {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {ν : E (n + 1) → E (n + 1)} (hν : IsOuterUnitNormal Ω ν)
    {u : E (n + 1) → E (n + 1)} (hu : MemBD Ω u) (Φ : SymUnitTensorField (n + 1) univ) :
    (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) ≤
      (((n + 1) ^ 2 : ℕ) : ℝ) * (∫ x, ‖bdTrace Ω u x‖ ∂Sobolev.boundaryMeasure Ω) +
        (((n + 1) ^ 2 : ℕ) : ℝ) * (deformationVariation Ω u).toReal := by
  obtain ⟨ε, hε⟩ := (memBD_iff_exists_hasBDDerivative hΩ).1 hu
  have hΦ1 : ∀ i j, ContDiff ℝ 1 (Φ.val i j) := fun i j =>
    (Φ.smooth i j).of_le (by simp)
  have hG := fun i j => bdTrace_green hΩ hb hL hν u ε hε (Φ.val i j) (hΦ1 i j)
    (Φ.compact i j) i j
  have hsym : ∀ x, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x =
      ∑ i, ∑ j, (u x i * coordDeriv (Φ.val i j) j x + u x j * coordDeriv (Φ.val i j) i x) / 2 := by
    intro x
    have e : ∑ i, ∑ j, u x j * coordDeriv (Φ.val i j) i x =
        ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Φ.symm b a]
    simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [e]; ring
  have hint : ∀ i j, Integrable (fun x => (u x i * coordDeriv (Φ.val i j) j x +
      u x j * coordDeriv (Φ.val i j) i x) / 2) (volume.restrict Ω) := fun i j =>
    integrable_bdPairing_term hu.1 (hΦ1 i j) (Φ.compact i j) i j
  have hP : (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) =
      ∑ i, ∑ j, ∫ x in Ω, (u x i * coordDeriv (Φ.val i j) j x +
        u x j * coordDeriv (Φ.val i j) i x) / 2 := by
    rw [show (fun x => ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) = fun x => ∑ i, ∑ j,
      (u x i * coordDeriv (Φ.val i j) j x + u x j * coordDeriv (Φ.val i j) i x) / 2 from
      funext hsym]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hint i j)]
  have hbd : ∀ i j, (∫ x in Ω, (u x i * coordDeriv (Φ.val i j) j x +
        u x j * coordDeriv (Φ.val i j) i x) / 2) =
      (∫ x, Φ.val i j x * ((bdTrace Ω u x i * ν x j + bdTrace Ω u x j * ν x i) / 2)
        ∂Sobolev.boundaryMeasure Ω) - ∫ᵛ x, Φ.val i j x ∂• ε i j := fun i j => by
    linarith [hG i j]
  have hha := integrable_bdTrace hΩ hb hL hu
  rw [hP]
  simp_rw [hbd, Finset.sum_sub_distrib]
  have b1 := sum_sum_le (d := n + 1) (fun i j => ∫ x, Φ.val i j x *
    ((bdTrace Ω u x i * ν x j + bdTrace Ω u x j * ν x i) / 2) ∂Sobolev.boundaryMeasure Ω)
    (c := ∫ x, ‖bdTrace Ω u x‖ ∂Sobolev.boundaryMeasure Ω)
    (fun i j => (le_abs_self _).trans (abs_boundary_integral_le hν.2.1 hha Φ i j))
  have b2 := sum_sum_le (d := n + 1) (fun i j => -∫ᵛ x, Φ.val i j x ∂• ε i j)
    (c := (deformationVariation Ω u).toReal)
    (fun i j => (neg_le_abs _).trans (abs_strain_integral_le hΩ hε Φ i j))
  simp only [Finset.sum_neg_distrib] at b2
  linarith

/-- **Extension by zero.** On a bounded open set with Lipschitz boundary, the extension by zero of
a field of bounded deformation has bounded deformation on the whole space, with
`|ε(ū)|(ℝ^{n+1}) ≤ C ‖u‖_{BD(Ω)}`. -/
theorem exists_zeroExtend_bound {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      MemBD univ (Ω.indicator u) ∧
        deformationVariation univ (Ω.indicator u) ≤ C * bdNorm Ω u := by
  obtain ⟨ν, hν⟩ := exists_isOuterUnitNormal_of_lipschitz hΩ hb hL
  obtain ⟨CT, hCT⟩ := (bdTrace_theorem_partial hΩ hb hL hν).2.1
  set K : ℝ≥0∞ := (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((CT : ℝ≥0∞) + 1) with hK
  have hKtop : K < ⊤ := ENNReal.mul_lt_top (by simp) (by simp)
  have key : ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      deformationVariation univ (Ω.indicator u) ≤ K * bdNorm Ω u := by
    intro u hu
    refine iSup_le fun Φ => ?_
    have hind : (∫ x in (univ : Set (E (n + 1))), ∑ i, ∑ j,
        Ω.indicator u x i * coordDeriv (Φ.val i j) j x) =
        ∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x := by
      rw [Measure.restrict_univ, ← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hind]
    set N : ℝ := (((n + 1) ^ 2 : ℕ) : ℝ) with hN
    have hha := integrable_bdTrace hΩ hb hL hu
    have hDV : deformationVariation Ω u ≠ ⊤ := hu.2.ne
    have hr := pairing_le hΩ hb hL hν hu Φ
    refine (ENNReal.ofReal_le_ofReal hr).trans ?_
    have hI : ENNReal.ofReal (∫ x, ‖bdTrace Ω u x‖ ∂Sobolev.boundaryMeasure Ω) =
        eLpNorm (bdTrace Ω u) 1 (Sobolev.boundaryMeasure Ω) := by
      rw [ofReal_integral_norm_eq_lintegral_enorm hha, eLpNorm_one_eq_lintegral_enorm hha.1]
    have hNr : ENNReal.ofReal N = (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
      rw [hN, ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), hNr, hI,
      ENNReal.ofReal_toReal hDV]
    have h1 : eLpNorm (bdTrace Ω u) 1 (Sobolev.boundaryMeasure Ω) ≤ CT * bdNorm Ω u := hCT u hu
    have h2 : deformationVariation Ω u ≤ bdNorm Ω u := le_add_self
    calc (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) * eLpNorm (bdTrace Ω u) 1 (Sobolev.boundaryMeasure Ω) +
          (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) * deformationVariation Ω u
        ≤ (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) * (CT * bdNorm Ω u) +
          (((n + 1) ^ 2 : ℕ) : ℝ≥0∞) * bdNorm Ω u := by gcongr
      _ = K * bdNorm Ω u := by rw [hK]; ring
  refine ⟨K, hKtop, fun u hu => ⟨⟨?_, ?_⟩, key u hu⟩⟩
  · rw [Measure.restrict_univ]
    exact (integrable_indicator_iff hΩ.measurableSet).2 hu.1
  · have hbdfin : bdNorm Ω u < ⊤ :=
      ENNReal.add_lt_top.2 ⟨(memLp_one_iff_integrable.2 hu.1).eLpNorm_lt_top, hu.2⟩
    exact (key u hu).trans_lt (ENNReal.mul_lt_top hKtop hbdfin)

end

end AnalysisBase.BoundedVariation.ZeroExtend
