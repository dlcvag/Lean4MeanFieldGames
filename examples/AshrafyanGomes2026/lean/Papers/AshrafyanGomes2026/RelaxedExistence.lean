/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.RelaxedSublevels

/-!
# Theorem 5.4: existence of relaxed minimizers

Lines 1356–1385 of `main_lipschitz_final.tex`, the direct method. Since `ψ_b ∈ ℬ` the infimum
`m` of `𝒥` over `ℬ` is finite. A minimizing sequence has bounded `|TD²ψₙ|(Ω)`; by
Proposition 5.2 its normalization has a subsequence converging in `W^{1,1}` to some `ψ ∈ ℬ`, and by
Lemma 5.1 `𝒥[ψ] ≤ liminf 𝒥[ψ̂ₙ] = liminf 𝒥[ψₙ] = m`.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- **Theorem 5.4** (`thm:relaxed_dense_existence`, line 1356). Under A2–A3, `𝒥` attains its
minimum on `ℬ`. -/
theorem relaxed_existence {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb) :
    ∃ ψ ∈ classB Ω ψb, ∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ := by
  have hψbB : ψb ∈ classB Ω ψb := Relaxed.classA_subset_classB hA.isOpen hA.lifting
  set m : ENNReal := ⨅ χ ∈ classB Ω ψb, energyB Ω χ with hm
  have hmle : ∀ χ ∈ classB Ω ψb, m ≤ energyB Ω χ := fun χ hχ => iInf₂_le χ hχ
  have hmtop : m < ⊤ := by
    refine (hmle ψb hψbB).trans_lt ?_
    rw [energyB_eq_energyA hA.isOpen hA.lifting]
    exact ENNReal.ofReal_lt_top
  -- a minimizing sequence
  have hseq : ∀ n : ℕ, ∃ χ ∈ classB Ω ψb, energyB Ω χ < m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : 0 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_pos]; positivity
    have : m < m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.lt_add_right hmtop.ne hpos.ne'
    rw [hm, iInf_lt_iff] at this
    obtain ⟨χ, hχ⟩ := this
    rw [iInf_lt_iff] at hχ
    obtain ⟨hχB, hlt⟩ := hχ
    exact ⟨χ, hχB, hlt⟩
  choose ψn hψnB hψnE using hseq
  have hbound : ∀ n, energyB Ω (ψn n) ≤ m + 1 := fun n => (hψnE n).le.trans (add_le_add le_rfl (by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  obtain ⟨hnorm, φ, hφ, ψ, hψB, hP, hconv, -⟩ := relaxed_compactness hA hψnB
    ⟨ENNReal.ofReal π * (m + 1), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hmtop, ENNReal.one_lt_top⟩), fun n =>
        Coerc.TD2Variation_le_of_energyB_le (hbound n)⟩
  obtain ⟨-, -, hle⟩ := relaxed_closedness hA.isOpen (ψb := ψb)
    (ψs := fun k p => ψn (φ k) p - kernelProj Ω (ψn (φ k)) p) (fun k => (hnorm (φ k)).1) hconv
    ⟨m + 1, ENNReal.add_lt_top.2 ⟨hmtop, ENNReal.one_lt_top⟩, fun k => by
      rw [(hnorm (φ k)).2.2]
      exact hbound (φ k)⟩
  refine ⟨ψ, hψB, fun χ hχ => ?_⟩
  refine le_trans ?_ (hmle χ hχ)
  refine hle.trans ?_
  have hE : ∀ k, energyB Ω (fun p => ψn (φ k) p - kernelProj Ω (ψn (φ k)) p) =
      energyB Ω (ψn (φ k)) := fun k => (hnorm (φ k)).2.2
  simp only [hE]
  have hlim : Tendsto (fun k => m + ENNReal.ofReal (1 / ((φ k : ℝ) + 1))) atTop (𝓝 m) := by
    have h0 : Tendsto (fun k => ENNReal.ofReal (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    simpa using (tendsto_const_nhds (x := m)).add h0
  calc liminf (fun k => energyB Ω (ψn (φ k))) atTop
      ≤ liminf (fun k => m + ENNReal.ofReal (1 / ((φ k : ℝ) + 1))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => (hψnE (φ k)).le)
    _ = m := hlim.liminf_eq

end CrowdCollision
