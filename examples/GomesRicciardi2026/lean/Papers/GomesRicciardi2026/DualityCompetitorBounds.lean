/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityLayerAssemble

/-!
# Signs and bounds of the inflow layer (competitor of `gap:properness`)

Record: `docs/proposals/GR-DUALITY-3.md`, section 2. For a continuous extension `J` of the
inflow `j` and the data of `HypothesisPositive`:

* `faceA`, `faceB` take values in `[0, Cd]` on `Q̄_T` (the points `(t, x|_{x_i = a_i})` lie in the
  lateral set): this uses `j_nonneg` and the **upper** bound of `j_bounds`;
* `inflow i ≥ 0`, so `massBulk ≥ 0`: **the sign of `m̄` needs only `m0_nonneg` and `j_nonneg`**;
* `inflow`, `massBulk` and `fluxComp` are bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {J : SpaceTime N → ℝ} {Cd : ℝ}

theorem mem_lateralSet_faceA (hab : ∀ i, a i < b i) {z : SpaceTime N}
    (hz : z ∈ closedCylinder a b T) (i : Fin N) :
    ((z.1, update z.2 i (a i)) : SpaceTime N) ∈ lateralSet a b T := by
  refine ⟨hz.1, ?_, ?_⟩
  · intro k _
    by_cases h : k = i
    · subst h; simp [(hab k).le]
    · simp only [update_of_ne h]; exact hz.2 k (mem_univ k)
  · intro hmem
    have := hmem i (mem_univ i)
    simp at this

theorem mem_lateralSet_faceB (hab : ∀ i, a i < b i) {z : SpaceTime N}
    (hz : z ∈ closedCylinder a b T) (i : Fin N) :
    ((z.1, update z.2 i (b i)) : SpaceTime N) ∈ lateralSet a b T := by
  refine ⟨hz.1, ?_, ?_⟩
  · intro k _
    by_cases h : k = i
    · subst h; simp [(hab k).le]
    · simp only [update_of_ne h]; exact hz.2 k (mem_univ k)
  · intro hmem
    have := hmem i (mem_univ i)
    simp at this

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ}
  {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

section Bounds

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
  (hJ : ∀ z ∈ lateralSet a b T, J z = j z)

include hp hpos hJ

theorem faceA_bounds {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) (i : Fin N) :
    0 ≤ faceA a J i z ∧ faceA a J i z ≤ Cd := by
  have hm := mem_lateralSet_faceA hp.box_nondeg hz i
  unfold faceA
  rw [hJ _ hm]
  exact ⟨hp.j_nonneg _ hm, (hpos.j_bounds _ hm).2⟩

theorem faceB_bounds {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) (i : Fin N) :
    0 ≤ faceB b J i z ∧ faceB b J i z ≤ Cd := by
  have hm := mem_lateralSet_faceB hp.box_nondeg hz i
  unfold faceB
  rw [hJ _ hm]
  exact ⟨hp.j_nonneg _ hm, (hpos.j_bounds _ hm).2⟩

theorem inflow_nonneg {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) (i : Fin N) :
    0 ≤ inflow a b J i z := by
  have hℓ : 0 < b i - a i := sub_pos.2 (hp.box_nondeg i)
  obtain ⟨hA0, -⟩ := faceA_bounds hp hpos hJ hz i
  obtain ⟨hB0, -⟩ := faceB_bounds hp hpos hJ hz i
  unfold inflow
  have h1 := dlayer_nonpos hℓ (z.2 i - a i)
  have h2 := dlayer_nonpos hℓ (b i - z.2 i)
  nlinarith [mul_nonneg hA0 (neg_nonneg.2 h1), mul_nonneg hB0 (neg_nonneg.2 h2)]

theorem exists_inflow_bound : ∃ c : ℝ, ∀ z ∈ closedCylinder a b T, ∀ i, inflow a b J i z ≤ c := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_dlayer
  have hCd : 0 ≤ Cd := hpos.C_pos.le
  refine ⟨∑ i, 2 * Cd * (M / (b i - a i)), fun z hz i => ?_⟩
  have hℓ : 0 < b i - a i := sub_pos.2 (hp.box_nondeg i)
  obtain ⟨hA0, hA1⟩ := faceA_bounds hp hpos hJ hz i
  obtain ⟨hB0, hB1⟩ := faceB_bounds hp hpos hJ hz i
  have h1 := hM (b i - a i) (z.2 i - a i) hℓ
  have h2 := hM (b i - a i) (b i - z.2 i) hℓ
  have h1' := dlayer_nonpos hℓ (z.2 i - a i)
  have h2' := dlayer_nonpos hℓ (b i - z.2 i)
  rw [abs_of_nonpos h1'] at h1
  rw [abs_of_nonpos h2'] at h2
  have e1 : faceA a J i z * -dlayer (b i - a i) (z.2 i - a i) ≤ Cd * (M / (b i - a i)) :=
    mul_le_mul hA1 h1 (by linarith) hCd
  have e2 : faceB b J i z * -dlayer (b i - a i) (b i - z.2 i) ≤ Cd * (M / (b i - a i)) :=
    mul_le_mul hB1 h2 (by linarith) hCd
  have hterm : inflow a b J i z ≤ 2 * Cd * (M / (b i - a i)) := by
    unfold inflow; nlinarith
  refine hterm.trans ?_
  exact Finset.single_le_sum (f := fun i => 2 * Cd * (M / (b i - a i)))
    (fun k _ => by have := sub_pos.2 (hp.box_nondeg k); positivity) (Finset.mem_univ i)

theorem massBulk_nonneg {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) :
    0 ≤ massBulk a b J z := by
  unfold massBulk
  refine Finset.sum_nonneg fun i _ => ?_
  refine intervalIntegral.integral_nonneg hz.1.1 fun s hs => ?_
  exact inflow_nonneg hp hpos hJ (z := (s, z.2)) ⟨⟨hs.1, hs.2.trans hz.1.2⟩, hz.2⟩ i

theorem exists_massBulk_bound :
    ∃ Mm : ℝ, ∀ z ∈ closedCylinder a b T, massBulk a b J z ≤ Mm := by
  obtain ⟨c, hc⟩ := exists_inflow_bound hp hpos hJ
  refine ⟨(Fintype.card (Fin N) : ℝ) * (|T| * |c|), fun z hz => ?_⟩
  unfold massBulk
  have hterm : ∀ i : Fin N, ∫ s in (0 : ℝ)..z.1, inflow a b J i (s, z.2) ≤ |T| * |c| := by
    intro i
    have hb : ∀ s ∈ Set.uIoc (0 : ℝ) z.1, ‖inflow a b J i (s, z.2)‖ ≤ |c| := by
      intro s hs
      rw [Set.uIoc_of_le hz.1.1] at hs
      have hsz : (s, z.2) ∈ closedCylinder a b T :=
        ⟨⟨hs.1.le, hs.2.trans hz.1.2⟩, hz.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (inflow_nonneg hp hpos hJ hsz i)]
      exact (hc _ hsz i).trans (le_abs_self c)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at this
    refine (le_abs_self _).trans (this.trans ?_)
    rw [sub_zero]
    have h3 : |z.1| ≤ |T| := by
      rw [abs_of_nonneg hz.1.1]; exact hz.1.2.trans (le_abs_self T)
    calc |c| * |z.1| ≤ |c| * |T| := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = |T| * |c| := mul_comm _ _
  calc ∑ i : Fin N, ∫ s in (0 : ℝ)..z.1, inflow a b J i (s, z.2)
      ≤ ∑ _i : Fin N, |T| * |c| := Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card (Fin N) : ℝ) * (|T| * |c|) := by simp

theorem fluxComp_abs_le {z : SpaceTime N} (hz : z ∈ closedCylinder a b T) (i : Fin N) :
    |fluxComp a b J i z| ≤ 2 * Cd := by
  obtain ⟨hA0, hA1⟩ := faceA_bounds hp hpos hJ hz i
  obtain ⟨hB0, hB1⟩ := faceB_bounds hp hpos hJ hz i
  have l0 := layer_nonneg (b i - a i) (z.2 i - a i)
  have l1 := layer_le_one (b i - a i) (z.2 i - a i)
  have k0 := layer_nonneg (b i - a i) (b i - z.2 i)
  have k1 := layer_le_one (b i - a i) (b i - z.2 i)
  unfold fluxComp
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hA0 l0, mul_nonneg hB0 k0,
    mul_le_mul hA1 l1 l0 (by linarith), mul_le_mul hB1 k1 k0 (by linarith), hpos.C_pos]

end Bounds

end GomesRicciardiChallenge
end
