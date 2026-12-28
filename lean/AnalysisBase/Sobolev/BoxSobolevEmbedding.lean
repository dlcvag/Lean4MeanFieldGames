/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevPeriodicTorus
import AnalysisBase.Sobolev.TorusSobolevEmbedding

/-!
# Sobolev embeddings for `W^{1,r}` of a box

For `Ω = ∏ (aᵢ, bᵢ) ⊆ ℝ^N` (`N = n + 1 ≥ 1`) and `u ∈ W^{1,r}(Ω)`, the function class
`value u` belongs to `L^q(Ω)` and `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,r}(Ω)}`, with `C` depending on the
box, `r` and `q`, in these cases:

* `r < N` and `1 ≤ q ≤ N r / (N - r)` (the critical exponent included):
  `boxW1p_embedding_subcritical`;
* `r ≥ N` and every finite `q ≥ 1`: `boxW1p_embedding_ge_dim` (`N ≥ 2`), and for `N = 1`
  `boxW1p_embedding_dim_one`, which is also `L^∞`;
* all of these at once: `boxW1p_embedding`.

The proof does not redo Sobolev's inequality: a Sobolev function on the box is the restriction of a
Sobolev function on the torus (`exists_torus_of_boxW1p`, the periodic even reflection), and the
torus embeddings of `TorusSobolevEmbedding` apply.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev AnalysisBase.Sobolev.BoxSobolevPeriodic

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

/-- **Transfer of an embedding from the torus to the box.** If `W^{1,r}(𝕋^{n+1}) ↪ L^q(𝕋^{n+1})`
with constant `CT`, then `W^{1,r}(Ω) ↪ L^q(Ω)` for every box `Ω`. -/
theorem boxW1p_embedding_of_torus (hlt : ∀ i, a i < b i) {r q : ℝ≥0∞} [Fact (1 ≤ r)]
    (hq : 1 ≤ q) {CT : ℝ} (hCT : 0 < CT)
    (hT : ∀ U : Torus.W1p (n + 1) r, MemLp (Torus.value U) q (torusMeasure (n + 1)) ∧
      eLpNorm (Torus.value U) q (torusMeasure (n + 1)) ≤
        ENNReal.ofReal CT * ENNReal.ofReal ‖U‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BoxW1p a b r, MemLp (⇑(value u)) q (boxMeasure a b) ∧
      eLpNorm (⇑(value u)) q (boxMeasure a b) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ max 1 (ENNReal.ofReal (periodVol a b)) =
      ENNReal.ofReal m := by
    have htop : max 1 (ENNReal.ofReal (periodVol a b)) ≠ ⊤ :=
      (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne
    refine ⟨(max 1 (ENNReal.ofReal (periodVol a b))).toReal, ENNReal.toReal_pos
      (zero_lt_one.trans_le (le_max_left _ _)).ne' htop, (ENNReal.ofReal_toReal htop).symm⟩
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ embedConst a b = ENNReal.ofReal k := by
    have hK1 : (1 : ℝ≥0∞) ≤ embedConst a b := by
      unfold embedConst
      calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
        _ ≤ _ := mul_le_mul' (le_max_left _ _) (le_max_left _ _)
    refine ⟨(embedConst a b).toReal, ENNReal.toReal_pos (zero_lt_one.trans_le hK1).ne'
      embedConst_ne_top, (ENNReal.ofReal_toReal embedConst_ne_top).symm⟩
  refine ⟨m * CT * k, by positivity, fun u => ?_⟩
  obtain ⟨U, hlow, hnorm⟩ := exists_torus_of_boxW1p hlt u
  obtain ⟨hmem, hbound⟩ := hT U
  have h1 := hlow q hq
  rw [hm] at h1
  have hnorm' : ‖U‖ ≤ k * ‖u‖ := by
    rwa [hk, ENNReal.toReal_ofReal hk0.le] at hnorm
  have hU : ENNReal.ofReal ‖U‖ ≤ ENNReal.ofReal (k * ‖u‖) := ENNReal.ofReal_le_ofReal hnorm'
  have hfin : eLpNorm (⇑(value u)) q (boxMeasure a b) ≤
      ENNReal.ofReal (m * CT * k) * ENNReal.ofReal ‖u‖ := by
    calc eLpNorm (⇑(value u)) q (boxMeasure a b)
        ≤ ENNReal.ofReal m * eLpNorm (⇑(Torus.value U)) q (torusMeasure (n + 1)) := h1
      _ ≤ ENNReal.ofReal m * (ENNReal.ofReal CT * ENNReal.ofReal ‖U‖) :=
          mul_le_mul' le_rfl hbound
      _ ≤ ENNReal.ofReal m * (ENNReal.ofReal CT * ENNReal.ofReal (k * ‖u‖)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hU)
      _ = ENNReal.ofReal (m * CT * k) * ENNReal.ofReal ‖u‖ := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ m * CT), ENNReal.ofReal_mul hm0.le,
            ENNReal.ofReal_mul hk0.le]
          ring
  have hlt' : eLpNorm (⇑(value u)) q (boxMeasure a b) < ⊤ :=
    lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  exact ⟨hlt', hfin⟩

/-- **Sobolev embedding on a box, `r < N`, up to the critical exponent.** For `1 ≤ r < N` and
`1 ≤ q ≤ N r / (N - r)`: `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,r}(Ω)}`. -/
theorem boxW1p_embedding_subcritical (hlt : ∀ i, a i < b i) {r q : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r < ((n + 1 : ℕ) : ℝ≥0∞)) (hq1 : 1 ≤ q)
    (hq : q ≤ ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BoxW1p a b r, MemLp (⇑(value u)) q (boxMeasure a b) ∧
      eLpNorm (⇑(value u)) q (boxMeasure a b) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨CT, hCT, hT⟩ := torus_sobolev_embedding_subcritical_le (d := n + 1) (p := r) hr hq1 hq
  exact boxW1p_embedding_of_torus hlt hq1 hCT hT

/-- **Sobolev embedding on a box, `r ≥ N ≥ 2`, every finite exponent.** -/
theorem boxW1p_embedding_ge_dim (hlt : ∀ i, a i < b i) (hn : 1 ≤ n) {r q : ℝ≥0∞} [Fact (1 ≤ r)]
    (hdr : ((n + 1 : ℕ) : ℝ≥0∞) ≤ r) (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BoxW1p a b r, MemLp (⇑(value u)) q (boxMeasure a b) ∧
      eLpNorm (⇑(value u)) q (boxMeasure a b) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨CT, hCT, hT⟩ :=
    torus_sobolev_embedding_ge_dim (d := n + 1) (by omega) hdr hq1 (Or.inl hq_top)
  exact boxW1p_embedding_of_torus hlt hq1 hCT hT

/-- **Sobolev embedding on an interval, `N = 1`**: `W^{1,r}(a,b) ↪ L^∞` for every `1 ≤ r ≤ ∞`
(and so in every `L^q`, `1 ≤ q ≤ ∞`). -/
theorem boxW1p_embedding_dim_one {a b : Fin (0 + 1) → ℝ} (hlt : ∀ i, a i < b i) {r q : ℝ≥0∞}
    [Fact (1 ≤ r)] (hq1 : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BoxW1p a b r, MemLp (⇑(value u)) q (boxMeasure a b) ∧
      eLpNorm (⇑(value u)) q (boxMeasure a b) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨CT, hCT, hT⟩ := torus_sobolev_embedding_dim_one (p := r)
  refine boxW1p_embedding_of_torus hlt hq1 hCT fun U => ?_
  obtain ⟨hmem, hbound⟩ := hT U
  have hq_le : q ≤ ⊤ := le_top
  exact ⟨hmem.mono_exponent hq_le, (eLpNorm_le_eLpNorm_of_exponent_le hq_le).trans hbound⟩

/-- **Sobolev embedding on a box**, all cases at once. For `1 ≤ r`, `1 ≤ q < ∞`, and
`q ≤ N r / (N - r)` when `r < N`, `W^{1,r}(Ω) ↪ L^q(Ω)`. -/
theorem boxW1p_embedding (hlt : ∀ i, a i < b i) {r q : ℝ≥0∞} [Fact (1 ≤ r)] (hq1 : 1 ≤ q)
    (hq_top : q ≠ ⊤)
    (hcrit : r < ((n + 1 : ℕ) : ℝ≥0∞) →
      q ≤ ((n + 1 : ℕ) : ℝ≥0∞) * r / (((n + 1 : ℕ) : ℝ≥0∞) - r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BoxW1p a b r, MemLp (⇑(value u)) q (boxMeasure a b) ∧
      eLpNorm (⇑(value u)) q (boxMeasure a b) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  by_cases hr : r < ((n + 1 : ℕ) : ℝ≥0∞)
  · exact boxW1p_embedding_subcritical hlt hr hq1 (hcrit hr)
  · push Not at hr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact boxW1p_embedding_dim_one (a := a) (b := b) hlt hq1
    · exact boxW1p_embedding_ge_dim hlt hn hr hq1 hq_top

end

end AnalysisBase.Sobolev.BoxSobolev
