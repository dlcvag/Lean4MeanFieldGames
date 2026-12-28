/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryLemma
import Papers.GomesRicciardi2026.RelaxedHolderSmooth

/-!
# `BoundaryHolder`, step (b2): the continuous extension of `H` to the closed box

Record: `docs/proposals/GR-BOUNDARY-HOLDER.md`.

The even reflection of a pair on `Ω` lives on the expanded box `U`, for the reflected Hamiltonian
`H̄(x,p) = H(fold x, p)`. The interior lemma `lem:holder` (smooth case) uses the Hamilton–Jacobi
inequality at every point of the tent paths, in particular at points of the interface hyperplanes,
where `fold x ∈ ∂Ω` and the hypotheses give nothing on `H`, which is only assumed on the open box.
`item6.5` (the Hölder variation of `H` in `x`) makes `H(·,p)` uniformly continuous on `Ω`, so it has
a unique continuous extension `Hext` to `Ω̄`.

* `Hext`: the limit of `H(y',p)` as `y' → y` within `Ω`;
* `tendsto_Hext`: the limit exists for `y ∈ Ω̄` (Cauchy criterion from the Hölder bound);
* `Hext_of_mem`: `Hext = H` on `Ω`;
* `Hext_holder`: the Hölder bound between `y ∈ Ω̄` and `y' ∈ Ω`;
* `Hext_convex`, `Hext_continuous`, `Hext_abs_le`, `Hext_young`: convexity, continuity in `p`, the
  growth bound and the Young bound pass to the limit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ}

/-- **The continuous extension of `H(·,p)` from `Ω` to `Ω̄`**: the limit of `H(y',p)` as `y' → y`
within `Ω` (junk where the limit does not exist; it exists on `Ω̄` under `item6.5`,
`tendsto_Hext`). -/
def Hext (a b : Point N) (H : Point N → Point N → ℝ) (y p : Point N) : ℝ :=
  limUnder (𝓝[boxOpen a b] y) (fun y' => H y' p)

section Extend

variable {a b : Point N} {H : Point N → Point N → ℝ} {CH θ ς : ℝ}

theorem closure_boxOpen_eq (hab : ∀ i, a i < b i) : closure (boxOpen a b) = Icc a b := by
  have h1 : boxOpen a b = Set.pi univ fun i => Ioo (a i) (b i) := rfl
  rw [h1, closure_pi_set, ← Set.pi_univ_Icc]
  congr 1
  funext i
  exact closure_Ioo (hab i).ne

theorem neBot_nhdsWithin_boxOpen (hab : ∀ i, a i < b i) {y : Point N} (hy : y ∈ Icc a b) :
    (𝓝[boxOpen a b] y).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_boxOpen_eq hab]
  exact hy

/-- The Hölder bound in the sup norm. -/
theorem holder_sup_bound (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {x y : Point N} (hx : x ∈ boxOpen a b) (hy : y ∈ boxOpen a b) (p : Point N) :
    |H x p - H y p| ≤ (CH * (1 + vnorm p) ^ θ * Real.sqrt N ^ ς) * ‖x - y‖ ^ ς := by
  refine (hH x hx y hy p).trans ?_
  have h1 : vnorm (x - y) ^ ς ≤ (Real.sqrt N * ‖x - y‖) ^ ς :=
    Real.rpow_le_rpow (vnorm_nonneg _) (vnorm_le_sqrt_mul_norm _) hς.le
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)] at h1
  have h2 : 0 ≤ CH * (1 + vnorm p) ^ θ :=
    mul_nonneg hCH (Real.rpow_nonneg (by linarith [vnorm_nonneg p]) _)
  calc CH * (1 + vnorm p) ^ θ * vnorm (x - y) ^ ς
      ≤ CH * (1 + vnorm p) ^ θ * (Real.sqrt N ^ ς * ‖x - y‖ ^ ς) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- **The limit defining `Hext` exists on `Ω̄`** (Cauchy criterion; `item6.5`). -/
theorem exists_tendsto_Hext (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {y : Point N} (hy : y ∈ Icc a b) (p : Point N) :
    ∃ L, Tendsto (fun y' => H y' p) (𝓝[boxOpen a b] y) (𝓝 L) := by
  have := neBot_nhdsWithin_boxOpen hab hy
  rw [← cauchy_map_iff_exists_tendsto]
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  set B : ℝ := CH * (1 + vnorm p) ^ θ * Real.sqrt N ^ ς with hB
  have hB0 : 0 ≤ B := by
    have := Real.rpow_nonneg (Real.sqrt_nonneg (N : ℝ)) ς
    have h2 : 0 ≤ (1 + vnorm p) ^ θ := Real.rpow_nonneg (by linarith [vnorm_nonneg p]) _
    positivity
  set δ : ℝ := (ε / (B + 1)) ^ (1 / ς) / 2 with hδ
  have hε' : 0 < ε / (B + 1) := div_pos hε (by linarith)
  have hδpos : 0 < δ := by
    have := Real.rpow_pos_of_pos hε' (1 / ς)
    positivity
  have h2δ : (2 * δ) ^ ς = ε / (B + 1) := by
    have : 2 * δ = (ε / (B + 1)) ^ (1 / ς) := by rw [hδ]; ring
    rw [this, ← Real.rpow_mul hε'.le, one_div, inv_mul_cancel₀ hς.ne', Real.rpow_one]
  refine ⟨(fun y' => H y' p) '' (boxOpen a b ∩ Metric.ball y δ), ?_, ?_⟩
  · exact Filter.image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds y hδpos))
  · rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ _ ⟨x', ⟨hx', hxb'⟩, rfl⟩
    rw [Real.dist_eq]
    have h1 := holder_sup_bound hCH hς hH hx hx' p
    have h3 : ‖x - x'‖ < 2 * δ := by
      have := dist_triangle_right x x' y
      rw [dist_eq_norm] at this
      rw [Metric.mem_ball] at hxb hxb'
      linarith
    have h4 : ‖x - x'‖ ^ ς ≤ (2 * δ) ^ ς := Real.rpow_le_rpow (norm_nonneg _) h3.le hς.le
    rw [h2δ] at h4
    calc |H x p - H x' p| ≤ B * ‖x - x'‖ ^ ς := h1
      _ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left h4 hB0
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

theorem tendsto_Hext (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {y : Point N} (hy : y ∈ Icc a b) (p : Point N) :
    Tendsto (fun y' => H y' p) (𝓝[boxOpen a b] y) (𝓝 (Hext a b H y p)) := by
  have := neBot_nhdsWithin_boxOpen hab hy
  obtain ⟨L, hL⟩ := exists_tendsto_Hext hab hCH hς hH hy p
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- `Hext = H` on the open box. -/
theorem Hext_of_mem (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {y : Point N} (hy : y ∈ boxOpen a b) (p : Point N) : Hext a b H y p = H y p := by
  have hyI : y ∈ Icc a b := AnalysisBase.Domains.boxOpen_subset_Icc a b hy
  have := neBot_nhdsWithin_boxOpen hab hyI
  have h1 := tendsto_Hext hab hCH hς hH hyI p
  have h2 : Tendsto (fun y' => H y' p) (𝓝[boxOpen a b] y) (𝓝 (H y p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun y' : Point N => (CH * (1 + vnorm p) ^ θ * Real.sqrt N ^ ς) *
        ‖y' - y‖ ^ ς) (𝓝[boxOpen a b] y) (𝓝 0) := by
      have hc : Continuous fun y' : Point N => (CH * (1 + vnorm p) ^ θ * Real.sqrt N ^ ς) *
          ‖y' - y‖ ^ ς :=
        continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
          (fun _ => Or.inr hς.le))
      have := (hc.tendsto y).mono_left (nhdsWithin_le_nhds (s := boxOpen a b))
      simpa [Real.zero_rpow hς.ne'] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with y' hy'
    rw [Real.dist_eq]
    exact holder_sup_bound hCH hς hH hy' hy p
  exact tendsto_nhds_unique h1 h2

/-- **The Hölder bound of the extension**: for `y ∈ Ω̄`, `y' ∈ Ω`,
`|Hext(y,p) - H(y',p)| ≤ C_H (1+|p|)^θ |y - y'|^ς`. -/
theorem Hext_holder (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {y y' : Point N} (hy : y ∈ Icc a b) (hy' : y' ∈ boxOpen a b) (p : Point N) :
    |Hext a b H y p - H y' p| ≤ CH * (1 + vnorm p) ^ θ * vnorm (y - y') ^ ς := by
  have := neBot_nhdsWithin_boxOpen hab hy
  have h1 := (tendsto_Hext hab hCH hς hH hy p).sub_const (H y' p) |>.abs
  have hc : Continuous fun z : Point N => CH * (1 + vnorm p) ^ θ * vnorm (z - y') ^ ς :=
    continuous_const.mul ((continuous_vnorm.comp (continuous_id.sub continuous_const)).rpow_const
      (fun _ => Or.inr hς.le))
  have h2 := (hc.tendsto y).mono_left (nhdsWithin_le_nhds (s := boxOpen a b))
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hH z hz y' hy' p

/-- Convexity passes to the limit. -/
theorem Hext_convex (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    (hconv : ∀ y ∈ boxOpen a b, ConvexOn ℝ univ (H y)) {y : Point N} (hy : y ∈ Icc a b) :
    ConvexOn ℝ univ (Hext a b H y) := by
  have := neBot_nhdsWithin_boxOpen hab hy
  refine ⟨convex_univ, fun p1 _ p2 _ s t hs ht hst => ?_⟩
  have h3 := tendsto_Hext hab hCH hς hH hy (s • p1 + t • p2)
  have h1 := tendsto_Hext hab hCH hς hH hy p1
  have h2 := tendsto_Hext hab hCH hς hH hy p2
  have h4 := (h1.const_mul s).add (h2.const_mul t)
  refine le_of_tendsto_of_tendsto h3 (by simpa [smul_eq_mul] using h4) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa [smul_eq_mul] using (hconv z hz).2 (mem_univ p1) (mem_univ p2) hs ht hst

/-- A growth bound passes to the limit. -/
theorem Hext_abs_le (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {G : Point N → ℝ} (hG : ∀ y ∈ boxOpen a b, ∀ p, |H y p| ≤ G p) {y : Point N}
    (hy : y ∈ Icc a b) (p : Point N) : |Hext a b H y p| ≤ G p := by
  have := neBot_nhdsWithin_boxOpen hab hy
  refine le_of_tendsto (tendsto_Hext hab hCH hς hH hy p).abs ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hG z hz p

/-- The Young bound passes to the limit. -/
theorem Hext_young (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {Y : Point N → ℝ} (hY : ∀ y ∈ boxOpen a b, ∀ g ξ : Point N, Y ξ ≤ H y g + g ⬝ ξ)
    {y : Point N} (hy : y ∈ Icc a b) (g ξ : Point N) : Y ξ ≤ Hext a b H y g + g ⬝ ξ := by
  have := neBot_nhdsWithin_boxOpen hab hy
  refine ge_of_tendsto ((tendsto_Hext hab hCH hς hH hy g).add_const (g ⬝ ξ)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hY z hz g ξ

/-- Continuity of `Hext(y,·)` (a convex function on `ℝᴺ`, bounded). -/
theorem Hext_continuous (hab : ∀ i, a i < b i) (hCH : 0 ≤ CH) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    (hconv : ∀ y ∈ boxOpen a b, ConvexOn ℝ univ (H y)) {y : Point N} (hy : y ∈ Icc a b) :
    Continuous (Hext a b H y) := by
  have h := (Hext_convex hab hCH hς hH hconv hy).continuousOn isOpen_univ
  exact continuousOn_univ.1 h

end Extend

end GomesRicciardiChallenge

end
