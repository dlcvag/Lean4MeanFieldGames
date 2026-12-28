/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualityMap
import AnalysisBase.Lp.ClarksonSecond
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral
import AnalysisBase.Monotone.Pullback
import AnalysisBase.Sobolev.Torus

/-!
# A coercive regularizer on the torus Sobolev space

The regularizer is the sum of the pullbacks of the real `Lᵖ` duality map by the value and
coordinate-gradient maps. The maximum graph norm includes the value component even in dimension
zero. Coercivity uses the difference pairing required by `IsCoerciveOperator`.
-/

noncomputable section

open MeasureTheory Filter
open AnalysisBase.Domains AnalysisBase.Monotone
open scoped ENNReal BigOperators

namespace AnalysisBase.Sobolev.Torus

/-- The standard `p`-power regularizer of the torus Sobolev space, as a sum of duality-map
pullbacks by the value and coordinate-gradient maps. -/
def regularizer {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p d (ENNReal.ofReal p)) : StrongDual ℝ (W1p d (ENNReal.ofReal p)) :=
  (AnalysisBase.Lp.dualityMap hp (value u)).comp value +
    ∑ i : Fin d, (AnalysisBase.Lp.dualityMap hp (gradient i u)).comp (gradient i)

/-- The regularizer has the expected sum of integral pairings. -/
theorem regularizer_apply {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u v : W1p d (ENNReal.ofReal p)) :
    regularizer hp u v =
      (∫ x, |value u x| ^ (p - 2) * value u x * value v x ∂torusMeasure d) +
      ∑ i : Fin d, ∫ x,
        |gradient i u x| ^ (p - 2) * gradient i u x * gradient i v x ∂torusMeasure d := by
  simp only [regularizer, add_apply, ContinuousLinearMap.comp_apply,
    sum_apply, AnalysisBase.Lp.dualityMap_apply]

/-- The regularizer is monotone on every set. -/
theorem isMonotoneOperator_regularizer {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (D : Set (W1p d (ENNReal.ofReal p))) : IsMonotoneOperator D (regularizer hp) := by
  have hv := (AnalysisBase.Lp.isMonotoneOperator_dualityMap hp Set.univ).pullback
    (value (d := d) (p := ENNReal.ofReal p))
  have hg (i : Fin d) := (AnalysisBase.Lp.isMonotoneOperator_dualityMap hp Set.univ).pullback
    (gradient (p := ENNReal.ofReal p) i)
  have hv' := hv.mono (show D ⊆ value ⁻¹' Set.univ from by simp)
  have hg' (i : Fin d) := (hg i).mono (show D ⊆ gradient i ⁻¹' Set.univ from by simp)
  convert hv'.add (IsMonotoneOperator.sum Finset.univ (fun i _ => hg' i)) using 1
  ext u v
  simp [regularizer]

/-- The regularizer is hemicontinuous on every set. -/
theorem isHemicontinuousOperator_regularizer {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (D : Set (W1p d (ENNReal.ofReal p))) : IsHemicontinuousOperator D (regularizer hp) := by
  have hv := (AnalysisBase.Lp.isHemicontinuousOperator_dualityMap hp Set.univ).pullback
    (value (d := d) (p := ENNReal.ofReal p))
  have hg (i : Fin d) := (AnalysisBase.Lp.isHemicontinuousOperator_dualityMap hp Set.univ).pullback
    (gradient (p := ENNReal.ofReal p) i)
  have hv' := hv.mono (show D ⊆ value ⁻¹' Set.univ from by simp)
  have hg' (i : Fin d) := (hg i).mono (show D ⊆ gradient i ⁻¹' Set.univ from by simp)
  convert hv'.add (IsHemicontinuousOperator.sum Finset.univ (fun i _ => hg' i)) using 1
  ext u v
  simp [regularizer]

/-- Pairing the regularizer with its input gives the sum of the component `p`-energies. -/
theorem regularizer_self {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p d (ENNReal.ofReal p)) :
    regularizer hp u u = ‖value u‖ ^ p + ∑ i : Fin d, ‖gradient i u‖ ^ p := by
  simp only [regularizer, add_apply, ContinuousLinearMap.comp_apply,
    sum_apply, AnalysisBase.Lp.dualityMap_self]

private theorem norm_eq_component {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    ‖u‖ = ‖value u‖ ∨ ∃ i : Fin d, ‖u‖ = ‖gradient i u‖ := by
  rcases isEmpty_or_nonempty (Fin d) with h | h
  · left
    rw [norm_eq]
    have hz : (fun i : Fin d => gradient i u) = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero, max_eq_left (norm_nonneg _)]
  · rcases max_choice ‖value u‖ ‖fun i : Fin d => gradient i u‖ with hv | hg
    · exact Or.inl ((norm_eq u).trans hv)
    · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (fun i : Fin d => gradient i u)).1
      exact Or.inr ⟨i, ((norm_eq u).trans hg).trans hi.symm⟩

/-- The regularizer energy bounds the `p`th power of the maximum Sobolev norm. -/
theorem norm_rpow_le_regularizer_self {d : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (u : W1p d (ENNReal.ofReal p)) :
    ‖u‖ ^ p ≤ regularizer hp u u := by
  rw [regularizer_self]
  rcases norm_eq_component u with hv | ⟨i, hi⟩
  · rw [hv]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
  · rw [hi]
    exact (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (gradient j u)) p)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p))

private theorem regularizer_sub_apply {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (u v : W1p d (ENNReal.ofReal p)) :
    (regularizer hp u - regularizer hp v) (u - v) =
      (AnalysisBase.Lp.dualityMap hp (value u) - AnalysisBase.Lp.dualityMap hp (value v))
        (value u - value v) +
      ∑ i : Fin d,
        (AnalysisBase.Lp.dualityMap hp (gradient i u) -
          AnalysisBase.Lp.dualityMap hp (gradient i v)) (gradient i u - gradient i v) := by
  simp only [regularizer, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, sum_apply, map_sub,
    Finset.sum_sub_distrib]
  ring

private theorem power_lower_bound_mono_base {p a b c : ℝ} (hp : 1 < p)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hca : c ≤ a) :
    (a ^ (p - 1) - c ^ (p - 1)) * (a - c) ≤
      (a ^ (p - 1) - b ^ (p - 1)) * (a - b) := by
  have hc : 0 ≤ c := hb.trans hbc
  have hac : c ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hc hca (by linarith)
  have hbc' : b ^ (p - 1) ≤ c ^ (p - 1) := Real.rpow_le_rpow hb hbc (by linarith)
  exact mul_le_mul (sub_le_sub_left hbc' _) (sub_le_sub_left hbc _)
    (sub_nonneg.mpr hca) (sub_nonneg.mpr (hbc'.trans hac))

/-- Once the first Sobolev norm dominates the second, a component carrying the maximum norm
provides the radial lower bound for the difference pairing. -/
theorem regularizer_sub_lower_bound {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (u v : W1p d (ENNReal.ofReal p)) (hvu : ‖v‖ ≤ ‖u‖) :
    (‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)) * (‖u‖ - ‖v‖) ≤
      (regularizer hp u - regularizer hp v) (u - v) := by
  rw [regularizer_sub_apply]
  have hv := AnalysisBase.Lp.isMonotoneOperator_dualityMap hp Set.univ
    (Set.mem_univ (value u)) (Set.mem_univ (value v))
  have hg (i : Fin d) := AnalysisBase.Lp.isMonotoneOperator_dualityMap hp Set.univ
    (Set.mem_univ (gradient i u)) (Set.mem_univ (gradient i v))
  rcases norm_eq_component u with hu | ⟨i, hi⟩
  · have hb := power_lower_bound_mono_base hp (norm_nonneg (value v)) (norm_value_le v) hvu
    rw [hu] at hb
    simpa only [hu] using hb.trans
      ((AnalysisBase.Lp.dualityMap_sub_lower_bound hp (value u) (value v)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hg j)))
  · have hb := power_lower_bound_mono_base hp (norm_nonneg (gradient i v))
      (norm_gradient_le v i) hvu
    rw [hi] at hb
    have hs := Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ i)
    simpa only [hi] using hb.trans
      ((AnalysisBase.Lp.dualityMap_sub_lower_bound hp (gradient i u) (gradient i v)).trans
      (hs.trans (le_add_of_nonneg_left hv)))

/-- The torus Sobolev regularizer is coercive on every nonempty set. -/
theorem isCoerciveOperator_regularizer {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {D : Set (W1p d (ENNReal.ofReal p))} (hD : D.Nonempty) :
    IsCoerciveOperator D (regularizer hp) := by
  apply isCoerciveOperator_of_power_lower_bound hD hp
  intro v hv
  exact ⟨‖v‖ ^ (p - 1), ‖v‖, ‖v‖, fun u _ hu => regularizer_sub_lower_bound hp u v hu⟩

/-- Every positive regularization of a monotone hemicontinuous operator on a nonempty closed
convex subset of the torus Sobolev space has a strong variational inequality solution. -/
theorem exists_strong_vi_regularizer {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {K : Set (W1p d (ENNReal.ofReal p))} (hK : Convex ℝ K)
    (hK_closed : IsClosed K) (hK_nonempty : K.Nonempty)
    {A : W1p d (ENNReal.ofReal p) → StrongDual ℝ (W1p d (ENNReal.ofReal p))}
    {ε : ℝ} (hε : 0 < ε) (hA_mono : IsMonotoneOperator K A)
    (hA_hemi : IsHemicontinuousOperator K A) :
    ∃ u ∈ K, ∀ v ∈ K, 0 ≤ (A + ε • regularizer (d := d) hp) u (v - u) := by
  exact exists_strong_vi_regularized (X := W1p d (ENNReal.ofReal p))
    (B := regularizer (d := d) hp)
    (reflexive (d := d) (p := ENNReal.ofReal p)
      (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top) hK hK_closed hε hA_mono hA_hemi
    (isMonotoneOperator_regularizer hp K) (isCoerciveOperator_regularizer hp hK_nonempty)
    (isHemicontinuousOperator_regularizer hp K)

private theorem mixed_power_lower_bound {x a c p q : ℝ} (hxp : 1 ≤ x) (ha : 0 ≤ a)
    (hac : a ≤ c) (hcx : c ≤ x) (hp : 1 < p) (hpq : p ≤ q)
    {C : ℝ} (hC : a ^ (q - 1) ≤ C) :
    (x ^ (p - 1) - C) * (x - c) ≤ (x ^ (q - 1) - a ^ (q - 1)) * (x - a) := by
  have hpow := Real.rpow_le_rpow_of_exponent_le hxp (sub_le_sub_right hpq 1)
  have hfirst : x ^ (p - 1) - C ≤ x ^ (q - 1) - a ^ (q - 1) := sub_le_sub hpow hC
  exact mul_le_mul hfirst (sub_le_sub_left hac _) (sub_nonneg.mpr hcx)
    (sub_nonneg.mpr (Real.rpow_le_rpow ha (hac.trans hcx) (by linarith)))

private theorem isCoerciveOperator_prod_of_power_lower_bound
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {A : X → StrongDual ℝ X} {B : Y → StrongDual ℝ Y}
    (hA : IsMonotoneOperator Set.univ A) (hB : IsMonotoneOperator Set.univ B)
    (hAl : ∀ u v, ‖v‖ ≤ ‖u‖ →
      (‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)) * (‖u‖ - ‖v‖) ≤ (A u - A v) (u - v))
    (hBl : ∀ u v, ‖v‖ ≤ ‖u‖ →
      (‖u‖ ^ (q - 1) - ‖v‖ ^ (q - 1)) * (‖u‖ - ‖v‖) ≤ (B u - B v) (u - v))
    {K : Set (X × Y)} (hK : K.Nonempty) :
    IsCoerciveOperator K (fun u : X × Y =>
      (A u.1).comp (ContinuousLinearMap.fst ℝ X Y) +
      (B u.2).comp (ContinuousLinearMap.snd ℝ X Y)) := by
  apply isCoerciveOperator_of_power_lower_bound hK (lt_min hp hq)
  intro w hw
  refine ⟨max (‖w.1‖ ^ (p - 1)) (‖w.2‖ ^ (q - 1)), ‖w‖, max 1 ‖w‖, ?_⟩
  intro u hu hR
  have hx1 : 1 ≤ ‖u‖ := (le_max_left _ _).trans hR
  have hwu : ‖w‖ ≤ ‖u‖ := (le_max_right _ _).trans hR
  have hwa : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
  have hwb : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
  have hAn := hA (Set.mem_univ u.1) (Set.mem_univ w.1)
  have hBn := hB (Set.mem_univ u.2) (Set.mem_univ w.2)
  change _ ≤ (A u.1 (u.1 - w.1) + B u.2 (u.2 - w.2)) -
    (A w.1 (u.1 - w.1) + B w.2 (u.2 - w.2))
  rw [add_sub_add_comm]
  change _ ≤ (A u.1 - A w.1) (u.1 - w.1) + (B u.2 - B w.2) (u.2 - w.2)
  rcases max_choice ‖u.1‖ ‖u.2‖ with hl | hr
  · have hn : ‖u‖ = ‖u.1‖ := hl
    have hb := mixed_power_lower_bound hx1 (norm_nonneg w.1) hwa hwu
      (lt_min hp hq) (min_le_left p q) (le_max_left _ (‖w.2‖ ^ (q - 1)))
    rw [hn] at hb
    simpa only [hn] using
      (hb.trans (hAl u.1 w.1 (by simpa [hn] using hwa.trans hwu))).trans
        (le_add_of_nonneg_right hBn)
  · have hn : ‖u‖ = ‖u.2‖ := hr
    have hb := mixed_power_lower_bound hx1 (norm_nonneg w.2) hwb hwu
      (lt_min hp hq) (min_le_right p q) (le_max_right (‖w.1‖ ^ (p - 1)) _)
    rw [hn] at hb
    simpa only [hn] using
      (hb.trans (hBl u.2 w.2 (by simpa [hn] using hwb.trans hwu))).trans
        (le_add_of_nonneg_left hAn)

/-- Positive regularization by the Lp duality map and the torus Sobolev regularizer gives
strong variational inequality solutions on every nonempty closed convex subset of the product. -/
theorem exists_strong_vi_product_regularizer {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} {r p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal p)]
    (hr : 1 < r) (hp : 1 < p)
    {K : Set (Lp ℝ (ENNReal.ofReal r) μ × W1p d (ENNReal.ofReal p))}
    (hK : Convex ℝ K) (hK_closed : IsClosed K) (hK_nonempty : K.Nonempty)
    {A : (Lp ℝ (ENNReal.ofReal r) μ × W1p d (ENNReal.ofReal p)) →
      StrongDual ℝ (Lp ℝ (ENNReal.ofReal r) μ × W1p d (ENNReal.ofReal p))}
    {ε : ℝ} (hε : 0 < ε) (hA_mono : IsMonotoneOperator K A)
    (hA_hemi : IsHemicontinuousOperator K A) :
    let B := fun u : Lp ℝ (ENNReal.ofReal r) μ × W1p d (ENNReal.ofReal p) =>
      (AnalysisBase.Lp.dualityMap hr u.1).comp (ContinuousLinearMap.fst ℝ _ _) +
      (regularizer hp u.2).comp (ContinuousLinearMap.snd ℝ _ _)
    ∃ u ∈ K, ∀ v ∈ K, 0 ≤ (A + ε • B) u (v - u) := by
  let X := Lp ℝ (ENNReal.ofReal r) μ
  let Y := W1p d (ENNReal.ofReal p)
  let F : X × Y →L[ℝ] X := ContinuousLinearMap.fst ℝ X Y
  let G : X × Y →L[ℝ] Y := ContinuousLinearMap.snd ℝ X Y
  let B := fun u : X × Y =>
    (AnalysisBase.Lp.dualityMap hr u.1).comp F + (regularizer hp u.2).comp G
  change ∃ u ∈ K, ∀ v ∈ K, 0 ≤ (A + ε • B) u (v - u)
  have hJm := (AnalysisBase.Lp.isMonotoneOperator_dualityMap hr Set.univ).pullback F
  have hBm := (isMonotoneOperator_regularizer hp Set.univ).pullback G
  have hJh := (AnalysisBase.Lp.isHemicontinuousOperator_dualityMap hr Set.univ).pullback F
  have hBh := (isHemicontinuousOperator_regularizer hp Set.univ).pullback G
  have hmono : IsMonotoneOperator K B := by
    exact (hJm.mono (show K ⊆ F ⁻¹' Set.univ from by simp)).add
        (hBm.mono (show K ⊆ G ⁻¹' Set.univ from by simp))
  have hhemi : IsHemicontinuousOperator K B := by
    exact (hJh.mono (show K ⊆ F ⁻¹' Set.univ from by simp)).add
        (hBh.mono (show K ⊆ G ⁻¹' Set.univ from by simp))
  have hcoer : IsCoerciveOperator K B :=
    isCoerciveOperator_prod_of_power_lower_bound hr hp
      (AnalysisBase.Lp.isMonotoneOperator_dualityMap hr Set.univ)
      (isMonotoneOperator_regularizer hp Set.univ)
      (fun u v _ => AnalysisBase.Lp.dualityMap_sub_lower_bound hr u v)
      (fun u v huv => regularizer_sub_lower_bound hp u v huv) hK_nonempty
  have : UniformConvexSpace X :=
    AnalysisBase.Lp.uniformConvexSpace_lp (μ := μ) (p := ENNReal.ofReal r)
      (ENNReal.one_lt_ofReal.mpr hr) ENNReal.ofReal_ne_top
  exact exists_strong_vi_regularized (X := X × Y)
    (AnalysisBase.FunctionalAnalysis.reflexive_prod (X := X) (Y := Y)
      (AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace (X := X))
      (reflexive (d := d) (p := ENNReal.ofReal p)
        (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top))
    hK hK_closed hε hA_mono hA_hemi hmono hcoer hhemi

end AnalysisBase.Sobolev.Torus

