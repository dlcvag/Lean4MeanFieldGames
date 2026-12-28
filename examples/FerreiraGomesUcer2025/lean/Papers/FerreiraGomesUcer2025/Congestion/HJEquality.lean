/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.HJInequality

/-!
# Hamilton–Jacobi equality on positive density

The decreasing correction uses only positive-density sublevels. Its positive
truncations are admissible tests with unchanged value function. At correction
zero the finite Hamiltonian extension supplies the limit, which bounds the
correction gap from below and need not equal that gap.
-/

open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian StationaryMFGChallenge.Solutions.Strong

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- The decreasing correction at residual level `-k`, with the original density
as fallback when the positive sublevel set is empty. -/
noncomputable def lowerCorrection (g : ℝ → ℝ) (m k : ℝ) : ℝ := by
  classical
  exact if {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty
    then min m (minimalCorrection g 0 (-k)) else m

/-- On a nonempty sublevel the correction is the minimum with its threshold. -/
theorem lowerCorrection_eq_min {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty) :
    lowerCorrection g m k = min m (minimalCorrection g 0 (-k)) := by
  simp [lowerCorrection, hne]

/-- The decreasing correction never exceeds the original density. -/
theorem lowerCorrection_le {g : ℝ → ℝ} {m k : ℝ} :
    lowerCorrection g m k ≤ m := by
  classical
  unfold lowerCorrection
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- A nonnegative original density has a nonnegative decreasing correction. -/
theorem lowerCorrection_nonneg {g : ℝ → ℝ} {m k : ℝ} (hm : 0 ≤ m) :
    0 ≤ lowerCorrection g m k := by
  classical
  unfold lowerCorrection
  split_ifs with hne
  · exact le_min hm (minimalCorrection_nonneg hne)
  · exact hm

/-- Above the correction the residual is nonpositive, using the old upper bound
on the branch where the original density is the minimum. -/
theorem lowerCorrection_sublevels {g : ℝ → ℝ} {m k : ℝ} (hk : 0 ≤ k)
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (hb : ∀ a : ℝ, 0 < a → m ≤ a → g a ≤ 0) :
    ∀ a : ℝ, 0 < a → lowerCorrection g m k ≤ a → g a ≤ 0 := by
  intro a hapos hμa
  rw [lowerCorrection_eq_min hne] at hμa
  rcases min_le_iff.mp hμa with hma | hta
  · exact hb a hapos hma
  · exact (((minimalCorrection_le_iff hne ha hc hapos).mp hta).2).trans (by linarith)

/-- A strict decrease puts every positive density above the correction in the
negative residual sublevel, even when the correction itself is zero. -/
theorem lowerCorrection_strict_sublevels {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (hlt : lowerCorrection g m k < m) :
    ∀ a : ℝ, 0 < a → lowerCorrection g m k ≤ a → g a ≤ -k := by
  have ht : minimalCorrection g 0 (-k) < m := by
    rw [lowerCorrection_eq_min hne] at hlt
    exact (min_lt_iff.mp hlt).resolve_left (lt_irrefl m)
  rw [lowerCorrection_eq_min hne, min_eq_right ht.le]
  intro a hapos hta
  exact ((minimalCorrection_le_iff hne ha hc hapos).mp hta).2

/-- At positive correction density the signed residual product is nonnegative. -/
theorem lowerCorrection_product_nonneg {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (hpos : 0 < lowerCorrection g m k) :
    0 ≤ (lowerCorrection g m k - m) * (k + g (lowerCorrection g m k)) := by
  rcases (lowerCorrection_le (g := g) (m := m) (k := k)).eq_or_lt with he | hlt
  · rw [he, sub_self, zero_mul]
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
      (by linarith [lowerCorrection_strict_sublevels hne ha hc hlt _ hpos le_rfl])

/-- Equality of the correction and a positive original density forces the
residual to be at least the negative level. -/
theorem neg_le_of_lowerCorrection_eq {g : ℝ → ℝ} {m k : ℝ}
    (hm : 0 < m)
    (hne : {a : ℝ | 0 < a ∧ 0 ≤ a ∧ g a ≤ -k}.Nonempty)
    (ha : AntitoneOn g (Ioi 0)) (hc : ContinuousOn g (Ioi 0))
    (he : lowerCorrection g m k = m) : -k ≤ g m := by
  by_contra h
  have hlt : g m < -k := lt_of_not_ge h
  have hmt : m ≤ minimalCorrection g 0 (-k) := by
    calc
      m = min m (minimalCorrection g 0 (-k)) :=
        he.symm.trans (lowerCorrection_eq_min hne)
      _ ≤ minimalCorrection g 0 (-k) := min_le_right _ _
  have ht : minimalCorrection g 0 (-k) = m :=
    le_antisymm (minimalCorrection_le_of_mem hm hm.le hlt.le) hmt
  have hl := minimalCorrection_eq_level (m := 0) le_rfl hne ha hc (by simpa [ht] using hm)
  rw [ht] at hl
  linarith

/-- The decreasing Hamiltonian correction is almost everywhere measurable. -/
theorem aestronglyMeasurable_hamiltonian_lowerCorrection {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} (k : ℝ)
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hu : AEStronglyMeasurable u (cubeMeasure d))
    (hV : AEStronglyMeasurable V (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d)) :
    AEStronglyMeasurable (fun x =>
      lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (cubeMeasure d) := by
  have ht := aestronglyMeasurable_hamiltonian_correction hmon hcong (-k)
    (m := fun _ => 0) aestronglyMeasurable_const hu hV hDu
  apply (hm.aemeasurable.min ht.aemeasurable).aestronglyMeasurable.congr
  filter_upwards [hamiltonian_sublevel_nonempty hmon hcong] with x hx
  exact (lowerCorrection_eq_min (hx (Du x) 0 (u x) (V x) (-k))).symm

/-- Domination by the nonnegative original density gives the density exponent. -/
theorem memLp_hamiltonian_lowerCorrection {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} (k : ℝ)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : AEStronglyMeasurable u (cubeMeasure d))
    (hV : AEStronglyMeasurable V (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hm0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x) :
    MemLp (fun x => lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) := by
  apply hm.mono' (aestronglyMeasurable_hamiltonian_lowerCorrection hmon hcong k
    hm.aestronglyMeasurable hu hV hDu)
  filter_upwards [hm0] with x hx
  rw [Real.norm_of_nonneg (lowerCorrection_nonneg hx)]
  exact lowerCorrection_le

/-- Above the decreasing correction the Hamiltonian obeys the solution upper
bound; on the strict-decrease set it obeys the stronger negative-level bound. -/
theorem hamiltonian_lowerCorrection_bounds {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    ∀ᵐ x ∂cubeMeasure d,
      let μ := lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
      (∀ a : ℝ, 0 < a → μ ≤ a → H x (Du x) a ≤ V x - u x) ∧
      (μ < m x → ∀ a : ℝ, 0 < a → μ ≤ a → H x (Du x) a ≤ V x - u x - k) := by
  filter_upwards [hb, hamiltonian_sublevel_nonempty hmon hcong,
    SimplePower.hamiltonian_antitone hmon, hmon.continuous_H_pm] with x hbx hn ha hc
  let g := fun a => u x + H x (Du x) a - V x
  have hne := hn (Du x) 0 (u x) (V x) (-k)
  have hanti : AntitoneOn g (Ioi 0) := by
    intro a ha' b hb' hab
    dsimp [g]
    linarith [ha (Du x) ha' hb' hab]
  have hcont : ContinuousOn g (Ioi 0) :=
    (continuousOn_const.add (hc.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h))).sub
        continuousOn_const
  constructor
  · intro a ha' hμa
    have h := lowerCorrection_sublevels hk hne hanti hcont
      (fun a ha' hma => show g a ≤ 0 by dsimp [g]; linarith [hbx a ha' hma]) a ha' hμa
    linarith
  · intro hlt a ha' hμa
    have h := lowerCorrection_strict_sublevels hne hanti hcont hlt a ha' hμa
    linarith

/-- The decreasing correction has dual-density weighted momentum energy,
including where it is zero. -/
theorem memLp_weightedEnergy_lowerCorrection {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d))
    (hm0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    let μ : Field d := fun x =>
      lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
    MemLp (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (μ x ^ hcong.τ + 1)) (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
  apply memLp_weightedEnergy_of_density_bounds hmon hcong
    (memLp_hamiltonian_lowerCorrection hmon hcong k hm hu.aestronglyMeasurable
      hV.aestronglyMeasurable hDu hm0) hu hV hDu
  · exact hm0.mono fun _ hx => lowerCorrection_nonneg hx
  · exact (hamiltonian_lowerCorrection_bounds hmon hcong hk hb).mono fun _ hx => hx.1

/-- Every positive truncation of the decreasing correction is an admissible
pair with the original value function. -/
theorem exists_lowerCorrection_truncation {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∃ v ∈ Kc hcong, v.2 = w.2 ∧ densityRep hcong v =ᵐ[cubeMeasure d]
      (fun x => max (lowerCorrection
        (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
        (densityRep hcong w x) k) δ) := by
  let μ : Field d := fun x => lowerCorrection
    (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
    (densityRep hcong w x) k
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hDu : AEStronglyMeasurable (gradientRep hcong w) (cubeMeasure d) :=
    (SimplePower.measurable_gradientRep (spaceData hcong) w).aestronglyMeasurable
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  have hμ := memLp_hamiltonian_lowerCorrection hmon hcong k hm
    hu.aestronglyMeasurable hV.aestronglyMeasurable hDu hm0
  have hμ0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ μ x :=
    hm0.mono fun _ hx => lowerCorrection_nonneg hx
  let hμt := (AnalysisBase.Domains.cubeToTorus_memLp_iff μ _).mpr hμ
  let z : X hcong := (hμt.toLp (AnalysisBase.Domains.cubeToTorus μ), w.2)
  have hzrep : densityRep hcong z =ᵐ[cubeMeasure d] μ := by
    apply (AnalysisBase.Domains.cubeToTorus_ae_eq_iff _ _).mp
    rw [SimplePower.cubeToTorus_densityRep]
    exact hμt.coeFn_toLp
  have hzK : z ∈ K hcong := by
    have ht := (AnalysisBase.Domains.cubeToTorus_ae_iff μ (fun r => 0 ≤ r)).mpr hμ0
    filter_upwards [hμt.coeFn_toLp, ht] with x hx ht
    exact hx.symm ▸ ht
  have he := memLp_weightedEnergy_lowerCorrection hmon hcong hk hm hu hV hDu hm0
    (hamiltonian_density_bounds_of_weak_vi hmon hcong hV hw hvi)
  have hzenergy : MemLp
      (fun x => ‖gradientRep hcong z x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (densityRep hcong z x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    apply he.ae_eq
    filter_upwards [hzrep] with x hx
    change ‖gradientRep hcong w x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (μ x ^ hcong.τ + 1) =
      ‖gradientRep hcong w x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (densityRep hcong z x ^ hcong.τ + 1)
    rw [hx]
  refine ⟨truncation hcong z δ, truncation_mem_Kc hcong hzK hδ hzenergy, rfl, ?_⟩
  filter_upwards [densityRep_truncation hcong z δ, hzrep] with x ht hz
  rw [ht, hz]

/-- Positive density truncations up to one have a common integrable residual
majorant whenever an upper bound holds at every positive density above the chosen one. -/
theorem exists_density_truncation_majorant {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hcong : HypothesisCongestionGrowth H DpH J)
    {m μ u V : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hμ : MemLp μ (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → μ x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    ∃ bound : Field d, Integrable bound (cubeMeasure d) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᵐ x ∂cubeMeasure d,
        ‖(u x + H x (Du x) (max (μ x) δ) - V x) * (max (μ x) δ - m x)‖ ≤
          bound x := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  have hM : MemLp (fun x => ‖μ x‖ + 1)
      (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) := by
    simpa only [Pi.add_def] using hμ.norm.add (memLp_const 1)
  have hMpow : MemLp (fun x => (‖μ x‖ + 1) ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    have hnorm : ∀ x, ‖‖μ x‖ + 1‖ = ‖μ x‖ + 1 :=
      fun x => Real.norm_of_nonneg (by positivity)
    simpa only [ENNReal.toReal_ofReal hcong.hβ.le,
      ← ENNReal.ofReal_div_of_pos hcong.hβ, betaBar, betaBar', hnorm]
      using hM.norm_rpow_div (ENNReal.ofReal hcong.β)
  let B : Field d := fun x => ‖u x‖ + ‖V x‖ +
    hcong.C * ((‖μ x‖ + 1) ^ hcong.β + 1)
  let N : Field d := fun x => ‖μ x‖ + ‖m x‖ + 1
  have hB : MemLp B (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) :=
    (hu.norm.add hV.norm).add ((hMpow.add (memLp_const 1)).const_mul hcong.C)
  have hN : MemLp N (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) :=
    (hμ.norm.add hm.norm).add (memLp_const 1)
  let := (SimplePower.ofReal_betaBar_holderConjugate hcong.hβ).symm
  refine ⟨fun x => B x * N x, hB.integrable_mul hN, ?_⟩
  intro δ hδ hδ1
  filter_upwards [hb, hcong.H_lower] with x hbx hl
  let a := max (μ x) δ
  have ha : 0 < a := hδ.trans_le (le_max_right _ _)
  have haM : a ≤ ‖μ x‖ + 1 := max_le
    ((le_abs_self (μ x)).trans (le_add_of_nonneg_right zero_le_one))
    (hδ1.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hpow := Real.rpow_le_rpow ha.le haM hcong.hβ.le
  have hg : u x + H x (Du x) a - V x ≤ 0 := by
    linarith [hbx a ha (le_max_left _ _)]
  have hlow : -(hcong.C * ((‖μ x‖ + 1) ^ hcong.β + 1)) ≤ H x (Du x) a := by
    have h := hl (Du x) a ha
    have hn : 0 ≤ (1 / hcong.C) * (1 / (a ^ hcong.τ + 1)) *
        ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) := by
      have hC := hcong.hC
      positivity
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) hcong.hC.le
    linarith
  have hB0 : 0 ≤ B x := by
    dsimp [B]
    have hC := hcong.hC
    positivity
  have hgB : ‖u x + H x (Du x) a - V x‖ ≤ B x := by
    rw [Real.norm_eq_abs, abs_of_nonpos hg]
    dsimp [B]
    simp only [Real.norm_eq_abs] at hlow
    linarith [neg_le_abs (u x), le_abs_self (V x)]
  have hdiff : ‖a - m x‖ ≤ N x := by
    calc
      ‖a - m x‖ ≤ ‖a‖ + ‖m x‖ := norm_sub_le _ _
      _ = a + ‖m x‖ := by rw [Real.norm_of_nonneg ha.le]
      _ ≤ (‖μ x‖ + 1) + ‖m x‖ := add_le_add haM le_rfl
      _ = N x := by dsimp [N]; ring
  change ‖(u x + H x (Du x) a - V x) * (a - m x)‖ ≤ B x * N x
  rw [norm_mul]
  exact mul_le_mul hgB hdiff (norm_nonneg _) hB0

/-- The residual product converges to a finite limit which dominates the
correction gap. This includes zero correction and positive original density. -/
theorem lowerCorrection_residual_limit {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x)
    (hb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → m x ≤ a →
      H x (Du x) a ≤ V x - u x) :
    ∀ᵐ x ∂cubeMeasure d,
      let μ := lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
      let R := u x + SimplePower.Hfin H x (Du x) μ - V x
      Tendsto (fun δ : ℝ => (u x + H x (Du x) (max μ δ) - V x) *
        (max μ δ - m x)) (𝓝[>] (0 : ℝ)) (𝓝 (R * (μ - m x))) ∧
      k * (m x - μ) ≤ R * (μ - m x) := by
  filter_upwards [hm0, hamiltonian_lowerCorrection_bounds hmon hcong hk hb,
    SimplePower.hamiltonian_antitone hmon] with x hmx hbx hax
  let μ := lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
  have hμ0 : 0 ≤ μ := lowerCorrection_nonneg hmx
  have ht := tendsto_hamiltonian_truncation_of_density_bounds x (Du x)
    hμ0 (hax (Du x)) hbx.1
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hmax : Tendsto (fun δ : ℝ => max μ δ) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
    simpa only [max_eq_left hμ0] using (tendsto_const_nhds (x := μ)).max hid
  refine ⟨((ht.const_add (u x)).sub_const (V x)).mul (hmax.sub_const (m x)), ?_⟩
  change k * (m x - μ) ≤ (u x + SimplePower.Hfin H x (Du x) μ - V x) * (μ - m x)
  rcases (lowerCorrection_le (g := fun a => u x + H x (Du x) a - V x)
    (m := m x) (k := k)).eq_or_lt with he | hlt
  · change μ = m x at he
    simp only [he, sub_self, mul_zero, le_refl]
  · have hle := (hext_eq_coe_Hfin_and_le_of_density_bounds x (Du x)
      hμ0 (hax (Du x)) (hbx.2 hlt)).2
    have hprod := mul_le_mul_of_nonpos_right hle
      (show μ - m x ≤ 0 from sub_nonpos.mpr hlt.le)
    nlinarith

/-- Dominated tests with a limit bounded below by a positive multiple of a
nonnegative density gap force that gap to vanish almost everywhere. -/
theorem density_eq_of_dominated_lower_tests {d : ℕ} {m μ : Field d} {k : ℝ}
    (hk : 0 < k)
    (hgap : Integrable (fun x => m x - μ x) (cubeMeasure d))
    (horder : ∀ᵐ x ∂cubeMeasure d, μ x ≤ m x)
    {F : ℕ → Field d} {f bound : Field d}
    (hF : ∀ n, AEStronglyMeasurable (F n) (cubeMeasure d))
    (hf : Integrable f (cubeMeasure d))
    (hbound : Integrable bound (cubeMeasure d))
    (hdom : ∀ n, ∀ᵐ x ∂cubeMeasure d, ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂cubeMeasure d, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hlower : ∀ᵐ x ∂cubeMeasure d, k * (m x - μ x) ≤ f x)
    (htest : ∀ n, (∫ x, F n x ∂cubeMeasure d) ≤ 0) :
    μ =ᵐ[cubeMeasure d] m := by
  have hI : (∫ x, f x ∂cubeMeasure d) ≤ 0 :=
    le_of_tendsto (tendsto_integral_of_dominated_convergence bound hF hbound hdom hlim)
      (Eventually.of_forall htest)
  have hle : (∫ x, k * (m x - μ x) ∂cubeMeasure d) ≤ 0 :=
    (integral_mono_ae (hgap.const_mul k) hf hlower).trans hI
  have hn : ∀ᵐ x ∂cubeMeasure d, 0 ≤ k * (m x - μ x) :=
    horder.mono fun _ hx => mul_nonneg hk.le (sub_nonneg.mpr hx)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hgap.const_mul k)).mp
    (le_antisymm hle (integral_nonneg_of_ae hn))
  filter_upwards [hz] with x hx
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hk.ne')).symm

/-- A weak variational solution equals every decreasing correction at a
strictly negative residual level. -/
theorem lowerCorrection_eq_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k : ℝ} (hk : 0 < k) :
    (fun x => lowerCorrection
      (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
      (densityRep hcong w x) k) =ᵐ[cubeMeasure d] densityRep hcong w := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  let m := densityRep hcong w
  let u := valueRep hcong w
  let Du := gradientRep hcong w
  let μ : Field d := fun x => lowerCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → Field d := fun n x =>
    (u x + H x (Du x) (max (μ x) (step n)) - V x) * (max (μ x) (step n) - m x)
  let f : Field d := fun x =>
    (u x + SimplePower.Hfin H x (Du x) (μ x) - V x) * (μ x - m x)
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hDu : AEStronglyMeasurable Du (cubeMeasure d) :=
    (SimplePower.measurable_gradientRep (spaceData hcong) w).aestronglyMeasurable
  have hm0 := SimplePower.densityRep_nonneg (spaceData hcong) hw
  have hb := hamiltonian_density_bounds_of_weak_vi hmon hcong hV hw hvi
  have hμ := memLp_hamiltonian_lowerCorrection hmon hcong k hm
    hu.aestronglyMeasurable hV.aestronglyMeasurable hDu hm0
  have hμ0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ μ x :=
    hm0.mono fun _ hx => lowerCorrection_nonneg hx
  have hμb : ∀ᵐ x ∂cubeMeasure d, ∀ a : ℝ, 0 < a → μ x ≤ a →
      H x (Du x) a ≤ V x - u x :=
    (hamiltonian_lowerCorrection_bounds hmon hcong hk.le hb).mono fun _ hx => hx.1
  have hH := memLp_Hfin_of_density_bounds hmon hcong hμ hu hV hDu hμ0 hμb
  have hf : Integrable f (cubeMeasure d) := by
    let := (SimplePower.ofReal_betaBar_holderConjugate hcong.hβ).symm
    exact ((hu.add hH).sub hV).integrable_mul (hμ.sub hm)
  have hstep0 (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  have hstep1 (n : ℕ) : step n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : Tendsto step atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hstep0⟩
  have htest (n : ℕ) : Integrable (F n) (cubeMeasure d) ∧
      (∫ x, F n x ∂cubeMeasure d) ≤ 0 := by
    obtain ⟨v, hv, hvalue, hrep⟩ :=
      exists_lowerCorrection_truncation hmon hcong hV hw hvi hk.le (hstep0 n)
    obtain ⟨hvf, hle⟩ := same_value_density_test hmon hcong hV hv hvalue hvi
    have heq : (fun x => (valueRep hcong w x +
        H x (gradientRep hcong w x) (densityRep hcong v x) - V x) *
          (densityRep hcong v x - densityRep hcong w x)) =ᵐ[cubeMeasure d] F n := by
      filter_upwards [hrep] with x hx
      dsimp only [F, μ, u, Du, m]
      rw [hx]
    refine ⟨hvf.congr heq, ?_⟩
    rwa [integral_congr_ae heq] at hle
  obtain ⟨bound, hbound, hdom⟩ := exists_density_truncation_majorant hcong hm hμ hu hV hμb
  have hlimit := lowerCorrection_residual_limit hmon hcong hk.le hm0 hb
  apply density_eq_of_dominated_lower_tests hk
    ((hm.sub hμ).integrable (densityExponentFact hcong).out)
      (F := F) (f := f) (bound := bound)
  · exact Eventually.of_forall fun _ => lowerCorrection_le
  · exact fun n => (htest n).1.aestronglyMeasurable
  · exact hf
  · exact hbound
  · exact fun n => hdom (step n) (hstep0 n) (hstep1 n)
  · filter_upwards [hlimit] with x hx
    exact hx.1.comp hstep
  · exact hlimit.mono fun _ hx => hx.2
  · exact fun n => (htest n).2

/-- The nonnegative decreasing-correction gap is integrable and has zero integral. -/
theorem integral_lowerCorrection_gap_eq_zero_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w))
    {k : ℝ} (hk : 0 < k) :
    let gap : Field d := fun x => densityRep hcong w x - lowerCorrection
      (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
      (densityRep hcong w x) k
    Integrable gap (cubeMeasure d) ∧ (∫ x, gap x ∂cubeMeasure d) = 0 := by
  dsimp only
  have hz : (fun x => densityRep hcong w x - lowerCorrection
      (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
      (densityRep hcong w x) k) =ᵐ[cubeMeasure d] (fun _ => 0) := by
    filter_upwards [lowerCorrection_eq_of_weak_vi hmon hcong hV hw hvi hk] with x hx
    rw [hx, sub_self]
  exact ⟨(integrable_zero (Point d) ℝ (cubeMeasure d)).congr hz.symm,
    by rw [integral_congr_ae hz, integral_zero]⟩

/-- The real Hamilton–Jacobi residual vanishes almost everywhere on positive density. -/
theorem hjb_eq_pos_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    ∀ᵐ x ∂cubeMeasure d, 0 < densityRep hcong w x → valueRep hcong w x +
      H x (gradientRep hcong w x) (densityRep hcong w x) - V x = 0 := by
  have heq (n : ℕ) := lowerCorrection_eq_of_weak_vi hmon hcong hV hw hvi
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  filter_upwards [ae_all_iff.mpr heq, hjb_inequality_pos_of_weak_vi hmon hcong hV hw hvi,
    hamiltonian_sublevel_nonempty hmon hcong, SimplePower.hamiltonian_antitone hmon,
    hmon.continuous_H_pm] with x he hi hn ha hc
  intro hm
  let g := fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x
  have hanti : AntitoneOn g (Ioi 0) := by
    intro a ha' b hb' hab
    dsimp [g]
    linarith [ha (gradientRep hcong w x) ha' hb' hab]
  have hcont : ContinuousOn g (Ioi 0) :=
    (continuousOn_const.add (hc.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h))).sub
        continuousOn_const
  have hneg (n : ℕ) : -(1 / ((n : ℝ) + 1)) ≤ g (densityRep hcong w x) :=
    neg_le_of_lowerCorrection_eq hm
      (hn (gradientRep hcong w x) 0 (valueRep hcong w x) (V x)
        (-(1 / ((n : ℝ) + 1)))) hanti hcont (he n)
  have hzero : 0 ≤ g (densityRep hcong w x) := by
    simpa using le_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat.neg
      (Eventually.of_forall hneg)
  exact le_antisymm (hi hm) hzero

/-- The representatives satisfy the challenge's full Hamilton–Jacobi predicate,
including its extended-real inequality at zero density. -/
theorem strongSolution_hjb_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    IsStrongSolution_HJB V H (gradientRep hcong w) (densityRep hcong w)
      (valueRep hcong w) := by
  refine ⟨hjb_inequality_of_weak_vi hmon hcong hV hw hvi, ?_⟩
  filter_upwards [hjb_eq_pos_of_weak_vi hmon hcong hV hw hvi] with x hx
  intro hm
  rw [Hext, ite_eq_left hm]
  exact congrArg (fun r : ℝ => (r : WithTop ℝ)) (by linarith [hx hm])

/-- The density times the residual, read as zero off positive density, is
integrable, vanishes almost everywhere, and has integral zero. -/
theorem hjb_complementarity_of_weak_vi {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V)
    {ε : ℝ} {w : X hcong} (hw : w ∈ K hcong)
    (hvi : ∀ v ∈ Kc hcong, 0 ≤ regularizedOperator hmon hcong hV ε v (v - w)) :
    let f : Field d := fun x => if 0 < densityRep hcong w x then
      densityRep hcong w x * (valueRep hcong w x +
        H x (gradientRep hcong w x) (densityRep hcong w x) - V x) else 0
    Integrable f (cubeMeasure d) ∧ (∀ᵐ x ∂cubeMeasure d, f x = 0) ∧
      (∫ x, f x ∂cubeMeasure d) = 0 := by
  dsimp only
  have hz : (fun x => if 0 < densityRep hcong w x then
      densityRep hcong w x * (valueRep hcong w x +
        H x (gradientRep hcong w x) (densityRep hcong w x) - V x) else 0)
      =ᵐ[cubeMeasure d] (fun _ => 0) := by
    filter_upwards [hjb_eq_pos_of_weak_vi hmon hcong hV hw hvi] with x hx
    by_cases hm : 0 < densityRep hcong w x
    · simp only [hm, ite_true, hx hm, mul_zero]
    · simp only [hm, ite_false]
  exact ⟨(integrable_zero (Point d) ℝ (cubeMeasure d)).congr hz.symm, hz,
    by rw [integral_congr_ae hz, integral_zero]⟩

end Papers.FerreiraGomesUcer2025.Congestion
