/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Congestion.Domain

/-!
# Minimal density correction

The correction is the infimum of the positive-density sublevel set of the
Hamilton–Jacobi residual. Its order properties never evaluate the Hamiltonian at
zero density. Continuity is used only at positive densities.
-/

open MeasureTheory Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.Congestion

/-- The smallest nonnegative density above `m` at residual level at most `k`.
Nonemptiness is established separately; no boundary value of `g` is used. -/
noncomputable def minimalCorrection (g : ℝ → ℝ) (m k : ℝ) : ℝ :=
  sInf {a : ℝ | 0 < a ∧ m ≤ a ∧ g a ≤ k}

/-- The correction dominates the original density whenever its defining set is nonempty. -/
theorem le_minimalCorrection {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ m ≤ a ∧ g a ≤ k}.Nonempty) :
    m ≤ minimalCorrection g m k :=
  le_csInf hne (fun _ ha => ha.2.1)

/-- Positive sublevel sets have nonnegative infimum. -/
theorem minimalCorrection_nonneg {g : ℝ → ℝ} {m k : ℝ}
    (hne : {a : ℝ | 0 < a ∧ m ≤ a ∧ g a ≤ k}.Nonempty) :
    0 ≤ minimalCorrection g m k :=
  le_csInf hne (fun _ ha => ha.1.le)

/-- Every admissible positive density bounds the correction from above. -/
theorem minimalCorrection_le_of_mem {g : ℝ → ℝ} {m k a : ℝ}
    (ha : 0 < a) (hma : m ≤ a) (hga : g a ≤ k) :
    minimalCorrection g m k ≤ a :=
  csInf_le ⟨0, fun _ hb => hb.1.le⟩ ⟨ha, hma, hga⟩

/-- Every positive density strictly above the correction is in the residual sublevel set. -/
theorem sublevel_of_minimalCorrection_lt {g : ℝ → ℝ} {m k a : ℝ}
    (hne : {b : ℝ | 0 < b ∧ m ≤ b ∧ g b ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) (ha : 0 < a)
    (hlt : minimalCorrection g m k < a) : m ≤ a ∧ g a ≤ k := by
  obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨hb.2.1.trans hba.le, (hanti hb.1 ha hba.le).trans hb.2.2⟩

/-- Positive sublevel sets are exactly the positive upper bounds of the correction. -/
theorem minimalCorrection_le_iff {g : ℝ → ℝ} {m k a : ℝ}
    (hne : {b : ℝ | 0 < b ∧ m ≤ b ∧ g b ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) (hcont : ContinuousOn g (Ioi 0))
    (ha : 0 < a) : minimalCorrection g m k ≤ a ↔ m ≤ a ∧ g a ≤ k := by
  refine ⟨fun hle => ⟨(le_minimalCorrection hne).trans hle, ?_⟩,
    fun h => minimalCorrection_le_of_mem ha h.1 h.2⟩
  have ht : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add a
  have hc := (hcont a ha).continuousAt (isOpen_Ioi.mem_nhds ha)
  apply le_of_tendsto (hc.tendsto.comp ht)
  filter_upwards with n
  have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact (sublevel_of_minimalCorrection_lt hne hanti (by linarith)
    (by linarith)).2

/-- A strict density increase puts the residual exactly at the prescribed level. -/
theorem minimalCorrection_eq_level {g : ℝ → ℝ} {m k : ℝ}
    (hm : 0 ≤ m)
    (hne : {a : ℝ | 0 < a ∧ m ≤ a ∧ g a ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) (hcont : ContinuousOn g (Ioi 0))
    (hlt : m < minimalCorrection g m k) : g (minimalCorrection g m k) = k := by
  have hpos : 0 < minimalCorrection g m k := hm.trans_lt hlt
  have hle := ((minimalCorrection_le_iff hne hanti hcont hpos).mp le_rfl).2
  apply le_antisymm hle
  by_contra h
  have hstrict : g (minimalCorrection g m k) < k := lt_of_not_ge h
  have hc := (hcont _ hpos).continuousAt (isOpen_Ioi.mem_nhds hpos)
  have hev : ∀ᶠ a in 𝓝 (minimalCorrection g m k),
      m < a ∧ g a < k := (eventually_gt_nhds hlt).and
        (hc.eventually (gt_mem_nhds hstrict))
  have hev' := hev.filter_mono
    (nhdsWithin_le_nhds (s := Iio (minimalCorrection g m k)))
  obtain ⟨a, ha, hsmall⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hbound := minimalCorrection_le_of_mem (hm.trans_lt ha.1) ha.1.le ha.2.le
  exact (not_lt_of_ge hbound) hsmall

/-- The upper congestion estimate makes every residual sublevel set nonempty. -/
theorem hamiltonian_sublevel_nonempty {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∀ᵐ x ∂cubeMeasure d, ∀ (p : Point d) (m u V k : ℝ),
      {a : ℝ | 0 < a ∧ m ≤ a ∧ u + H x p a - V ≤ k}.Nonempty := by
  obtain ⟨C, hC, hupper⟩ := hamiltonian_upper hmon hcong
  filter_upwards [hupper] with x hx
  intro p m u V k
  let P := ‖p‖ ^ (hcong.α * (1 + hcong.τ / hcong.β))
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hcong.hβ).eventually_ge_atTop
      (C * (2 * C * (P + 1) + u - V - k)))
  let a := max 1 (max m R)
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hma : m ≤ a := (le_max_left m R).trans (le_max_right _ _)
  have hRa : R ≤ a := (le_max_right m R).trans (le_max_right _ _)
  have hτ : 1 ≤ a ^ hcong.τ := Real.one_le_rpow ha1 hcong.hτ.1
  have hrec : 1 / a + 1 / a ^ hcong.τ ≤ 2 := by
    have h₁ := one_div_le_one_div_of_le zero_lt_one ha1
    have h₂ := one_div_le_one_div_of_le zero_lt_one hτ
    norm_num at h₁ h₂
    simp only [one_div]
    linarith
  have hpower : 2 * C * (P + 1) + u - V - k ≤ a ^ hcong.β / C :=
    (le_div_iff₀ hC).mpr (by nlinarith [hR a hRa])
  have hbound := hx p a ha
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrec hC.le) (show 0 ≤ P + 1 by dsimp [P]; positivity)
  refine ⟨a, ha, hma, ?_⟩
  change H x p a ≤ C * (1 / a + 1 / a ^ hcong.τ) * (P + 1) - a ^ hcong.β / C
    at hbound
  nlinarith

/-- Rational positive sublevels determine every strict sublevel of the correction. -/
theorem minimalCorrection_lt_iff_rat {g : ℝ → ℝ} {m k a : ℝ}
    (hne : {b : ℝ | 0 < b ∧ m ≤ b ∧ g b ≤ k}.Nonempty)
    (hanti : AntitoneOn g (Ioi 0)) :
    minimalCorrection g m k < a ↔
      ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < a ∧ m ≤ (q : ℝ) ∧ g q ≤ k := by
  constructor
  · intro h
    obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne h
    obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn hba
    exact ⟨q, hb.1.trans hbq, hqa, hb.2.1.trans hbq.le,
      (hanti hb.1 (hb.1.trans hbq) hbq.le).trans hb.2.2⟩
  · rintro ⟨q, hq, hqa, hmq, hgq⟩
    exact (minimalCorrection_le_of_mem hq hmq hgq).trans_lt hqa

/-- The minimal correction is almost everywhere measurable from measurable positive slices. -/
theorem aestronglyMeasurable_minimalCorrection {d : ℕ}
    {g : Point d → ℝ → ℝ} {m : Field d} {k : ℝ}
    (hm : AEMeasurable m (cubeMeasure d))
    (hg : ∀ a : ℝ, 0 < a → AEMeasurable (fun x => g x a) (cubeMeasure d))
    (hne : ∀ᵐ x ∂cubeMeasure d,
      {a : ℝ | 0 < a ∧ m x ≤ a ∧ g x a ≤ k}.Nonempty)
    (hanti : ∀ᵐ x ∂cubeMeasure d, AntitoneOn (g x) (Ioi 0)) :
    AEStronglyMeasurable (fun x => minimalCorrection (g x) (m x) k)
      (cubeMeasure d) := by
  have hnull : NullMeasurable (fun x => minimalCorrection (g x) (m x) k)
      (cubeMeasure d) := by
    change @Measurable (NullMeasurableSpace (Point d) (cubeMeasure d)) ℝ _ _ _
    apply measurable_of_Iio
    intro a
    have hs : NullMeasurableSet
        (⋃ q : ℚ, ⋃ (_ : 0 < (q : ℝ)), ⋃ (_ : (q : ℝ) < a),
          {x | m x ≤ (q : ℝ)} ∩ {x | g x q ≤ k}) (cubeMeasure d) := by
      apply NullMeasurableSet.iUnion
      intro q
      apply NullMeasurableSet.iUnion
      intro hq
      apply NullMeasurableSet.iUnion
      intro _
      exact (nullMeasurableSet_le hm aemeasurable_const).inter
        (nullMeasurableSet_le (hg q hq) aemeasurable_const)
    apply hs.congr
    filter_upwards [hne, hanti] with x hx ha'
    apply propext
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    change (∃ q : ℚ, ∃ (_ : 0 < (q : ℝ)) (_ : (q : ℝ) < a),
      m x ≤ (q : ℝ) ∧ g x q ≤ k) ↔ minimalCorrection (g x) (m x) k < a
    simpa only [exists_prop] using (minimalCorrection_lt_iff_rat hx ha' (a := a)).symm
  exact hnull.aemeasurable.aestronglyMeasurable

/-- The residual correction is measurable under the original standing assumptions. -/
theorem aestronglyMeasurable_hamiltonian_correction {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} (k : ℝ)
    (hm : AEStronglyMeasurable m (cubeMeasure d))
    (hu : AEStronglyMeasurable u (cubeMeasure d))
    (hV : AEStronglyMeasurable V (cubeMeasure d))
    (hDu : AEStronglyMeasurable Du (cubeMeasure d)) :
    AEStronglyMeasurable (fun x =>
      minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (cubeMeasure d) := by
  apply aestronglyMeasurable_minimalCorrection hm.aemeasurable
  · intro a ha
    exact ((hu.add (SimplePower.aestronglyMeasurable_hamiltonian hmon.toRegularityH
      aestronglyMeasurable_const hDu (Eventually.of_forall fun _ => ha))).sub hV).aemeasurable
  · filter_upwards [hamiltonian_sublevel_nonempty hmon hcong] with x hx
    exact hx (Du x) (m x) (u x) (V x) k
  · filter_upwards [SimplePower.hamiltonian_antitone hmon] with x hx
    intro a ha b hb hab
    dsimp only
    linarith [hx (Du x) ha hb hab]

/-- An explicit positive trial density has nonpositive residual. -/
theorem correction_trial_bound {g : ℝ → ℝ} {α β τ C a A : ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hC : 0 < C) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hu : ∀ r : ℝ, 0 < r →
      g r ≤ A + C * (1 / r + 1 / r ^ τ) *
        (a ^ (α * (1 + τ / β)) + 1) - r ^ β / C) :
    let D := max 1 (max ((2 * C) ^ (1 / β))
      ((8 * C ^ 2) ^ (1 / (β + τ))))
    let R := D * (a ^ (α / β) + A ^ (1 / β) + 1)
    0 < D ∧ 0 < R ∧ g R ≤ 0 := by
  let q := β + τ
  let D := max 1 (max ((2 * C) ^ (1 / β)) ((8 * C ^ 2) ^ (1 / q)))
  let B := a ^ (α / β) + A ^ (1 / β) + 1
  let R := D * B
  have hq : 0 < q := add_pos_of_pos_of_nonneg hβ hτ
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hB1 : 1 ≤ B := by
    dsimp [B]
    linarith [Real.rpow_nonneg ha (α / β), Real.rpow_nonneg hA (1 / β)]
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hR1 : 1 ≤ R := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ D * B := mul_le_mul hD1 hB1 (by norm_num) hD.le
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hDβ : 2 * C ≤ D ^ β := by
    calc
      2 * C = ((2 * C) ^ (1 / β)) ^ β := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * C),
          one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ D ^ β := Real.rpow_le_rpow (by positivity)
        ((le_max_left _ _).trans (le_max_right _ _)) hβ.le
  have hDq : 8 * C ^ 2 ≤ D ^ q := by
    calc
      8 * C ^ 2 = ((8 * C ^ 2) ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul (by positivity : 0 ≤ 8 * C ^ 2),
          one_div_mul_cancel hq.ne', Real.rpow_one]
      _ ≤ D ^ q := Real.rpow_le_rpow (by positivity)
        ((le_max_right _ _).trans (le_max_right _ _)) hq.le
  have hBβ : A ≤ B ^ β := by
    calc
      A = (A ^ (1 / β)) ^ β := by
        rw [← Real.rpow_mul hA, one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ B ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hA _)
        (by dsimp [B]; linarith [Real.rpow_nonneg ha (α / β)]) hβ.le
  have he : (α / β) * q = α * (1 + τ / β) := by
    dsimp [q]
    field_simp [hβ.ne']
  have hBq : a ^ (α * (1 + τ / β)) ≤ B ^ q := by
    calc
      a ^ (α * (1 + τ / β)) = (a ^ (α / β)) ^ q := by
        rw [← Real.rpow_mul ha, he]
      _ ≤ B ^ q := Real.rpow_le_rpow (Real.rpow_nonneg ha _)
        (by dsimp [B]; linarith [Real.rpow_nonneg hA (1 / β)]) hq.le
  have hBq1 : 1 ≤ B ^ q := Real.one_le_rpow hB1 hq.le
  have hRβ : 2 * C * A ≤ R ^ β := by
    change 2 * C * A ≤ (D * B) ^ β
    rw [Real.mul_rpow hD.le hB.le]
    exact mul_le_mul hDβ hBβ hA (Real.rpow_nonneg hD.le _)
  have hRq : 4 * C ^ 2 * (a ^ (α * (1 + τ / β)) + 1) ≤ R ^ q := by
    have hs : a ^ (α * (1 + τ / β)) + 1 ≤ 2 * B ^ q := by
      linarith
    have hs' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * C ^ 2)
    calc
      _ ≤ 8 * C ^ 2 * B ^ q := by nlinarith only [hs']
      _ ≤ D ^ q * B ^ q :=
        mul_le_mul_of_nonneg_right hDq (Real.rpow_nonneg hB.le _)
      _ = R ^ q := by dsimp [R]; rw [Real.mul_rpow hD.le hB.le]
  have hRt : 0 < R ^ τ := Real.rpow_pos_of_pos hR _
  have hRtR : R ^ τ ≤ R := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1 hτ1
  have hS : 1 / R + 1 / R ^ τ ≤ 2 / R ^ τ := by
    have hh := one_div_le_one_div_of_le hRt hRtR
    calc
      1 / R + 1 / R ^ τ ≤ 1 / R ^ τ + 1 / R ^ τ := add_le_add hh le_rfl
      _ = 2 / R ^ τ := by ring
  have hRp : R ^ q = R ^ β * R ^ τ := by
    dsimp [q]
    rw [Real.rpow_add hR]
  have hfrac : 4 * C ^ 2 * (a ^ (α * (1 + τ / β)) + 1) / R ^ τ ≤
      R ^ β := by
    apply (div_le_iff₀ hRt).mpr
    rw [← hRp]
    exact hRq
  have hmain : C * (2 / R ^ τ) * (a ^ (α * (1 + τ / β)) + 1) ≤
      R ^ β / (2 * C) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * C)).mpr
    calc
      _ = 4 * C ^ 2 * (a ^ (α * (1 + τ / β)) + 1) / R ^ τ := by ring
      _ ≤ R ^ β := hfrac
  have hAdiv : A ≤ R ^ β / (2 * C) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * C)).mpr
    nlinarith only [hRβ]
  have hscaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hS hC.le)
    (show 0 ≤ a ^ (α * (1 + τ / β)) + 1 by positivity)
  have hsplit : R ^ β / C = 2 * (R ^ β / (2 * C)) := by
    field_simp [hC.ne']
  refine ⟨hD, hR, ?_⟩
  have huR := hu R hR
  change g R ≤ 0
  rw [hsplit] at huR
  linarith

/-- The correction is bounded by the old density or an explicit growth threshold. -/
theorem minimalCorrection_le_growth {g : ℝ → ℝ} {α β τ C a A m k : ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hC : 0 < C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hanti : AntitoneOn g (Ioi 0))
    (hu : ∀ r : ℝ, 0 < r →
      g r ≤ A + C * (1 / r + 1 / r ^ τ) *
        (a ^ (α * (1 + τ / β)) + 1) - r ^ β / C) :
    let D := max 1 (max ((2 * C) ^ (1 / β))
      ((8 * C ^ 2) ^ (1 / (β + τ))))
    minimalCorrection g m k ≤
      max m (D * (a ^ (α / β) + A ^ (1 / β) + 1)) := by
  dsimp only
  obtain ⟨hD, hR, hgR⟩ := correction_trial_bound hβ hτ hτ1 hC ha hA hu
  apply minimalCorrection_le_of_mem
    (hR.trans_le (le_max_right _ _)) (le_max_left _ _)
  exact (hanti hR (hR.trans_le (le_max_right _ _)) (le_max_right _ _)).trans
    (hgR.trans hk)

/-- A single constant bounds every nonnegative-level Hamiltonian correction. -/
theorem hamiltonian_correction_bound {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J) :
    ∃ D : ℝ, 0 < D ∧ ∀ᵐ x ∂cubeMeasure d,
      ∀ (p : Point d) (m u V k : ℝ), 0 ≤ k →
        minimalCorrection (fun a => u + H x p a - V) m k ≤
          max m (D * (‖p‖ ^ (hcong.α / hcong.β) +
            (|u| + |V|) ^ (1 / hcong.β) + 1)) := by
  obtain ⟨C, hC, hu⟩ := hamiltonian_upper hmon hcong
  refine ⟨max 1 (max ((2 * C) ^ (1 / hcong.β))
    ((8 * C ^ 2) ^ (1 / (hcong.β + hcong.τ)))),
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hu, SimplePower.hamiltonian_antitone hmon] with x hx ha
  intro p m u V k hk
  apply minimalCorrection_le_growth hcong.hβ hcong.hτ.1 hcong.hτ.2 hC
    (norm_nonneg p) (add_nonneg (abs_nonneg u) (abs_nonneg V)) hk
  · intro a ha' b hb hab
    dsimp only
    linarith [ha p ha' hb hab]
  · intro a ha'
    linarith [hx p a ha', le_abs_self u, neg_le_abs V]

/-- The correction growth exponents give exactly the required density integrability. -/
theorem memLp_of_correction_bound {d : ℕ} {α β D : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hD : 0 ≤ D)
    {m u V μ : Field d} {Du : Gradient d}
    (hm : MemLp m (ENNReal.ofReal (betaBar β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar α β)) (cubeMeasure d))
    (hμ : AEStronglyMeasurable μ (cubeMeasure d))
    (hμ0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ μ x)
    (hbound : ∀ᵐ x ∂cubeMeasure d, μ x ≤ max (m x)
      (D * (‖Du x‖ ^ (α / β) + (|u x| + |V x|) ^ (1 / β) + 1))) :
    MemLp μ (ENNReal.ofReal (betaBar β)) (cubeMeasure d) := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  have hr : 0 < α / β := div_pos hα hβ
  have hs : 0 < 1 / β := one_div_pos.mpr hβ
  have he₁ : gammaBar α β / (α / β) = betaBar β := by
    dsimp [gammaBar, betaBar]
    field_simp
  have he₂ : betaBar' β / (1 / β) = betaBar β := by
    dsimp [betaBar', betaBar]
    field_simp
  have hp : MemLp (fun x => ‖Du x‖ ^ (α / β))
      (ENNReal.ofReal (betaBar β)) (cubeMeasure d) := by
    simpa only [ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_div_of_pos hr, he₁]
      using hDu.norm_rpow_div (ENNReal.ofReal (α / β))
  have hsum : MemLp (fun x => |u x| + |V x|)
      (ENNReal.ofReal (betaBar' β)) (cubeMeasure d) := by
    simpa only [Real.norm_eq_abs, Pi.add_def] using hu.norm.add hV.norm
  have hsumPow : MemLp (fun x => (|u x| + |V x|) ^ (1 / β))
      (ENNReal.ofReal (betaBar β)) (cubeMeasure d) := by
    have habs : ∀ x, abs (|u x| + |V x|) = |u x| + |V x| :=
      fun x => abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    simpa only [ENNReal.toReal_ofReal hs.le, ← ENNReal.ofReal_div_of_pos hs, he₂,
      Real.norm_eq_abs, habs]
      using hsum.norm_rpow_div (ENNReal.ofReal (1 / β))
  apply (hm.norm.add (((hp.add hsumPow).add (memLp_const 1)).const_mul D)).mono' hμ
  filter_upwards [hμ0, hbound] with x hμx hb
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hμx]
  have hR : 0 ≤ D * (‖Du x‖ ^ (α / β) + (|u x| + |V x|) ^ (1 / β) + 1) :=
    mul_nonneg hD (by positivity)
  exact hb.trans (max_le
    ((le_abs_self (m x)).trans (le_add_of_nonneg_right hR))
    (le_add_of_nonneg_left (abs_nonneg (m x))))

/-- The Hamiltonian correction belongs to the original density space. -/
theorem memLp_hamiltonian_correction {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    MemLp (fun x => minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k)
      (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) := by
  obtain ⟨D, hD, hb⟩ := hamiltonian_correction_bound hmon hcong
  apply memLp_of_correction_bound (zero_lt_one.trans hcong.hα) hcong.hβ hD.le
    hm hu hV hDu
    (aestronglyMeasurable_hamiltonian_correction hmon hcong k hm.aestronglyMeasurable
      hu.aestronglyMeasurable hV.aestronglyMeasurable hDu.aestronglyMeasurable)
  · filter_upwards [hamiltonian_sublevel_nonempty hmon hcong] with x hx
    exact minimalCorrection_nonneg (hx (Du x) (m x) (u x) (V x) k)
  · filter_upwards [hb] with x hx
    exact hx (Du x) (m x) (u x) (V x) k hk

/-- Positive residual sublevels control the weighted momentum energy also at density zero.
At zero density the proof uses the lower growth estimate at density one. -/
theorem weightedEnergy_le_of_sublevels {H : ℝ → ℝ} {β τ C k m u V P : ℝ}
    (hβ : 0 < β) (hC : 0 < C) (hk : 0 ≤ k) (hm : 0 ≤ m) (hP : 0 ≤ P)
    (hlower : ∀ a : ℝ, 0 < a →
      (1 / C) * (1 / (a ^ τ + 1)) * P - C * (a ^ β + 1) ≤ H a)
    (hupper : ∀ a : ℝ, 0 < a → m ≤ a → u + H a - V ≤ k) :
    P / (m ^ τ + 1) ≤ 2 * C * (k + |u| + |V| + C * (m ^ β + 2)) := by
  have hS : 0 ≤ k + |u| + |V| + C * (m ^ β + 2) := by positivity
  rcases hm.eq_or_lt with hzero | hmpos
  · have hm0 : m = 0 := hzero.symm
    have hl := hlower 1 zero_lt_one
    have hu := hupper 1 zero_lt_one (by linarith)
    simp only [Real.one_rpow] at hl
    have he : (1 / C) * (1 / ((1 : ℝ) + 1)) * P = P / (2 * C) := by ring
    rw [he] at hl
    have hb : P ≤ (k + |u| + |V| + 2 * C) * (2 * C) :=
      (div_le_iff₀ (by positivity : 0 < 2 * C)).mp (by
        linarith [neg_le_abs u, le_abs_self V])
    have hd : 1 ≤ m ^ τ + 1 := by linarith [Real.rpow_nonneg hm τ]
    calc
      P / (m ^ τ + 1) ≤ P := div_le_self hP hd
      _ ≤ (k + |u| + |V| + 2 * C) * (2 * C) := hb
      _ = _ := by rw [hm0, Real.zero_rpow hβ.ne']; ring
  · have hl := hlower m hmpos
    have hu := hupper m hmpos le_rfl
    have he : (1 / C) * (1 / (m ^ τ + 1)) * P = (P / (m ^ τ + 1)) / C := by ring
    rw [he] at hl
    calc
      P / (m ^ τ + 1) ≤ (k + |u| + |V| + C * (m ^ β + 1)) * C :=
        (div_le_iff₀ hC).mp (by linarith [neg_le_abs u, le_abs_self V])
      _ ≤ (k + |u| + |V| + C * (m ^ β + 2)) * C :=
        mul_le_mul_of_nonneg_right (by linarith) hC.le
      _ ≤ _ := by nlinarith [mul_nonneg hC.le hS]

/-- The corrected weighted momentum energy has the dual density exponent,
including on the set where the correction vanishes. -/
theorem memLp_weightedEnergy_correction {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    let μ : Field d := fun x =>
      minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
    MemLp (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (μ x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  let μ : Field d := fun x =>
    minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
  have hμ := memLp_hamiltonian_correction hmon hcong hk hm hu hV hDu
  have hμpow : MemLp (fun x => ‖μ x‖ ^ hcong.β)
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    simpa only [ENNReal.toReal_ofReal hcong.hβ.le,
      ← ENNReal.ofReal_div_of_pos hcong.hβ, betaBar, betaBar']
      using hμ.norm_rpow_div (ENNReal.ofReal hcong.β)
  have hmeas : AEStronglyMeasurable
      (fun x => ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (μ x ^ hcong.τ + 1)) (cubeMeasure d) :=
    ((hDu.aestronglyMeasurable.norm.aemeasurable.pow_const _).div
      ((hμ.aestronglyMeasurable.aemeasurable.pow_const _).add
        aemeasurable_const)).aestronglyMeasurable
  apply (((((memLp_const k).add hu.norm).add hV.norm).add
    ((hμpow.add (memLp_const 2)).const_mul hcong.C)).const_mul (2 * hcong.C)).mono' hmeas
  filter_upwards [hamiltonian_sublevel_nonempty hmon hcong,
    SimplePower.hamiltonian_antitone hmon, hmon.continuous_H_pm,
    hcong.H_lower] with x hne ha hc hl
  have hset := hne (Du x) (m x) (u x) (V x) k
  have hμ0 : 0 ≤ μ x := minimalCorrection_nonneg hset
  have hanti : AntitoneOn (fun a => u x + H x (Du x) a - V x) (Ioi 0) := by
    intro a ha' b hb hab
    dsimp only
    linarith [ha (Du x) ha' hb hab]
  have hcont : ContinuousOn (fun a => u x + H x (Du x) a - V x) (Ioi 0) :=
    (continuousOn_const.add (hc.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h))).sub
        continuousOn_const
  have hb := weightedEnergy_le_of_sublevels hcong.hβ hcong.hC hk hμ0
    (Real.rpow_nonneg (norm_nonneg (Du x)) _)
    (fun a ha' => hl (Du x) a ha')
    (fun a ha' hμa => ((minimalCorrection_le_iff hset hanti hcont ha').mp hμa).2)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hμ0]
  rw [abs_of_nonneg (by positivity)]
  exact hb

/-- Every positive truncation of the correction is represented by an admissible
pair with precisely the original value function. -/
theorem exists_correction_truncation {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hcong.β)) V) (w : X hcong)
    {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∃ v ∈ Kc hcong, v.2 = w.2 ∧ densityRep hcong v =ᵐ[cubeMeasure d]
      (fun x => max (minimalCorrection
        (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
        (densityRep hcong w x) k) δ) := by
  let μ : Field d := fun x => minimalCorrection
    (fun a => valueRep hcong w x + H x (gradientRep hcong w x) a - V x)
    (densityRep hcong w x) k
  have hm := SimplePower.memLp_densityRep (spaceData hcong) w
  have hu := SimplePower.memLp_valueRep_densityDual (spaceData hcong) w
  have hDu := MemLp.of_eval (SimplePower.memLp_gradientRep (spaceData hcong) w)
  have hμ : MemLp μ (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) :=
    memLp_hamiltonian_correction hmon hcong hk hm hu hV hDu
  have hμ0 : ∀ᵐ x ∂cubeMeasure d, 0 ≤ μ x := by
    filter_upwards [hamiltonian_sublevel_nonempty hmon hcong] with x hx
    exact minimalCorrection_nonneg
      (hx (gradientRep hcong w x) (densityRep hcong w x) (valueRep hcong w x) (V x) k)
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
  have henergy := memLp_weightedEnergy_correction hmon hcong hk hm hu hV hDu
  have hzenergy : MemLp
      (fun x => ‖gradientRep hcong z x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (densityRep hcong z x ^ hcong.τ + 1))
      (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) := by
    apply henergy.ae_eq
    filter_upwards [hzrep] with x hx
    change ‖gradientRep hcong w x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
      (μ x ^ hcong.τ + 1) =
      ‖gradientRep hcong w x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) /
        (densityRep hcong z x ^ hcong.τ + 1)
    rw [hx]
  refine ⟨truncation hcong z δ, truncation_mem_Kc hcong hzK hδ hzenergy, rfl, ?_⟩
  filter_upwards [densityRep_truncation hcong z δ, hzrep] with x ht hz
  rw [ht, hz]

/-- All positive correction truncations up to one have a common integrable
majorant for their density-test residual. -/
theorem exists_correction_majorant {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH J : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hcong : HypothesisCongestionGrowth H DpH J)
    {m u V : Field d} {Du : Gradient d} {k : ℝ} (hk : 0 ≤ k)
    (hm : MemLp m (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d))
    (hu : MemLp u (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hV : MemLp V (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d))
    (hDu : MemLp Du (ENNReal.ofReal (gammaBar hcong.α hcong.β)) (cubeMeasure d)) :
    let μ : Field d := fun x =>
      minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
    ∃ bound : Field d, Integrable bound (cubeMeasure d) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᵐ x ∂cubeMeasure d,
        ‖(u x + H x (Du x) (max (μ x) δ) - V x) * (max (μ x) δ - m x)‖ ≤
          bound x := by
  let : IsFiniteMeasure (cubeMeasure d) :=
    ⟨by rw [SimplePower.cubeMeasure_univ]; exact ENNReal.one_lt_top⟩
  let μ : Field d := fun x =>
    minimalCorrection (fun a => u x + H x (Du x) a - V x) (m x) k
  have hμ := memLp_hamiltonian_correction hmon hcong hk hm hu hV hDu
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
  let B : Field d := fun x => ‖u x‖ + ‖V x‖ + k +
    hcong.C * ((‖μ x‖ + 1) ^ hcong.β + 1)
  let N : Field d := fun x => ‖μ x‖ + ‖m x‖ + 1
  have hB : MemLp B (ENNReal.ofReal (betaBar' hcong.β)) (cubeMeasure d) :=
    (((hu.norm.add hV.norm).add (memLp_const k)).add
      ((hMpow.add (memLp_const 1)).const_mul hcong.C))
  have hN : MemLp N (ENNReal.ofReal (betaBar hcong.β)) (cubeMeasure d) :=
    (hμ.norm.add hm.norm).add (memLp_const 1)
  let := (SimplePower.ofReal_betaBar_holderConjugate hcong.hβ).symm
  refine ⟨fun x => B x * N x, hB.integrable_mul hN, ?_⟩
  intro δ hδ hδ1
  filter_upwards [hamiltonian_sublevel_nonempty hmon hcong,
    SimplePower.hamiltonian_antitone hmon, hmon.continuous_H_pm,
    hcong.H_lower] with x hne ha hc hl
  let q := max (μ x) δ
  have hq : 0 < q := hδ.trans_le (le_max_right _ _)
  have hqM : q ≤ ‖μ x‖ + 1 := max_le
    ((le_abs_self (μ x)).trans (le_add_of_nonneg_right zero_le_one))
    (hδ1.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hpow : q ^ hcong.β ≤ (‖μ x‖ + 1) ^ hcong.β :=
    Real.rpow_le_rpow hq.le hqM hcong.hβ.le
  have hset := hne (Du x) (m x) (u x) (V x) k
  have hanti : AntitoneOn (fun a => u x + H x (Du x) a - V x) (Ioi 0) := by
    intro a ha' b hb hab
    dsimp only
    linarith [ha (Du x) ha' hb hab]
  have hcont : ContinuousOn (fun a => u x + H x (Du x) a - V x) (Ioi 0) :=
    (continuousOn_const.add (hc.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h))).sub
        continuousOn_const
  have hg : u x + H x (Du x) q - V x ≤ k :=
    ((minimalCorrection_le_iff hset hanti hcont hq).mp (le_max_left _ _)).2
  have hlow : -(hcong.C * ((‖μ x‖ + 1) ^ hcong.β + 1)) ≤ H x (Du x) q := by
    have h := hl (Du x) q hq
    have hn : 0 ≤ (1 / hcong.C) * (1 / (q ^ hcong.τ + 1)) *
        ‖Du x‖ ^ (hcong.α * (1 + hcong.τ / hcong.β)) := by
      have hC := hcong.hC
      positivity
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) hcong.hC.le
    linarith
  have hB0 : 0 ≤ B x := by
    dsimp [B]
    have hC := hcong.hC
    positivity
  have hgB : ‖u x + H x (Du x) q - V x‖ ≤ B x := by
    rw [Real.norm_eq_abs]
    dsimp [B]
    simp only [Real.norm_eq_abs] at hlow
    apply abs_le.mpr
    constructor
    · linarith [neg_le_abs (u x), le_abs_self (V x)]
    · have hn : 0 ≤ hcong.C * ((|μ x| + 1) ^ hcong.β + 1) := by
        have hC := hcong.hC
        positivity
      linarith [abs_nonneg (u x), abs_nonneg (V x)]
  have hdiff : ‖q - m x‖ ≤ N x := by
    have h := norm_sub_le q (m x)
    rw [Real.norm_of_nonneg hq.le] at h
    calc
      ‖q - m x‖ ≤ q + ‖m x‖ := h
      _ ≤ (‖μ x‖ + 1) + ‖m x‖ := add_le_add hqM le_rfl
      _ = N x := by dsimp [N]; ring
  change ‖(u x + H x (Du x) q - V x) * (q - m x)‖ ≤ B x * N x
  rw [norm_mul]
  exact mul_le_mul hgB hdiff (norm_nonneg _) hB0

end Papers.FerreiraGomesUcer2025.Congestion
