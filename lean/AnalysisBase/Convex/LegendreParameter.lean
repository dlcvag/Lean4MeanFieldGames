/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# One-variable Legendre transform with a parameter: pointwise properties

Pointwise convex-analytic properties of the one-variable Lagrangian defined from a parameterized
Hamiltonian `H : ℝ → ℝ → ℝ` with the negative momentum pairing
`paramLegendre H x v = ⨆ p : ℝ, (-(v * p) - H x p)`, formalizing the fixed-`x` parts of
Remark 2.1 (`rem:Lagrangian`, lines 424–446) under the pointwise hypotheses of Assumption 1
(`assump:H`, lines 412–421) of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning
Games* (`main.tex`):

1. `strictMono_continuous_bijective_of_superlinear`: `DpH x` is strictly increasing, continuous,
   tends to `±∞` at `±∞`, and is a bijection of `ℝ`.
2. `paramLegendre_attainment_unique`: for each `v : ℝ` there is a unique `p*` with
   `DpH x p* = -v`, the range of `p ↦ -(v * p) - H x p` is bounded above, `p*` attains its
   greatest value, and `paramLegendre H x v = -(v * p*) - H x p*`.
3. `paramLegendre_hasDerivAt_and_duality`: `paramLegendre H x` is `C¹` on `ℝ`, satisfies
   `HasDerivAt (paramLegendre H x) (-p*) v` whenever `DpH x p* = -v`, and satisfies both the
   Legendre identities (`compos D_{v}L and D_{p}H`, lines 432–436) and the converse identity
   `deriv (paramLegendre H x) (-DpH x p) = -p`.
4. `paramLegendre_strictConvexOn`: `paramLegendre H x` is strictly convex on `ℝ` and satisfies
   the strict supporting-tangent inequality
   `paramLegendre H x v + deriv (paramLegendre H x) v * (w - v) < paramLegendre H x w` for `w ≠ v`.

Joint `C¹` regularity in `(x, v)` on `Set.Icc a b ×ˢ Set.univ` is proved in
`AnalysisBase.Convex.LegendreParameterRegularity`.
-/

set_option autoImplicit false

open Filter Topology Set

namespace AnalysisBase.Convex

/-- One-variable Legendre transform with a real parameter `x` and the negative momentum pairing
`L(x, v) = sup_{p ∈ ℝ} (-v p - H(x, p))` (Almadeh–Bakaryan–Gomes–Üçer, eq. `Legendre trans`,
lines 263–265). Because the real supremum `⨆` defaults to `0` when unbounded above, theorems about
`paramLegendre` establish `BddAbove` and attainment under superlinearity of `H(x, ·)`. -/
noncomputable def paramLegendre (H : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  ⨆ p : ℝ, (-(v * p) - H x p)

private theorem exists_hasDerivAt_slope_from_zero {f f' : ℝ → ℝ}
    (hf : ∀ q : ℝ, HasDerivAt f (f' q) q) {p : ℝ} (hp : 0 < p) :
    ∃ c ∈ Ioo (0 : ℝ) p, f' c = (f p - f 0) / p := by
  have hcont : ContinuousOn f (Icc 0 p) := fun q _ => (hf q).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hp hcont fun q _ => hf q
  refine ⟨c, hc, ?_⟩
  simpa only [sub_zero] using hslope

private theorem exists_hasDerivAt_slope_to_zero {f f' : ℝ → ℝ}
    (hf : ∀ q : ℝ, HasDerivAt f (f' q) q) {p : ℝ} (hp : p < 0) :
    ∃ c ∈ Ioo p (0 : ℝ), f' c = (f 0 - f p) / (-p) := by
  have hcont : ContinuousOn f (Icc p 0) := fun q _ => (hf q).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hp hcont fun q _ => hf q
  refine ⟨c, hc, ?_⟩
  simpa only [zero_sub] using hslope

/-- Under the pointwise hypotheses of Assumption 1 (`assump:H`, lines 412–421) for Remark 2.1
(`rem:Lagrangian`, lines 424–446) at a parameter `x`, the momentum derivative `DpH x` is strictly
increasing, continuous, tends to `+∞` at `+∞` and `-∞` at `-∞`, and is a bijection of `ℝ`.

Differences from the source: `DpH` is passed explicitly with `HasDerivAt (H x) (DpH x p) p`, and
`D_{pp} H(x, p) > 0` is stated as `0 < deriv (DpH x) p` (which implies differentiability of
`DpH x` everywhere because `deriv` vanishes where a function is not differentiable). Pointwise
hypotheses at `x` are taken directly rather than quantifying over unused parameters. -/
theorem strictMono_continuous_bijective_of_superlinear {H DpH : ℝ → ℝ → ℝ} {x : ℝ}
    (hDpH : ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hsuper : Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ p : ℝ, 0 < deriv (DpH x) p) :
    StrictMono (DpH x) ∧
      Continuous (DpH x) ∧
      Tendsto (DpH x) atTop atTop ∧
      Tendsto (DpH x) atBot atBot ∧
      Function.Bijective (DpH x) := by
  have hmono : StrictMono (DpH x) := strictMono_of_deriv_pos hDppH
  have hcont : Continuous (DpH x) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_of_deriv_ne_zero (hDppH p).ne').continuousAt
  have htop_super : Tendsto (fun p : ℝ => H x p / |p|) atTop atTop :=
    hsuper.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
  have hbot_super : Tendsto (fun p : ℝ => H x p / |p|) atBot atTop :=
    hsuper.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  have htop : Tendsto (DpH x) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨R, hR⟩ :=
      (tendsto_atTop_atTop.mp htop_super) (max B 0 + |H x 0| + 1)
    refine ⟨max R 1, fun p hp => ?_⟩
    have hp1 : 1 ≤ p := le_trans (le_max_right R 1) hp
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have hpR : R ≤ p := le_trans (le_max_left R 1) hp
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_slope_from_zero hDpH hp0
    have hcp : DpH x c < DpH x p := hmono hc.2
    have hdiv : max B 0 + |H x 0| + 1 ≤ H x p / p := by
      simpa only [abs_of_pos hp0] using hR p hpR
    have hH0 : -(|H x 0|) ≤ H x 0 := neg_abs_le (H x 0)
    have hH0' : -(H x 0 / p) ≥ -(|H x 0|) := by
      have h1 : H x 0 / p ≤ |H x 0| / p := div_le_div_of_nonneg_right (le_abs_self _) hp0.le
      have h2 : |H x 0| / p ≤ |H x 0| := div_le_self (abs_nonneg _) hp1
      linarith
    have hsub : (H x p - H x 0) / p = H x p / p - H x 0 / p := sub_div _ _ _
    have hB : B ≤ max B 0 := le_max_left B 0
    linarith
  have hbot : Tendsto (DpH x) atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro B
    obtain ⟨R, hR⟩ :=
      (tendsto_atBot_atTop.mp hbot_super) (max (-B) 0 + |H x 0| + 1)
    refine ⟨min R (-1), fun p hp => ?_⟩
    have hp1 : p ≤ -1 := le_trans hp (min_le_right R (-1))
    have hp0 : p < 0 := lt_of_le_of_lt hp1 (by norm_num)
    have hpR : p ≤ R := le_trans hp (min_le_left R (-1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_slope_to_zero hDpH hp0
    have hpc : DpH x p < DpH x c := hmono hc.1
    have hneg_pos : 0 < -p := neg_pos.mpr hp0
    have hneg_one : 1 ≤ -p := by linarith
    have hdiv : max (-B) 0 + |H x 0| + 1 ≤ H x p / (-p) := by
      simpa only [abs_of_neg hp0] using hR p hpR
    have hH0' : H x 0 / (-p) ≤ |H x 0| := by
      have h1 : H x 0 / (-p) ≤ |H x 0| / (-p) :=
        div_le_div_of_nonneg_right (le_abs_self _) hneg_pos.le
      have h2 : |H x 0| / (-p) ≤ |H x 0| := div_le_self (abs_nonneg _) hneg_one
      linarith
    have hsub : (H x 0 - H x p) / (-p) = H x 0 / (-p) - H x p / (-p) := sub_div _ _ _
    have hB : -B ≤ max (-B) 0 := le_max_left (-B) 0
    linarith
  have hsurj : Function.Surjective (DpH x) := by
    intro y
    obtain ⟨a, ha⟩ := (htop.eventually_ge_atTop y).exists
    obtain ⟨b, hb⟩ := (hbot.eventually_le_atBot y).exists
    exact mem_range_of_exists_le_of_exists_ge hcont ⟨b, hb⟩ ⟨a, ha⟩
  exact ⟨hmono, hcont, htop, hbot, hmono.injective, hsurj⟩

private theorem strictMax_objective_of_DpH_eq {H DpH : ℝ → ℝ → ℝ} {x v p₀ : ℝ}
    (hDpH : ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hmono : StrictMono (DpH x)) (hp₀ : DpH x p₀ = -v) :
    ∀ p : ℝ, p ≠ p₀ → -(v * p) - H x p < -(v * p₀) - H x p₀ := by
  let φ : ℝ → ℝ := fun p => -(v * p) - H x p
  have hφ_deriv : ∀ p : ℝ, HasDerivAt φ (-v - DpH x p) p := fun p => by
    have h1 : HasDerivAt (fun q : ℝ => -(v * q)) (-v) p := by
      have hmul : HasDerivAt (fun q : ℝ => -v * q) (-v * 1) p := (hasDerivAt_id p).const_mul (-v)
      have hfun : (fun q : ℝ => -(v * q)) = fun q : ℝ => -v * q :=
        funext fun q => (neg_mul v q).symm
      rw [hfun]
      simpa only [mul_one] using hmul
    exact h1.sub (hDpH p)
  have hφ_cont : ∀ p : ℝ, ContinuousAt φ p := fun p => (hφ_deriv p).continuousAt
  intro p hpne
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope φ (fun q => -v - DpH x q) hlt
        (fun q _ => (hφ_cont q).continuousWithinAt)
        (fun q _ => hφ_deriv q)
    have hpos : 0 < -v - DpH x c := by
      have hlt' : DpH x c < DpH x p₀ := hmono hc.2
      linarith
    have hpos' : 0 < (φ p₀ - φ p) / (p₀ - p) := hslope ▸ hpos
    have hdiff : 0 < φ p₀ - φ p := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos'
    dsimp [φ] at hdiff
    linarith
  · obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope φ (fun q => -v - DpH x q) hgt
        (fun q _ => (hφ_cont q).continuousWithinAt)
        (fun q _ => hφ_deriv q)
    have hneg : -v - DpH x c < 0 := by
      have hgt' : DpH x p₀ < DpH x c := hmono hc.1
      linarith
    have hneg' : (φ p - φ p₀) / (p - p₀) < 0 := hslope ▸ hneg
    have hmul : (φ p - φ p₀) / (p - p₀) * (p - p₀) < 0 :=
      mul_neg_of_neg_of_pos hneg' (sub_pos.mpr hgt)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    dsimp [φ] at hmul
    linarith

/-- Attainment and uniqueness of the optimizer in the definition of `paramLegendre`
(`Legendre trans`, lines 263–265, and Remark 2.1, `rem:Lagrangian`, lines 424–436): under the
pointwise hypotheses of Assumption 1 (`assump:H`, lines 412–421) at `x`, for every `v : ℝ` the
objective `p ↦ -(v * p) - H x p` is bounded above, there is a unique `p` solving `DpH x p = -v`,
and that `p` attains the global maximum so `paramLegendre H x v = -(v * p) - H x p`.

Differences from the source: the paper writes `L(x, v) = sup_p (-v p - H(x, p))` without stating
boundedness above separately; `BddAbove` and `IsGreatest` certify that Lean's conditional supremum
`⨆` is not defaulting to `0`. -/
theorem paramLegendre_attainment_unique {H DpH : ℝ → ℝ → ℝ} {x : ℝ}
    (hDpH : ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hsuper : Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ p : ℝ, 0 < deriv (DpH x) p) (v : ℝ) :
    BddAbove (Set.range fun p : ℝ => -(v * p) - H x p) ∧
      (∃! p : ℝ, DpH x p = -v) ∧
      ∀ p : ℝ, DpH x p = -v →
        IsGreatest (Set.range fun q : ℝ => -(v * q) - H x q) (-(v * p) - H x p) ∧
          paramLegendre H x v = -(v * p) - H x p := by
  obtain ⟨hmono, _, _, _, hbij⟩ :=
    strictMono_continuous_bijective_of_superlinear hDpH hsuper hDppH
  have hex : ∃! p : ℝ, DpH x p = -v := hbij.existsUnique (-v)
  have hatt : ∀ p : ℝ, DpH x p = -v →
      IsGreatest (Set.range fun q : ℝ => -(v * q) - H x q) (-(v * p) - H x p) ∧
        paramLegendre H x v = -(v * p) - H x p := by
    intro p hp
    have hmax : ∀ q : ℝ, -(v * q) - H x q ≤ -(v * p) - H x p := by
      intro q
      by_cases hqp : q = p
      · rw [hqp]
      · exact (strictMax_objective_of_DpH_eq hDpH hmono hp q hqp).le
    have hgreat : IsGreatest (Set.range fun q : ℝ => -(v * q) - H x q) (-(v * p) - H x p) :=
      ⟨⟨p, rfl⟩, by rintro _ ⟨q, rfl⟩; exact hmax q⟩
    exact ⟨hgreat, hgreat.csSup_eq⟩
  obtain ⟨p₀, hp₀, _⟩ := hbij.existsUnique (-v)
  exact ⟨(hatt p₀ hp₀).1.bddAbove, hex, hatt⟩

private theorem hasDerivAt_of_continuous_subgradient_real {f g : ℝ → ℝ}
    (hg : Continuous g) (hsub : ∀ v w : ℝ, f v + g v * (w - v) ≤ f w) (v : ℝ) :
    HasDerivAt f (g v) v := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hlim : Tendsto (fun w => |g w - g v|) (𝓝 v) (𝓝 0) := by
    have h0 : Tendsto (fun w => g w - g v) (𝓝 v) (𝓝 (g v - g v)) :=
      (hg.tendsto v).sub tendsto_const_nhds
    simpa only [sub_self, abs_zero] using h0.abs
  filter_upwards [hlim.eventually (eventually_lt_nhds hc)] with w hw
  have hlow : 0 ≤ f w - f v - g v * (w - v) := by linarith [hsub v w]
  have hupp : f w - f v - g v * (w - v) ≤ (g w - g v) * (w - v) := by
    linarith [hsub w v]
  have habs : |f w - f v - g v * (w - v)| ≤ |g w - g v| * |w - v| := by
    rw [abs_of_nonneg hlow]
    exact hupp.trans (by simpa only [abs_mul] using le_abs_self ((g w - g v) * (w - v)))
  simp only [Real.norm_eq_abs, smul_eq_mul]
  calc
    |f w - f v - (w - v) * g v| = |f w - f v - g v * (w - v)| := by ring_nf
    _ ≤ |g w - g v| * |w - v| := habs
    _ ≤ c * |w - v| := mul_le_mul_of_nonneg_right hw.le (abs_nonneg _)

/-- Differentiability in `v` and Legendre duality identities for `paramLegendre` (Remark 2.1,
`rem:Lagrangian`, lines 424–436, and `compos D_{v}L and D_{p}H`, lines 432–436): under the
pointwise hypotheses of Assumption 1 (`assump:H`, lines 412–421) at `x`, `paramLegendre H x` is
`C¹` on `ℝ`, satisfies `HasDerivAt (paramLegendre H x) (-p) v` whenever `DpH x p = -v`, and
satisfies
* `DpH x (-deriv (paramLegendre H x) v) = -v`,
* `H x (-deriv (paramLegendre H x) v) = v * deriv (paramLegendre H x) v - paramLegendre H x v`,
* `deriv (paramLegendre H x) (-DpH x p) = -p`.

Differences from the source: the converse identity `deriv (paramLegendre H x) (-DpH x p) = -p`,
used silently in the Linking Lemma (line 588), is stated explicitly alongside the two displayed
identities of `compos D_{v}L and D_{p}H`. `ContDiff ℝ 1 (paramLegendre H x)` certifies that
`deriv (paramLegendre H x)` is everywhere an actual derivative. -/
theorem paramLegendre_hasDerivAt_and_duality {H DpH : ℝ → ℝ → ℝ} {x : ℝ}
    (hDpH : ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hsuper : Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ p : ℝ, 0 < deriv (DpH x) p) :
    ContDiff ℝ 1 (paramLegendre H x) ∧
      (∀ v p : ℝ, DpH x p = -v → HasDerivAt (paramLegendre H x) (-p) v) ∧
      (∀ v : ℝ, DpH x (-deriv (paramLegendre H x) v) = -v) ∧
      (∀ v : ℝ,
        H x (-deriv (paramLegendre H x) v) =
          v * deriv (paramLegendre H x) v - paramLegendre H x v) ∧
      ∀ p : ℝ, deriv (paramLegendre H x) (-DpH x p) = -p := by
  obtain ⟨hmono, _, _, _, hbij⟩ :=
    strictMono_continuous_bijective_of_superlinear hDpH hsuper hDppH
  let iso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (DpH x) hmono hbij.2
  let pStar : ℝ → ℝ := fun v => iso.symm (-v)
  have hpStar_eq : ∀ v : ℝ, DpH x (pStar v) = -v := fun v =>
    StrictMono.orderIsoOfSurjective_self_symm_apply (DpH x) hmono hbij.2 (-v)
  have hpStar_cont : Continuous pStar := iso.symm.continuous.comp continuous_neg
  have hL_eq : ∀ v : ℝ, paramLegendre H x v = -(v * pStar v) - H x (pStar v) := fun v =>
    ((paramLegendre_attainment_unique hDpH hsuper hDppH v).2.2 (pStar v) (hpStar_eq v)).2
  have hL_ge : ∀ w q : ℝ, -(w * q) - H x q ≤ paramLegendre H x w := by
    intro w q
    obtain ⟨hgreat, hval⟩ :=
      (paramLegendre_attainment_unique hDpH hsuper hDppH w).2.2 (pStar w) (hpStar_eq w)
    rw [hval]
    exact hgreat.2 ⟨q, rfl⟩
  have hsub : ∀ v w : ℝ, paramLegendre H x v + (-pStar v) * (w - v) ≤ paramLegendre H x w := by
    intro v w
    have h := hL_ge w (pStar v)
    rw [hL_eq v]
    linarith
  have hderiv_pStar : ∀ v : ℝ, HasDerivAt (paramLegendre H x) (-pStar v) v :=
    hasDerivAt_of_continuous_subgradient_real hpStar_cont.neg hsub
  have hderiv_of_eq : ∀ v p : ℝ, DpH x p = -v → HasDerivAt (paramLegendre H x) (-p) v := by
    intro v p hp
    have hpeq : p = pStar v := hmono.injective (hp.trans (hpStar_eq v).symm)
    rw [hpeq]
    exact hderiv_pStar v
  have hderiv_val : ∀ v : ℝ, deriv (paramLegendre H x) v = -pStar v := fun v =>
    (hderiv_pStar v).deriv
  have hc1 : ContDiff ℝ 1 (paramLegendre H x) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun v => (hderiv_pStar v).differentiableAt, ?_⟩
    have hfun : deriv (paramLegendre H x) = fun v => -pStar v := funext hderiv_val
    rw [hfun]
    exact continuous_neg.comp hpStar_cont
  refine ⟨hc1, hderiv_of_eq, ?_, ?_, ?_⟩
  · intro v
    rw [hderiv_val v, neg_neg]
    exact hpStar_eq v
  · intro v
    have h := hL_eq v
    rw [hderiv_val v, neg_neg]
    linarith
  · intro p
    exact (hderiv_of_eq (-DpH x p) p (neg_neg (DpH x p)).symm).deriv

/-- Strict convexity of `paramLegendre H x` on `ℝ` and its strict supporting-tangent inequality
(Remark 2.1, `rem:Lagrangian`, line 425, and the strict convexity inequality invoked in the proof
of Theorem 1.2, `uniq. assoc. prob.`, line 645): under the pointwise hypotheses of Assumption 1
(`assump:H`, lines 412–421) at `x`, `paramLegendre H x` is strictly convex on `Set.univ` and
`paramLegendre H x v + deriv (paramLegendre H x) v * (w - v) < paramLegendre H x w` whenever
`w ≠ v`.

Differences from the source: Remark 2.1 states strict convexity of `L(x, ·)` while line 645 uses
the strict tangent lower bound directly; both forms are proved together here. -/
theorem paramLegendre_strictConvexOn {H DpH : ℝ → ℝ → ℝ} {x : ℝ}
    (hDpH : ∀ p : ℝ, HasDerivAt (H x) (DpH x p) p)
    (hsuper : Tendsto (fun p : ℝ => H x p / |p|) (cocompact ℝ) atTop)
    (hDppH : ∀ p : ℝ, 0 < deriv (DpH x) p) :
    StrictConvexOn ℝ Set.univ (paramLegendre H x) ∧
      ∀ v w : ℝ, w ≠ v →
        paramLegendre H x v + deriv (paramLegendre H x) v * (w - v) <
          paramLegendre H x w := by
  obtain ⟨hmono, _, _, _, _⟩ :=
    strictMono_continuous_bijective_of_superlinear hDpH hsuper hDppH
  obtain ⟨hc1, _, hcomp, hHval, _⟩ :=
    paramLegendre_hasDerivAt_and_duality hDpH hsuper hDppH
  have htan : ∀ v w : ℝ, w ≠ v →
      paramLegendre H x v + deriv (paramLegendre H x) v * (w - v) < paramLegendre H x w := by
    intro v w hwv
    set pv : ℝ := -deriv (paramLegendre H x) v
    set pw : ℝ := -deriv (paramLegendre H x) w
    have hpv : DpH x pv = -v := hcomp v
    have hpw : DpH x pw = -w := hcomp w
    have hpne : pv ≠ pw := by
      intro heq
      have : -v = -w := hpv.symm.trans (heq ▸ hpw)
      exact hwv (neg_injective this).symm
    have hstrict := strictMax_objective_of_DpH_eq hDpH hmono hpw pv hpne
    have hLw : paramLegendre H x w = -(w * pw) - H x pw :=
      ((paramLegendre_attainment_unique hDpH hsuper hDppH w).2.2 pw hpw).2
    have hLv : paramLegendre H x v = -(v * pv) - H x pv :=
      ((paramLegendre_attainment_unique hDpH hsuper hDppH v).2.2 pv hpv).2
    have hlin : paramLegendre H x v + deriv (paramLegendre H x) v * (w - v) =
        -(w * pv) - H x pv := by
      rw [hLv]
      dsimp [pv]
      ring
    linarith
  have hderiv_mono : StrictMono (deriv (paramLegendre H x)) := by
    intro v w hvw
    by_contra hnot
    have hle : -deriv (paramLegendre H x) v ≤ -deriv (paramLegendre H x) w := by linarith
    have hDpH_le : DpH x (-deriv (paramLegendre H x) v) ≤
        DpH x (-deriv (paramLegendre H x) w) := hmono.monotone hle
    rw [hcomp v, hcomp w] at hDpH_le
    linarith
  have hstrictConv : StrictConvexOn ℝ Set.univ (paramLegendre H x) :=
    StrictMonoOn.strictConvexOn_of_deriv convex_univ hc1.continuous.continuousOn
      fun _ _ _ _ hlt => hderiv_mono hlt
  exact ⟨hstrictConv, htan⟩

end AnalysisBase.Convex
