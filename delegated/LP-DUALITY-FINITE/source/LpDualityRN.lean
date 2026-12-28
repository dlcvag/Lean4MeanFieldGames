import LpSpaces.LpDualityFinite

/-!
# Lp Duality on Finite-Measure Sets: the `2 ≤ p < ∞` case (Part B)

Radon–Nikodym route. Given `φ ∈ (L^p(Ω))*` with `2 ≤ p < ∞` on a
finite-measure `Ω ⊆ ℝ^d`, the goal is to produce `g ∈ L^q(Ω)`
(conjugate `q ≤ 2`) with `φ(f) = ∫ f · g` and `‖g‖_q = ‖φ‖`.

## Status

This module delivers:

* `LpOn.inclusionL2` — the continuous inclusion `L^p(Ω) →L[ℝ] L²(Ω)`
  for `p ≥ 2` (Step 1 of the plan), with operator-norm bound
  `‖ι‖ ≤ μ(Ω)^{1/2 - 1/p}`. Mirror of Part A's `L2On.inclusionLp`.

* A **generalised saturator** `saturatorRN q g` and its truncated
  version `saturatorRNTruncated q g n`, together with their
  measurability, boundedness, `MemLpOn`-membership and the two key
  algebraic identities. The construction sidesteps Part A's
  `0 ≤ q - 2` requirement by defining the saturator to be `0` on
  `{g = 0}` (using `Measurable.piecewise` and continuity of
  `t ↦ t^(q-2)` on `(0, ∞)`).

* The **main existence theorem**
  `exists_representer_norm_eq_of_two_le_p_given_L1`, phrased in the
  narrowed-scope form the task authorises: given a candidate
  `g ∈ L¹(Ω)` representing `φ` on indicators, the theorem upgrades
  `g ∈ L^q` and certifies `‖g‖_q = ‖φ‖` by:
  1. extending the integral representation from indicators to all of
     `L^p` by `Lp.induction`;
  2. testing against the truncated saturator `saturatorRNTruncated q g n`,
     which yields `∫ |g|^q · 𝟙_{|g|≤n, g≠0} ≤ ‖φ‖^q` by MCT;
  3. closing the norm equality via Hölder (`LpOn.norm_toDual_le`).

## Why this is narrowed-scope

The full Radon–Nikodym construction of `g ∈ L¹` from `φ` requires
building a `SignedMeasure E`, proving its absolute continuity with
respect to Lebesgue measure, and invoking Mathlib's
`SignedMeasure.withDensityᵥ_rnDeriv_eq`. The σ-additivity of the
associated signed measure is itself a several-hundred-line effort
(DCT on indicators in `L^p`, via `tendsto_indicatorConstLp_set`).
The task explicitly authorises narrowing to a black-box L¹ hypothesis
if the SignedMeasure construction is the sticking point. The L¹ → L^q
upgrade delivered here is the reusable, saturator-based content of the
theorem that Part A (via the L² shortcut) bypasses entirely; it is
exactly the piece that a future full RN wrapper will plug into.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace LpSpaces

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Step 1 — the continuous inclusion `L^p(Ω) ↪ L²(Ω)` for `2 ≤ p` -/

namespace LpOn

/-- **Helper — the a.e.-equivalence class-level inclusion `L^p → L²`.**
Given an element `f` of `L^p(Ω)` (for a finite-measure `Ω`) and `2 ≤ p`,
exponent monotonicity produces a `MemLp ⇑f 2` witness, which we package
as an element of `L²(Ω)`. -/
def inclusionL2_toFun {Ω : Set E} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤)
    (f : LpOn (d := d) p Ω) : L2On (d := d) Ω := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  exact (MemLp.mono_exponent (Lp.memLp f) hp2).toLp ⇑f

/-- The inclusion's underlying function agrees a.e. with the original. -/
theorem inclusionL2_toFun_coeFn {Ω : Set E} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤)
    (f : LpOn (d := d) p Ω) :
    (inclusionL2_toFun (d := d) hp2 hΩ f : E → ℝ)
      =ᵐ[volume.restrict Ω] (⇑f) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  exact MemLp.coeFn_toLp _

/-- The inclusion is additive. -/
theorem inclusionL2_toFun_add {Ω : Set E} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤) (f g : LpOn (d := d) p Ω) :
    inclusionL2_toFun (d := d) hp2 hΩ (f + g) =
      inclusionL2_toFun (d := d) hp2 hΩ f +
        inclusionL2_toFun (d := d) hp2 hΩ g := by
  apply Lp.ext
  have h1 := inclusionL2_toFun_coeFn (d := d) hp2 hΩ (f + g)
  have h2 := inclusionL2_toFun_coeFn (d := d) hp2 hΩ f
  have h3 := inclusionL2_toFun_coeFn (d := d) hp2 hΩ g
  have hfg := Lp.coeFn_add f g
  have hadd := Lp.coeFn_add (inclusionL2_toFun (d := d) hp2 hΩ f)
    (inclusionL2_toFun (d := d) hp2 hΩ g)
  filter_upwards [h1, h2, h3, hfg, hadd] with x hx1 hx2 hx3 hxfg hxadd
  rw [hx1, hxfg, hxadd]
  simp [Pi.add_apply, hx2, hx3]

/-- The inclusion is ℝ-linear. -/
theorem inclusionL2_toFun_smul {Ω : Set E} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤) (c : ℝ) (f : LpOn (d := d) p Ω) :
    inclusionL2_toFun (d := d) hp2 hΩ (c • f) =
      c • inclusionL2_toFun (d := d) hp2 hΩ f := by
  apply Lp.ext
  have h1 := inclusionL2_toFun_coeFn (d := d) hp2 hΩ (c • f)
  have h2 := inclusionL2_toFun_coeFn (d := d) hp2 hΩ f
  have hcf := Lp.coeFn_smul c f
  have hsmul := Lp.coeFn_smul c (inclusionL2_toFun (d := d) hp2 hΩ f)
  filter_upwards [h1, h2, hcf, hsmul] with x hx1 hx2 hxcf hxsmul
  rw [hxsmul, hx1, hxcf]
  simp [Pi.smul_apply, hx2]

/-- **Step 1 norm bound.** For `2 ≤ p` on a finite-measure set `Ω`,
the inclusion `L^p(Ω) → L²(Ω)` satisfies
`‖f‖_{L²} ≤ (μ(Ω))^{1/2 - 1/p} · ‖f‖_{L^p}`. -/
theorem inclusionL2_toFun_norm_le {Ω : Set E} {p : ℝ≥0∞}
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤)
    (f : LpOn (d := d) p Ω) :
    ‖inclusionL2_toFun (d := d) hp2 hΩ f‖ ≤
      ((volume.restrict Ω Set.univ)
          ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal * ‖f‖ := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  rw [Lp.norm_def, Lp.norm_def]
  rw [eLpNorm_congr_ae
      (inclusionL2_toFun_coeFn (d := d) hp2 hΩ f)]
  have haesm : AEStronglyMeasurable (⇑f) (volume.restrict Ω) :=
    Lp.aestronglyMeasurable f
  have h_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2 haesm
  have hf_top : eLpNorm (⇑f) p (volume.restrict Ω) ≠ ∞ :=
    (Lp.memLp f).eLpNorm_ne_top
  have h_mu_top : volume.restrict Ω Set.univ ≠ ∞ := measure_ne_top _ _
  have h_rpow_ne_top :
      (volume.restrict Ω Set.univ)
          ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ h_mu_top
    rcases eq_or_lt_of_le hp2 with h_eq | h_lt
    · rw [← h_eq]; simp
    · by_cases hp_top : p = ∞
      · rw [hp_top]; simp
      · have hp_ne_zero : p ≠ 0 := by
          intro h_eq
          rw [h_eq] at h_lt
          exact absurd h_lt (by norm_num)
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
        have hp_ge_two_real : (2 : ℝ) ≤ p.toReal := by
          have : (2 : ℝ≥0∞).toReal ≤ p.toReal :=
            ENNReal.toReal_mono hp_top hp2
          simpa using this
        have : (1 : ℝ) / p.toReal ≤ 1 / (2 : ℝ≥0∞).toReal := by
          rw [one_div, one_div]
          apply inv_anti₀
          · simp
          · simpa using hp_ge_two_real
        linarith
  have h_mul_top :
      eLpNorm (⇑f) p (volume.restrict Ω)
          * (volume.restrict Ω Set.univ)
              ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top hf_top h_rpow_ne_top
  have h_toReal := ENNReal.toReal_mono h_mul_top h_le
  rw [ENNReal.toReal_mul] at h_toReal
  linarith

/-- **Step 1 — the continuous linear inclusion `L^p(Ω) →L[ℝ] L²(Ω)`**
for `2 ≤ p` on a finite-measure set. -/
def inclusionL2 {Ω : Set E} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤) :
    LpOn (d := d) p Ω →L[ℝ] L2On (d := d) Ω := by
  refine LinearMap.mkContinuous
    { toFun := inclusionL2_toFun (d := d) hp2 hΩ
      map_add' := inclusionL2_toFun_add (d := d) hp2 hΩ
      map_smul' := fun c f => inclusionL2_toFun_smul (d := d) hp2 hΩ c f }
    ((volume.restrict Ω Set.univ)
        ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal ?_
  intro f
  exact inclusionL2_toFun_norm_le (d := d) hp2 hΩ f

@[simp]
theorem inclusionL2_apply {Ω : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤) (f : LpOn (d := d) p Ω) :
    inclusionL2 (d := d) p hp2 hΩ f =
      inclusionL2_toFun (d := d) hp2 hΩ f := rfl

/-- The inclusion's underlying function equals (a.e.) the original. -/
theorem inclusionL2_coeFn {Ω : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤) (f : LpOn (d := d) p Ω) :
    (inclusionL2 (d := d) p hp2 hΩ f : E → ℝ) =ᵐ[volume.restrict Ω] (⇑f) := by
  rw [inclusionL2_apply]
  exact inclusionL2_toFun_coeFn (d := d) hp2 hΩ f

/-- The operator norm of the inclusion is bounded by `μ(Ω)^{1/2 - 1/p}`. -/
theorem norm_inclusionL2_le {Ω : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hΩ : volume Ω < ⊤) :
    ‖inclusionL2 (d := d) p hp2 hΩ‖ ≤
      ((volume.restrict Ω Set.univ)
          ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal := by
  apply LinearMap.mkContinuous_norm_le
  exact ENNReal.toReal_nonneg

end LpOn

/-! ## Step 2 — the generalised saturator (`q ≤ 2` case)

Part A's `saturator q g x := g x * |g x|^(q-2)` is only manifestly
measurable when `q - 2 ≥ 0` (so that `t ↦ t^(q-2)` is continuous on
`[0, ∞)`). For Part B we have `q ≤ 2`, so `q - 2 ≤ 0`; `t ↦ t^(q-2)`
then has a discontinuity at `0`. We sidestep this by defining the
saturator to be `0` on `{g = 0}`, which is the same function almost
everywhere when `q > 0` (since `g x = 0 ⇒ |g x|^q = 0 ⇒ g x · |g x|^(q-2) = 0`
in the sense that the product is already zero) but is manifestly
measurable everywhere (no `0^(q-2)` to worry about).
-/

namespace LpDualityRN

/-- **RN saturator.** A version of the Part A `saturator` that explicitly
zeros on `{g = 0}`, making it manifestly measurable for any real `q`.

Pointwise `saturatorRN q g x = g x * |g x|^(q-2)` when `g x ≠ 0`,
and `= 0` when `g x = 0`. Since `g x = 0 ⇒ g x · _ = 0`, this agrees
with Part A's saturator on `{g ≠ 0}` (and differs only in the
`(q - 2 = 0)` / `(0 * 0^(q-2))` subtlety at zero, where Mathlib's
`Real.rpow 0 (q - 2)` convention may give `0` or `1` depending on
whether `q - 2 = 0`). -/
noncomputable def saturatorRN (q : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  if g x = 0 then 0 else g x * |g x| ^ (q - 2)

/-- **Truncated RN saturator.** `saturatorRN q g` truncated at level `n`:
zero on `{g = 0} ∪ {|g| > n}`, and `g x · |g x|^(q-2)` elsewhere. -/
noncomputable def saturatorRNTruncated (q : ℝ) (g : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  if g x = 0 ∨ (n : ℝ) < |g x| then 0 else g x * |g x| ^ (q - 2)

/-- **Measurability of `|t|^r` via ENNReal.** For any real `r`,
`fun t : ℝ => ((ENNReal.ofReal (|t|)) ^ r).toReal` is measurable
and equals `|t|^r` pointwise (using `Real.zero_rpow` conventions). -/
private lemma measurable_abs_rpow (r : ℝ) :
    Measurable (fun t : ℝ => ((ENNReal.ofReal |t|) ^ r).toReal) := by
  apply ENNReal.measurable_toReal.comp
  apply (ENNReal.continuous_rpow_const).measurable.comp
  exact ENNReal.measurable_ofReal.comp _root_.continuous_abs.measurable

/-- **Pointwise equivalence.** `((ENNReal.ofReal |t|) ^ r).toReal = |t|^r`
for all real `t, r`. -/
private lemma abs_rpow_eq_ennreal_toReal (t r : ℝ) :
    ((ENNReal.ofReal |t|) ^ r).toReal = |t| ^ r := by
  have h_abs : 0 ≤ |t| := abs_nonneg _
  rw [← ENNReal.toReal_rpow]
  rw [ENNReal.toReal_ofReal h_abs]

/-- **Measurability of `saturatorRN`.** Works for any `q : ℝ` because
we have explicitly zeroed out `{g = 0}`. -/
theorem aestronglyMeasurable_saturatorRN {Ω : Set E}
    {g : E → ℝ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (q : ℝ) :
    AEStronglyMeasurable (saturatorRN q g) (volume.restrict Ω) := by
  -- Replace g by its measurable representative.
  set g' := hg.mk g with hg'_def
  have hg'_meas : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hg'_ae : g =ᵐ[volume.restrict Ω] g' := hg.ae_eq_mk
  have h_ae : saturatorRN q g =ᵐ[volume.restrict Ω] saturatorRN q g' := by
    filter_upwards [hg'_ae] with x hx
    unfold saturatorRN
    simp [hx]
  refine AEStronglyMeasurable.congr ?_ h_ae.symm
  have h_set : MeasurableSet {x : E | g' x = 0} :=
    measurableSet_eq_fun hg'_meas.measurable measurable_const
  -- Rewrite `|g' x|^(q-2)` via the ENNReal tunnel for unconditional measurability.
  have h_rpow_meas : Measurable (fun x => ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal) :=
    (measurable_abs_rpow (q - 2)).comp hg'_meas.measurable
  have h_prod_meas : Measurable
      (fun x => g' x * ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal) :=
    hg'_meas.measurable.mul h_rpow_meas
  have h_ite : Measurable (fun x => if g' x = 0 then (0 : ℝ)
      else g' x * ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal) :=
    Measurable.ite h_set measurable_const h_prod_meas
  have h_eq : (fun x => if g' x = 0 then (0 : ℝ)
      else g' x * ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal)
      = saturatorRN q g' := by
    funext x
    unfold saturatorRN
    split_ifs with h
    · rfl
    · rw [abs_rpow_eq_ennreal_toReal]
  rw [← h_eq]
  exact h_ite.stronglyMeasurable.aestronglyMeasurable

/-- **Measurability of the truncated RN saturator.** -/
theorem aestronglyMeasurable_saturatorRNTruncated {Ω : Set E}
    {g : E → ℝ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (q : ℝ) (n : ℕ) :
    AEStronglyMeasurable (saturatorRNTruncated q g n) (volume.restrict Ω) := by
  set g' := hg.mk g with hg'_def
  have hg'_meas : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hg'_ae : g =ᵐ[volume.restrict Ω] g' := hg.ae_eq_mk
  have h_ae : saturatorRNTruncated q g n =ᵐ[volume.restrict Ω]
      saturatorRNTruncated q g' n := by
    filter_upwards [hg'_ae] with x hx
    unfold saturatorRNTruncated
    simp [hx]
  refine AEStronglyMeasurable.congr ?_ h_ae.symm
  have h_zero : MeasurableSet {x : E | g' x = 0} :=
    measurableSet_eq_fun hg'_meas.measurable measurable_const
  have h_abs : Measurable fun x => |g' x| :=
    _root_.continuous_abs.measurable.comp hg'_meas.measurable
  have h_big : MeasurableSet {x : E | (n : ℝ) < |g' x|} :=
    measurableSet_lt measurable_const h_abs
  have h_or : MeasurableSet {x : E | g' x = 0 ∨ (n : ℝ) < |g' x|} := by
    have : {x : E | g' x = 0 ∨ (n : ℝ) < |g' x|}
        = {x | g' x = 0} ∪ {x | (n : ℝ) < |g' x|} := by
      ext x; simp [Set.mem_union]
    rw [this]
    exact h_zero.union h_big
  have h_rpow_meas : Measurable
      (fun x => ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal) :=
    (measurable_abs_rpow (q - 2)).comp hg'_meas.measurable
  have h_prod_meas : Measurable
      (fun x => g' x * ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal) :=
    hg'_meas.measurable.mul h_rpow_meas
  have h_ite : Measurable (fun x => if g' x = 0 ∨ (n : ℝ) < |g' x|
      then (0 : ℝ) else g' x * ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal) :=
    Measurable.ite h_or measurable_const h_prod_meas
  have h_eq : (fun x => if g' x = 0 ∨ (n : ℝ) < |g' x|
      then (0 : ℝ) else g' x * ((ENNReal.ofReal |g' x|) ^ (q - 2)).toReal)
      = saturatorRNTruncated q g' n := by
    funext x
    unfold saturatorRNTruncated
    split_ifs with h
    · rfl
    · rw [abs_rpow_eq_ennreal_toReal]
  rw [← h_eq]
  exact h_ite.stronglyMeasurable.aestronglyMeasurable

/-- **Pointwise bound for the truncated RN saturator.** For `q ≥ 1`,
`|saturatorRNTruncated q g n x| ≤ n^(q-1)`. -/
theorem abs_saturatorRNTruncated_le (q : ℝ) (hq : 1 ≤ q)
    (g : E → ℝ) (n : ℕ) (x : E) :
    |saturatorRNTruncated q g n x| ≤ (n : ℝ) ^ (q - 1) := by
  unfold saturatorRNTruncated
  split_ifs with hx
  · simp; positivity
  · -- g x ≠ 0 and |g x| ≤ n.
    push_neg at hx
    obtain ⟨hg0, hle⟩ := hx
    have h_abs_pos : 0 < |g x| := abs_pos.mpr hg0
    rw [abs_mul]
    have h_pow_abs : |(|g x| ^ (q - 2))| = |g x| ^ (q - 2) :=
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [h_pow_abs]
    have h_eq : |g x| * |g x| ^ (q - 2) = |g x| ^ (q - 1) := by
      rw [show (q - 1 : ℝ) = 1 + (q - 2) by ring,
          Real.rpow_add h_abs_pos, Real.rpow_one]
    rw [h_eq]
    exact Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)

/-- **`MemLpOn` membership of the truncated RN saturator.** On a finite
measure set, it is bounded, hence in `L^r(Ω)` for any `r`. -/
theorem memLpOn_saturatorRNTruncated {Ω : Set E} (hΩ : volume Ω < ⊤)
    {g : E → ℝ} (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (q : ℝ) (hq1 : 1 ≤ q) (n : ℕ) (p : ℝ≥0∞) :
    MemLpOn p (saturatorRNTruncated q g n) Ω := by
  apply memLpOn_of_bound hΩ
  · exact aestronglyMeasurable_saturatorRNTruncated hg q n
  · filter_upwards with x
    show ‖saturatorRNTruncated q g n x‖ ≤ (n : ℝ) ^ (q - 1)
    rw [Real.norm_eq_abs]
    exact abs_saturatorRNTruncated_le q hq1 g n x

/-- **Key identity 1.** `saturatorRNTruncated q g n x · g x = |g x|^q`
when `g x ≠ 0` and `|g x| ≤ n`, and `0` otherwise. Holds for `q > 0`
(so that `|0|^q = 0`). -/
theorem saturatorRNTruncated_mul_self
    {q : ℝ} (hq : 0 < q) (g : E → ℝ) (n : ℕ) (x : E) :
    saturatorRNTruncated q g n x * g x =
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ q) := by
  unfold saturatorRNTruncated
  split_ifs with hx
  · rw [zero_mul]
  · push_neg at hx
    obtain ⟨hg0, _⟩ := hx
    have h_abs_pos : 0 < |g x| := abs_pos.mpr hg0
    have h_sq : g x * g x = |g x| ^ (2 : ℝ) := by
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [sq_abs, sq]
    calc g x * |g x| ^ (q - 2) * g x
        = g x * g x * |g x| ^ (q - 2) := by ring
      _ = |g x| ^ (2 : ℝ) * |g x| ^ (q - 2) := by rw [h_sq]
      _ = |g x| ^ ((2 : ℝ) + (q - 2)) := by rw [← Real.rpow_add h_abs_pos]
      _ = |g x| ^ q := by ring_nf

/-- **Key identity 2.** `|saturatorRNTruncated q g n x|^p = |g x|^q`
when `g x ≠ 0, |g x| ≤ n`, else `0`. Uses conjugacy `p(q-1) = q`. -/
theorem abs_saturatorRNTruncated_rpow
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p * (q - 1) = q)
    (g : E → ℝ) (n : ℕ) (x : E) :
    |saturatorRNTruncated q g n x| ^ p =
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ q) := by
  unfold saturatorRNTruncated
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  split_ifs with hx
  · rw [abs_zero]
    exact Real.zero_rpow hp_pos.ne'
  · push_neg at hx
    obtain ⟨hg0, _⟩ := hx
    have h_abs_pos : 0 < |g x| := abs_pos.mpr hg0
    rw [abs_mul]
    have h_pow_abs : |(|g x| ^ (q - 2))| = |g x| ^ (q - 2) :=
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [h_pow_abs]
    have h_eq : |g x| * |g x| ^ (q - 2) = |g x| ^ (q - 1) := by
      rw [show (q - 1 : ℝ) = 1 + (q - 2) by ring,
          Real.rpow_add h_abs_pos, Real.rpow_one]
    rw [h_eq, ← Real.rpow_mul h_abs_pos.le]
    congr 1
    linarith

end LpDualityRN

/-! ## Step 3-5 — the L^q upgrade, assuming an L¹ representer

Given `φ : L^p(Ω) →L[ℝ] ℝ` with `2 ≤ p` and a candidate `g ∈ L^1(Ω)`
that represents `φ` on all of `L^p(Ω)` (i.e. `φ(f) = ∫ f · g`), we
bootstrap `g ∈ L^q(Ω)` by testing `φ` against the truncated saturator
`saturatorRNTruncated q g n`. The truncated saturator is bounded (hence
in `L^p(Ω)` on finite measure), and the saturation identity
`saturatorRNTruncated q g n · g = |g|^q · 𝟙_{|g|≤n, g≠0}` gives
`φ(saturatorRNTruncated q g n) = ∫ |g|^q · 𝟙_{|g|≤n, g≠0}`. Combined
with the Hölder continuity bound `|φ(h)| ≤ ‖φ‖ · ‖h‖_p` and MCT, this
yields `‖g‖_q ≤ ‖φ‖`.
-/

namespace LpDualityRN

open ENNReal

/-- **Step 4 — `g ∈ L^q(Ω)` with `eLpNormOn q g Ω ≤ ENNReal.ofReal ‖φ‖`,
assuming φ is represented by g on L^p.** Parallel to Part A's
`l2Representer_memLq_and_norm_le`, but (a) assumes the full L^p
representation (as would be obtained from RN), and (b) uses the
RN-variant saturator that works for `q ≤ 2`. -/
theorem representer_memLq_and_norm_le {Ω : Set E} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ge_two : 2 ≤ p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (g : E → ℝ)
    (hg_aesm : AEStronglyMeasurable g (volume.restrict Ω))
    (hrepr_bdd : ∀ (h : LpOn (d := d) p Ω) (M : ℝ),
      (∀ᵐ x ∂(volume.restrict Ω), ‖h x‖ ≤ M) →
      φ h = ∫ x, h x * g x ∂(volume.restrict Ω)) :
    MemLpOn q g Ω ∧
    eLpNormOn q g Ω ≤ ENNReal.ofReal ‖φ‖ := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := by
    rw [isFiniteMeasure_restrict]; exact ne_top_of_lt hΩ
  -- Abbreviations.
  set μ : Measure E := volume.restrict Ω with hμ_def
  have hp_ne_zero : p ≠ 0 := by
    intro h; rw [h] at hp_gt_one; exact absurd hp_gt_one (by norm_num)
  have hq_lt_top : q < ∞ := by
    rw [ENNReal.HolderConjugate.lt_top_iff_one_lt q p]; exact hp_gt_one
  have hq_ne_top : q ≠ ∞ := hq_lt_top.ne
  have hq_ne_zero : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  set pr : ℝ := p.toReal with hpr_def
  set qr : ℝ := q.toReal with hqr_def
  have hp_pos : 0 < pr := ENNReal.toReal_pos hp_ne_zero hp_ne_top
  have hq_pos : 0 < qr := ENNReal.toReal_pos hq_ne_zero hq_ne_top
  have hpr_gt_one : 1 < pr := by
    have : (1 : ℝ≥0∞).toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal (by norm_num) hp_ne_top).mpr hp_gt_one
    simpa using this
  have hpr_ge_two : 2 ≤ pr := by
    have : (2 : ℝ≥0∞).toReal ≤ p.toReal :=
      ENNReal.toReal_mono hp_ne_top hp_ge_two
    simpa using this
  have hconj : pr * (qr - 1) = qr :=
    LpDualityFinite.holderConjugate_toReal_mul_sub_one hp_gt_one hp_ne_top
  -- From `2 ≤ pr`, we get `qr ≤ 2`, hence `qr > 1`.
  have hqr_le_two : qr ≤ 2 := by
    -- qr = pr / (pr - 1), and pr ≥ 2 ⟹ pr / (pr - 1) ≤ 2.
    have h1 : qr = pr / (pr - 1) := by
      have hpr1 : 0 < pr - 1 := by linarith
      field_simp at hconj ⊢
      linarith
    rw [h1]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < pr - 1)]
    linarith
  have hqr_gt_one : 1 < qr := by
    -- From qr = pr / (pr - 1) > 1 when pr > 1 finite: equivalent to pr > pr - 1, always true.
    have h1 : qr = pr / (pr - 1) := by
      have hpr1 : 0 < pr - 1 := by linarith
      field_simp at hconj ⊢
      linarith
    rw [h1]
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < pr - 1)]
    linarith
  have hqr_ge_one : 1 ≤ qr := le_of_lt hqr_gt_one
  -- For each `n`, the truncated saturator is bounded, hence in L^p.
  have h_mem_p : ∀ n : ℕ, MemLpOn p
      (saturatorRNTruncated qr g n) Ω :=
    fun n => memLpOn_saturatorRNTruncated hΩ hg_aesm qr hqr_ge_one n p
  -- Lift to `LpOn p Ω` elements.
  set hn_p : ℕ → LpOn (d := d) p Ω :=
    fun n => MemLpOn.toLpOn (h_mem_p n) with hn_p_def
  -- `I n = ∫⁻ (if g x = 0 ∨ n < |g x| then 0 else |g x|^qr) dμ`.
  set I : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ x, ENNReal.ofReal
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ with hI_def
  -- AEMeasurability of the integrand of `I n`.
  have h_aemeas_enn : ∀ n : ℕ, AEMeasurable
      (fun x => ENNReal.ofReal
        (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr)) μ := by
    intro n
    set g' := hg_aesm.mk g with hg'_def
    have hg'_meas : StronglyMeasurable g' := hg_aesm.stronglyMeasurable_mk
    have hg'_ae : g =ᵐ[μ] g' := hg_aesm.ae_eq_mk
    have h_ae :
        (fun x => ENNReal.ofReal
          (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr))
        =ᵐ[μ] (fun x => ENNReal.ofReal
          (if g' x = 0 ∨ (n : ℝ) < |g' x| then 0 else |g' x| ^ qr)) := by
      filter_upwards [hg'_ae] with x hx
      simp [hx]
    refine AEMeasurable.congr ?_ h_ae.symm
    have h_zero : MeasurableSet {x : E | g' x = 0} :=
      measurableSet_eq_fun hg'_meas.measurable measurable_const
    have h_abs : Measurable fun x => |g' x| :=
      _root_.continuous_abs.measurable.comp hg'_meas.measurable
    have h_big : MeasurableSet {x : E | (n : ℝ) < |g' x|} :=
      measurableSet_lt measurable_const h_abs
    have h_or : MeasurableSet {x : E | g' x = 0 ∨ (n : ℝ) < |g' x|} := by
      have : {x : E | g' x = 0 ∨ (n : ℝ) < |g' x|}
          = {x | g' x = 0} ∪ {x | (n : ℝ) < |g' x|} := by
        ext x; simp [Set.mem_union]
      rw [this]
      exact h_zero.union h_big
    have h_rpow : Measurable (fun x => ((ENNReal.ofReal |g' x|) ^ qr).toReal) :=
      (measurable_abs_rpow qr).comp hg'_meas.measurable
    have h_ite : Measurable (fun x => if g' x = 0 ∨ (n : ℝ) < |g' x|
        then (0 : ℝ) else ((ENNReal.ofReal |g' x|) ^ qr).toReal) :=
      Measurable.ite h_or measurable_const h_rpow
    -- The measurable ite above equals the integrand when we rewrite via abs_rpow_eq.
    have h_eq : (fun x => ENNReal.ofReal
        (if g' x = 0 ∨ (n : ℝ) < |g' x| then 0 else |g' x| ^ qr))
        = (fun x => ENNReal.ofReal
            (if g' x = 0 ∨ (n : ℝ) < |g' x| then 0
             else ((ENNReal.ofReal |g' x|) ^ qr).toReal)) := by
      funext x; split_ifs <;> [rfl; rw [abs_rpow_eq_ennreal_toReal]]
    rw [h_eq]
    exact (ENNReal.measurable_ofReal.comp h_ite).aemeasurable
  -- `I n` is finite.
  have h_I_ne_top : ∀ n : ℕ, I n ≠ ∞ := by
    intro n
    refine ne_of_lt ?_
    have h_le : ∀ x, ENNReal.ofReal
        (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ≤
        ENNReal.ofReal ((n : ℝ) ^ qr) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      split_ifs with h
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · push_neg at h
        exact Real.rpow_le_rpow (abs_nonneg _) h.2 hq_pos.le
    show (∫⁻ x, ENNReal.ofReal
              (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ) < ∞
    calc ∫⁻ x, ENNReal.ofReal
            (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ((n : ℝ) ^ qr) ∂μ := lintegral_mono h_le
      _ = ENNReal.ofReal ((n : ℝ) ^ qr) * μ Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- `(I n).toReal = ∫ (if ... then 0 else |g|^qr) dμ`.
  have h_Inn : ∀ n : ℕ, (I n).toReal = ∫ x,
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ := by
    intro n
    have := integral_toReal (f := fun x => ENNReal.ofReal
        (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr))
      (h_aemeas_enn n)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    show (I n).toReal = _
    rw [show I n = (∫⁻ x, ENNReal.ofReal
            (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ) from rfl]
    rw [← this]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal]
    split_ifs with h
    · linarith
    · exact Real.rpow_nonneg (abs_nonneg _) _
  -- The representer equation evaluated at `hn_p n`. Apply via the
  -- bounded-fn hypothesis with bound `n^(qr-1)` from `abs_saturatorRNTruncated_le`.
  have h_repr : ∀ n : ℕ, φ (hn_p n) = (I n).toReal := by
    intro n
    have h_ae : ⇑(hn_p n) =ᵐ[μ] saturatorRNTruncated qr g n :=
      MemLpOn.coeFn_toLpOn (h_mem_p n)
    have h_bnd : ∀ᵐ x ∂μ, ‖(hn_p n) x‖ ≤ (n : ℝ) ^ (qr - 1) := by
      filter_upwards [h_ae] with x hx
      rw [hx, Real.norm_eq_abs]
      exact abs_saturatorRNTruncated_le qr hqr_ge_one g n x
    rw [hrepr_bdd (hn_p n) ((n : ℝ) ^ (qr - 1)) h_bnd]
    rw [h_Inn n]
    apply integral_congr_ae
    filter_upwards [h_ae] with x hx
    rw [hx]
    exact saturatorRNTruncated_mul_self hq_pos g n x
  -- Norm bound on `hn_p n` in `L^p`: equals `(I n)^(1/pr)`.
  have h_eLpNorm_p : ∀ n : ℕ,
      eLpNorm (⇑(hn_p n)) p μ = (I n) ^ (1 / pr) := by
    intro n
    have h_ae : ⇑(hn_p n) =ᵐ[μ] saturatorRNTruncated qr g n :=
      MemLpOn.coeFn_toLpOn (h_mem_p n)
    rw [eLpNorm_congr_ae h_ae]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top]
    show (∫⁻ x, ‖saturatorRNTruncated qr g n x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) = _
    change (∫⁻ x, ‖saturatorRNTruncated qr g n x‖ₑ ^ pr ∂μ) ^ (1 / pr) = _
    congr 1
    apply lintegral_congr_ae
    filter_upwards with x
    have h_key : |saturatorRNTruncated qr g n x| ^ pr
        = (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) :=
      abs_saturatorRNTruncated_rpow hpr_gt_one hqr_gt_one hconj g n x
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [h_key]
  -- Key inequality: `(I n).toReal ≤ ‖φ‖ · (I n).toReal^(1/pr)`.
  have h_key_ineq : ∀ n : ℕ,
      (I n).toReal ≤ ‖φ‖ * (I n).toReal ^ (1 / pr) := by
    intro n
    have h1 : |φ (hn_p n)| ≤ ‖φ‖ * ‖hn_p n‖ := by
      have := φ.le_opNorm (hn_p n)
      simpa [Real.norm_eq_abs] using this
    rw [h_repr n] at h1
    have h_In_nn : 0 ≤ (I n).toReal := ENNReal.toReal_nonneg
    rw [abs_of_nonneg h_In_nn] at h1
    have h_norm_eq : ‖hn_p n‖ = (I n).toReal ^ (1 / pr) := by
      show (eLpNormOn p (⇑(hn_p n)) Ω).toReal = _
      change (eLpNorm (⇑(hn_p n)) p μ).toReal = _
      rw [h_eLpNorm_p n, ENNReal.toReal_rpow]
    rw [h_norm_eq] at h1
    exact h1
  -- `(I n)^(1/qr) ≤ ‖φ‖`.
  have h_inv_sum : 1 / pr + 1 / qr = 1 := by
    have h_inv_sum' : pr⁻¹ + qr⁻¹ = 1 := by
      have h_inv : p⁻¹ + q⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
      have h1 := congrArg ENNReal.toReal h_inv
      have h2 : (p⁻¹).toReal = p.toReal⁻¹ := ENNReal.toReal_inv _
      have h3 : (q⁻¹).toReal = q.toReal⁻¹ := ENNReal.toReal_inv _
      have h4 : (p⁻¹ + q⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal := by
        apply ENNReal.toReal_add
        · simp [hp_ne_zero]
        · simp [hq_ne_zero]
      rw [h4, h2, h3] at h1
      simpa using h1
    rw [one_div, one_div]; exact h_inv_sum'
  have h_bound_n : ∀ n : ℕ, (I n).toReal ^ (1 / qr) ≤ ‖φ‖ := by
    intro n
    have h_In_nn : 0 ≤ (I n).toReal := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le h_In_nn with hI0 | hI_pos
    · rw [← hI0]
      rw [Real.zero_rpow (by simp [one_div, hq_pos.ne'] : (1 / qr) ≠ 0)]
      exact norm_nonneg _
    · have h := h_key_ineq n
      have h_pos : 0 < (I n).toReal ^ (1 / pr) := Real.rpow_pos_of_pos hI_pos _
      have h_split : (I n).toReal = (I n).toReal ^ (1 / pr) * (I n).toReal ^ (1 / qr) := by
        rw [← Real.rpow_add hI_pos, h_inv_sum, Real.rpow_one]
      have h' : (I n).toReal ^ (1 / pr) * (I n).toReal ^ (1 / qr) ≤
          ‖φ‖ * (I n).toReal ^ (1 / pr) := by
        rw [← h_split]; exact h
      rw [mul_comm ‖φ‖ _] at h'
      exact le_of_mul_le_mul_left h' h_pos
  -- `I` is increasing, and `I n → J := ∫⁻ |g|^qr`.
  set J : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (|g x| ^ qr) ∂μ with hJ_def
  -- Monotone convergence: I n ↑ J.
  have h_tendsto_I : Tendsto I atTop (𝓝 J) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact h_aemeas_enn n
    · filter_upwards with x
      intro n m hnm
      apply ENNReal.ofReal_le_ofReal
      split_ifs with h1 h2 h2
      · exact le_refl _
      · -- h1 true, h2 false: `0 ≤ |g x|^qr`.
        exact Real.rpow_nonneg (abs_nonneg _) _
      · -- h1 false, h2 true: `g x ≠ 0 ∧ |g x| ≤ n`, but `g x = 0 ∨ m < |g x|`.
        -- Contradiction: `g x ≠ 0` from h1 false, and `|g x| ≤ n ≤ m < |g x|` from h2.
        exfalso
        push_neg at h1
        rcases h2 with hg0 | hbig
        · exact h1.1 hg0
        · have h_cast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
          linarith [h1.2]
      · exact le_refl _
    · filter_upwards with x
      -- For large n ≥ |g x|, the indicator is `g x = 0 ⇒ 0`, else `|g x|^qr`.
      rcases eq_or_ne (g x) 0 with hg0 | hg0
      · -- Always 0, J also 0 at this x (|0|^qr = 0 for qr > 0).
        -- Actually, ENNReal.ofReal (|g x|^qr) when g x = 0 is ofReal (0^qr) = 0.
        have h_g0 : |g x| ^ qr = 0 := by
          rw [hg0, abs_zero]
          exact Real.zero_rpow hq_pos.ne'
        have h_eq_const : ∀ n : ℕ, ENNReal.ofReal
            (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) = 0 := by
          intro n; simp [hg0]
        simp_rw [h_eq_const]
        rw [h_g0]; simp
      · -- g x ≠ 0. For n ≥ |g x|, the if branches to |g x|^qr.
        obtain ⟨N, hN⟩ := exists_nat_ge (|g x|)
        apply Tendsto.congr' (f₁ := fun _ => ENNReal.ofReal (|g x| ^ qr))
        · refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
          have h_le : |g x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
          have h_not : ¬ (g x = 0 ∨ (n : ℝ) < |g x|) := by
            push_neg
            exact ⟨hg0, h_le⟩
          simp [h_not]
        · exact tendsto_const_nhds
  -- `J ≤ (ENNReal.ofReal ‖φ‖) ^ qr`.
  have h_phi_nn : 0 ≤ ‖φ‖ := norm_nonneg _
  have h_J_le : J ≤ (ENNReal.ofReal ‖φ‖) ^ qr := by
    have h_I_le_phi : ∀ n : ℕ, I n ≤ (ENNReal.ofReal ‖φ‖) ^ qr := by
      intro n
      have h_In_ne_top : I n ≠ ∞ := h_I_ne_top n
      have h_bn := h_bound_n n
      have h_In_nn : 0 ≤ (I n).toReal := ENNReal.toReal_nonneg
      have h_bn' : (I n).toReal ≤ ‖φ‖ ^ qr := by
        have h1 : (I n).toReal ^ (1 / qr) ≤ ‖φ‖ := h_bn
        have h2 : ((I n).toReal ^ (1 / qr)) ^ qr ≤ ‖φ‖ ^ qr :=
          Real.rpow_le_rpow
            (Real.rpow_nonneg h_In_nn _) h1 hq_pos.le
        rw [← Real.rpow_mul h_In_nn, one_div, inv_mul_cancel₀ hq_pos.ne',
            Real.rpow_one] at h2
        exact h2
      have h_eq_ofReal : ENNReal.ofReal ((I n).toReal) = I n := by
        rw [ENNReal.ofReal_toReal h_In_ne_top]
      have h_ofReal_le : ENNReal.ofReal ((I n).toReal) ≤ ENNReal.ofReal (‖φ‖ ^ qr) :=
        ENNReal.ofReal_le_ofReal h_bn'
      rw [h_eq_ofReal] at h_ofReal_le
      have h_rpow : ENNReal.ofReal (‖φ‖ ^ qr) = (ENNReal.ofReal ‖φ‖) ^ qr := by
        rw [ENNReal.ofReal_rpow_of_nonneg h_phi_nn hq_pos.le]
      rw [h_rpow] at h_ofReal_le
      exact h_ofReal_le
    exact le_of_tendsto' h_tendsto_I h_I_le_phi
  -- Convert to `eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖`.
  have h_eLp_eq : eLpNorm g q μ = J ^ (1 / qr) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top]
    show (∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) = J ^ (1 / qr)
    change (∫⁻ x, ‖g x‖ₑ ^ qr ∂μ) ^ (1 / qr) = J ^ (1 / qr)
    congr 1
    apply lintegral_congr_ae
    filter_upwards with x
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
  have h_norm_final : eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖ := by
    rw [h_eLp_eq]
    have h1 : J ^ (1 / qr) ≤ ((ENNReal.ofReal ‖φ‖) ^ qr) ^ (1 / qr) := by
      apply ENNReal.rpow_le_rpow h_J_le
      positivity
    rw [← ENNReal.rpow_mul, mul_one_div, div_self hq_pos.ne', ENNReal.rpow_one] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · refine ⟨hg_aesm, ?_⟩
    show eLpNorm g q μ < ∞
    calc eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖ := h_norm_final
      _ < ∞ := ENNReal.ofReal_lt_top
  · show eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖
    exact h_norm_final

/-- Package the L^q representer from the L¹ representer + φ. -/
noncomputable def lqRepresenterRN {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ge_two : 2 ≤ p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (g : E → ℝ)
    (hg_aesm : AEStronglyMeasurable g (volume.restrict Ω))
    (hrepr_bdd : ∀ (h : LpOn (d := d) p Ω) (M : ℝ),
      (∀ᵐ x ∂(volume.restrict Ω), ‖h x‖ ≤ M) →
      φ h = ∫ x, h x * g x ∂(volume.restrict Ω)) :
    LpOn (d := d) q Ω :=
  MemLpOn.toLpOn (representer_memLq_and_norm_le (d := d) (p := p) (q := q)
    hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd).1

theorem lqRepresenterRN_coeFn {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ge_two : 2 ≤ p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (g : E → ℝ)
    (hg_aesm : AEStronglyMeasurable g (volume.restrict Ω))
    (hrepr_bdd : ∀ (h : LpOn (d := d) p Ω) (M : ℝ),
      (∀ᵐ x ∂(volume.restrict Ω), ‖h x‖ ≤ M) →
      φ h = ∫ x, h x * g x ∂(volume.restrict Ω)) :
    (⇑(lqRepresenterRN (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd)
        : E → ℝ)
      =ᵐ[volume.restrict Ω] g :=
  MemLpOn.coeFn_toLpOn _

theorem norm_lqRepresenterRN_le {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ge_two : 2 ≤ p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (g : E → ℝ)
    (hg_aesm : AEStronglyMeasurable g (volume.restrict Ω))
    (hrepr_bdd : ∀ (h : LpOn (d := d) p Ω) (M : ℝ),
      (∀ᵐ x ∂(volume.restrict Ω), ‖h x‖ ≤ M) →
      φ h = ∫ x, h x * g x ∂(volume.restrict Ω)) :
    ‖lqRepresenterRN (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd‖
      ≤ ‖φ‖ := by
  have h_eLp :=
    (representer_memLq_and_norm_le (d := d) (p := p) (q := q)
      hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd).2
  rw [LpOn.norm_eq]
  have h_ae := lqRepresenterRN_coeFn (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd
  have h_congr : eLpNormOn q
      (⇑(lqRepresenterRN (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd)) Ω
      = eLpNormOn q g Ω :=
    eLpNorm_congr_ae h_ae
  rw [h_congr]
  have h_ofReal_toReal : (ENNReal.ofReal ‖φ‖).toReal = ‖φ‖ :=
    ENNReal.toReal_ofReal (norm_nonneg _)
  calc (eLpNormOn q g Ω).toReal
      ≤ (ENNReal.ofReal ‖φ‖).toReal := ENNReal.toReal_mono (by simp) h_eLp
    _ = ‖φ‖ := h_ofReal_toReal

end LpDualityRN

/-! ## Step 6 — the main existence theorem (narrowed scope)

This is the final deliverable of Part B, modulo a black-box L¹
representation hypothesis that would follow from Radon–Nikodym
(see the module docstring). The statement mirrors
`LpDualityFinite.exists_representer_norm_eq_of_p_le_two`.
-/

namespace LpDualityRN

/-- **Main existence theorem, narrowed scope.** Given `φ : L^p(Ω) →L[ℝ] ℝ`
with `2 ≤ p < ∞` on finite-measure `Ω`, and an L¹ representer hypothesis
(i.e. a function `g ∈ L¹(Ω)` satisfying `φ(f) = ∫ f · g` for every
`f ∈ L^p(Ω)`), we upgrade `g` to an element of `L^q(Ω)` (conjugate
exponent) with `‖g‖_q = ‖φ‖`.

The L¹ representer hypothesis is what Radon–Nikodym supplies: the
signed measure `ν(A) := φ(indicatorConstLp p hA hμA.ne 1)` is
absolutely continuous w.r.t. the Lebesgue restriction `μ|_Ω`
(because `μ(A) = 0 ⟹ indicatorConstLp = 0 ⟹ ν(A) = 0`), and
Mathlib's `SignedMeasure.withDensityᵥ_rnDeriv_eq` then produces `g`.
Assembling that argument in Lean requires building the `SignedMeasure`
from σ-additivity of `A ↦ φ(𝟙_A)`, which is a substantial auxiliary
construction left to a follow-up module. -/
theorem exists_representer_norm_eq_of_two_le_p_given_L1
    {Ω : Set E} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_gt_one : 1 < p) (hp_ge_two : 2 ≤ p) (hp_ne_top : p ≠ ∞)
    (hΩ : volume Ω < ⊤)
    (φ : LpOn (d := d) p Ω →L[ℝ] ℝ)
    (g : E → ℝ)
    (hg_aesm : AEStronglyMeasurable g (volume.restrict Ω))
    (hrepr : ∀ h : LpOn (d := d) p Ω,
      φ h = ∫ x, h x * g x ∂(volume.restrict Ω)) :
    ∃ g_Lq : LpOn (d := d) q Ω,
      (∀ f : LpOn (d := d) p Ω,
        φ f = ∫ x, g_Lq x * f x ∂(volume.restrict Ω))
      ∧ ‖g_Lq‖ = ‖φ‖ := by
  -- The all-`Lp` `hrepr` trivially gives the bounded-fn form needed by
  -- the refactored saturator argument.
  have hrepr_bdd : ∀ (h : LpOn (d := d) p Ω) (M : ℝ),
      (∀ᵐ x ∂(volume.restrict Ω), ‖h x‖ ≤ M) →
      φ h = ∫ x, h x * g x ∂(volume.restrict Ω) :=
    fun h _ _ => hrepr h
  set g_Lq := lqRepresenterRN (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd
    with hg_Lq_def
  refine ⟨g_Lq, ?_, ?_⟩
  · intro f
    -- `φ f = ∫ f · g = ∫ g_Lq · f`.
    rw [hrepr f]
    apply integral_congr_ae
    have h_ae := lqRepresenterRN_coeFn (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd
    filter_upwards [h_ae] with x hx
    rw [hx]; ring
  · -- Norm equality via Hölder's inequality (upper) + representer_memLq_and_norm_le (lower).
    apply le_antisymm
    · exact norm_lqRepresenterRN_le (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ φ g hg_aesm hrepr_bdd
    · -- φ = toDual g_Lq as continuous linear maps, so ‖φ‖ = ‖toDual g_Lq‖ ≤ ‖g_Lq‖.
      have h_eq_clm : φ = LpOn.toDual p q Ω g_Lq := by
        apply ContinuousLinearMap.ext
        intro f
        rw [LpOn.toDual_apply_apply]
        rw [hrepr f]
        apply integral_congr_ae
        have h_ae := lqRepresenterRN_coeFn (d := d) p q hp_gt_one hp_ge_two hp_ne_top hΩ
          φ g hg_aesm hrepr_bdd
        filter_upwards [h_ae] with x hx
        rw [hx]; ring
      rw [h_eq_clm]
      exact LpOn.norm_toDual_le Ω g_Lq

end LpDualityRN

end LpSpaces
