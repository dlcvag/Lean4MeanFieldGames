/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Weak Lower Semicontinuity of Integral Functionals with a Convex Carathéodory Integrand

For a finite-dimensional real normed space `E` and a Carathéodory integrand
`f : α → E → ℝ` (measurable in `x`, continuous and convex in `v`), the functional
`u ↦ ∫ f(x, u(x)) dμ(x)` is sequentially weakly lower semicontinuous on `Lp E p μ`,
`1 ≤ p ≤ ∞`.  The proof is the Mazur route: the sublevel sets of the functional are convex
(because each `f x` is convex) and strongly closed (Fatou's lemma along an almost everywhere
convergent subsequence, because each `f x` is continuous), hence weakly closed by Hahn–Banach.

Sources: Evans, *Partial Differential Equations*, 2nd ed., §8.2.2, Theorem 1; Buttazzo,
Giaquinta and Hildebrandt, *One-dimensional Variational Problems*, Chapter 3; Dacorogna,
*Direct Methods in the Calculus of Variations*, Chapter 3; Ioffe (1977).

## Main results

* `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto_caratheodory`: nonnegative
  integrand, lower integral.
* `AnalysisBase.Convex.integral_le_liminf_of_weakly_tendsto_caratheodory`: integrand bounded
  below by an integrable function, Bochner integral.
* `AnalysisBase.Convex.integral_le_liminf_of_weakly_tendsto_curve`: integrand `L (y s) (ω s)`
  with a fixed continuous curve `y`, on an interval.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AnalysisBase.Convex

section Nonneg

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {f : α → E → ℝ}

/-- Helper: for a Carathéodory integrand and `v : Lp E p μ`, the function
`x ↦ f x (v x)` is almost everywhere measurable. -/
private theorem aemeasurable_comp_lp (hmeas : ∀ v, Measurable fun x => f x v)
    (hcont : ∀ x, Continuous (f x)) {p : ℝ≥0∞} (v : Lp E p μ) :
    AEMeasurable (fun x => f x (v x)) μ := by
  have hu : Measurable (Function.uncurry fun (v : E) (x : α) => f x v) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (v : E) (x : α) => f x v) hcont hmeas
  have hv := Lp.aestronglyMeasurable v
  refine ⟨fun x => f x (hv.mk v x), ?_, ?_⟩
  · exact hu.comp (hv.stronglyMeasurable_mk.measurable.prodMk measurable_id)
  · filter_upwards [hv.ae_eq_mk] with x hx
    rw [hx]

private theorem aemeasurable_ofReal_comp_lp (hmeas : ∀ v, Measurable fun x => f x v)
    (hcont : ∀ x, Continuous (f x)) {p : ℝ≥0∞} (v : Lp E p μ) :
    AEMeasurable (fun x => ENNReal.ofReal (f x (v x))) μ :=
  (aemeasurable_comp_lp hmeas hcont v).ennreal_ofReal

/-- Helper: sublevel sets of the Carathéodory integral functional are convex. -/
private theorem convex_sublevel_lintegral_caratheodory
    (hmeas : ∀ v, Measurable fun x => f x v) (hcont : ∀ x, Continuous (f x))
    (hconv : ∀ x, ConvexOn ℝ Set.univ (f x)) (hf0 : ∀ x v, 0 ≤ f x v)
    {p : ℝ≥0∞} (c : ℝ≥0∞) :
    Convex ℝ {v : Lp E p μ | (∫⁻ x, ENNReal.ofReal (f x (v x)) ∂μ) ≤ c} := by
  intro v hv w hw a b ha hb hab
  simp only [mem_ofPred_eq] at hv hw ⊢
  have h_ae_comb : ∀ᵐ x ∂μ, (a • v + b • w : Lp E p μ) x = a • v x + b • w x :=
    (Lp.coeFn_add (a • v) (b • w)).trans
      (EventuallyEq.add (Lp.coeFn_smul a v) (Lp.coeFn_smul b w))
  have h_ae_le : ∀ᵐ x ∂μ,
      ENNReal.ofReal (f x ((a • v + b • w : Lp E p μ) x)) ≤
        ENNReal.ofReal a * ENNReal.ofReal (f x (v x)) +
          ENNReal.ofReal b * ENNReal.ofReal (f x (w x)) := by
    filter_upwards [h_ae_comb] with x hx_comb
    rw [hx_comb]
    have hf_conv : f x (a • v x + b • w x) ≤ a * f x (v x) + b * f x (w x) := by
      simpa [smul_eq_mul] using (hconv x).2 trivial trivial ha hb hab
    have ha_term : 0 ≤ a * f x (v x) := mul_nonneg ha (hf0 x _)
    have hb_term : 0 ≤ b * f x (w x) := mul_nonneg hb (hf0 x _)
    calc
      ENNReal.ofReal (f x (a • v x + b • w x)) ≤
          ENNReal.ofReal (a * f x (v x) + b * f x (w x)) :=
        ENNReal.ofReal_le_ofReal hf_conv
      _ = ENNReal.ofReal (a * f x (v x)) + ENNReal.ofReal (b * f x (w x)) :=
        ENNReal.ofReal_add ha_term hb_term
      _ = ENNReal.ofReal a * ENNReal.ofReal (f x (v x)) +
            ENNReal.ofReal b * ENNReal.ofReal (f x (w x)) := by
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have h_meas_v := aemeasurable_ofReal_comp_lp hmeas hcont v
  have h_meas_w := aemeasurable_ofReal_comp_lp hmeas hcont w
  calc
    (∫⁻ x, ENNReal.ofReal (f x ((a • v + b • w : Lp E p μ) x)) ∂μ) ≤
        ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (f x (v x)) +
          ENNReal.ofReal b * ENNReal.ofReal (f x (w x))) ∂μ :=
      lintegral_mono_ae h_ae_le
    _ = (∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (f x (v x)) ∂μ) +
          ∫⁻ x, ENNReal.ofReal b * ENNReal.ofReal (f x (w x)) ∂μ :=
      lintegral_add_left' (h_meas_v.const_mul _) _
    _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (f x (v x)) ∂μ) +
          ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (f x (w x)) ∂μ := by
      rw [lintegral_const_mul'' _ h_meas_v, lintegral_const_mul'' _ h_meas_w]
    _ ≤ ENNReal.ofReal a * c + ENNReal.ofReal b * c := by gcongr
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * c := (add_mul _ _ _).symm
    _ = ENNReal.ofReal (a + b) * c := by rw [← ENNReal.ofReal_add ha hb]
    _ = c := by rw [hab, ENNReal.ofReal_one, one_mul]

/-- Helper: sublevel sets of the Carathéodory integral functional are norm-closed. -/
private theorem isClosed_sublevel_lintegral_caratheodory
    (hmeas : ∀ v, Measurable fun x => f x v) (hcont : ∀ x, Continuous (f x))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ≥0∞) :
    IsClosed {v : Lp E p μ | (∫⁻ x, ENNReal.ofReal (f x (v x)) ∂μ) ≤ c} := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨v, hv_mem, hv_tendsto⟩ := mem_closure_iff_seq_limit.mp hw
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_tendsto).exists_seq_tendsto_ae
  have h_ae_eq : ∀ᵐ x ∂μ,
      ENNReal.ofReal (f x (w x)) =
        liminf (fun k => ENNReal.ofReal (f x (v (ns k) x))) atTop := by
    filter_upwards [hns_ae] with x hx
    have h_cont_x : Continuous (fun z : E => ENNReal.ofReal (f x z)) :=
      ENNReal.continuous_ofReal.comp (hcont x)
    exact (h_cont_x.tendsto (w x) |>.comp hx).liminf_eq.symm
  simp only [mem_ofPred_eq] at hv_mem ⊢
  calc
    (∫⁻ x, ENNReal.ofReal (f x (w x)) ∂μ) =
        ∫⁻ x, liminf (fun k => ENNReal.ofReal (f x (v (ns k) x))) atTop ∂μ :=
      lintegral_congr_ae h_ae_eq
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (f x (v (ns k) x)) ∂μ) atTop :=
      lintegral_liminf_le' fun k => aemeasurable_ofReal_comp_lp hmeas hcont (v (ns k))
    _ ≤ c :=
      liminf_le_of_frequently_le'
        (Eventually.of_forall fun k => hv_mem (ns k)).frequently

/-- **Weak lower semicontinuity of convex Carathéodory integrals (lower integral).**
If `f x` is convex and continuous, `f · v` is measurable and `f ≥ 0`, then
`u ↦ ∫⁻ ofReal (f x (u x))` is sequentially weakly lower semicontinuous on `Lp E p μ`. -/
theorem lintegral_le_liminf_of_weakly_tendsto_caratheodory
    (hmeas : ∀ v, Measurable fun x => f x v) (hcont : ∀ x, Continuous (f x))
    (hconv : ∀ x, ConvexOn ℝ Set.univ (f x)) (hf0 : ∀ x v, 0 ≤ f x v)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → Lp E p μ} {u₀ : Lp E p μ}
    (hweak : ∀ g : StrongDual ℝ (Lp E p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀))) :
    ∫⁻ x, ENNReal.ofReal (f x (u₀ x)) ∂μ ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (f x (u n x)) ∂μ) atTop := by
  let Φ : Lp E p μ → ℝ≥0∞ := fun v => ∫⁻ x, ENNReal.ofReal (f x (v x)) ∂μ
  change Φ u₀ ≤ liminf (fun n => Φ (u n)) atTop
  by_contra! h_lt
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between h_lt
  let S : Set (Lp E p μ) := {v : Lp E p μ | Φ v ≤ c}
  have hS_conv : Convex ℝ S := convex_sublevel_lintegral_caratheodory hmeas hcont hconv hf0 c
  have hS_closed : IsClosed S := isClosed_sublevel_lintegral_caratheodory hmeas hcont c
  have hu₀_not_mem : u₀ ∉ S := by
    simp only [S, mem_ofPred_eq, not_le]
    exact hc_lt
  obtain ⟨g, s, hg_below, hg_above⟩ :=
    geometric_hahn_banach_closed_point hS_conv hS_closed hu₀_not_mem
  have h_ev_gt : ∀ᶠ n in atTop, s < g (u n) :=
    (hweak g).eventually (eventually_gt_nhds hg_above)
  have h_ev_le : ∀ᶠ n in atTop, c ≤ Φ (u n) := by
    filter_upwards [h_ev_gt] with n hn
    by_contra! h_le
    exact (hg_below (u n) h_le.le).not_gt hn
  have hc_le : c ≤ liminf (fun n => Φ (u n)) atTop :=
    le_liminf_of_le (by isBoundedDefault) h_ev_le
  exact hc_gt.not_ge hc_le

end Nonneg

section Bochner

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {f : α → E → ℝ}

/-- Helper: passing from the `ENNReal` liminf of nonnegative reals to the real liminf. -/
private theorem le_liminf_of_ofReal_le_liminf {A : ℕ → ℝ} {A₀ : ℝ} (hA : ∀ n, 0 ≤ A n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop A)
    (h : ENNReal.ofReal A₀ ≤ liminf (fun n => ENNReal.ofReal (A n)) atTop) :
    A₀ ≤ liminf A atTop := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop A := hbdd.isCoboundedUnder_flip
  have h0 : 0 ≤ liminf A atTop := le_liminf_of_le hcob (Eventually.of_forall hA)
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hfreq : ∃ᶠ n in atTop, A n < c := frequently_lt_of_liminf_lt hcob hc1
  have hle : liminf (fun n => ENNReal.ofReal (A n)) atTop ≤ ENNReal.ofReal c :=
    liminf_le_of_frequently_le'
      (hfreq.mono fun n hn => ENNReal.ofReal_le_ofReal hn.le)
  have hA₀ : 0 < A₀ := h0.trans_lt hlt
  have := h.trans hle
  rw [ENNReal.ofReal_le_ofReal_iff (h0.trans hc1.le)] at this
  linarith

/-- **Weak lower semicontinuity of convex Carathéodory integrals (Bochner integral).**
The integrand is bounded below by `-a` with `a` integrable; the integrals are assumed to exist,
since the Bochner integral of a non-integrable function is `0`; the integrals along the sequence
are assumed bounded above, since `liminf` of an unbounded real sequence is `0` in `ℝ`. -/
theorem integral_le_liminf_of_weakly_tendsto_caratheodory
    (hmeas : ∀ v, Measurable fun x => f x v) (hcont : ∀ x, Continuous (f x))
    (hconv : ∀ x, ConvexOn ℝ Set.univ (f x))
    {a : α → ℝ} (ha : Integrable a μ) (hfa : ∀ᵐ x ∂μ, ∀ v, -a x ≤ f x v)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → Lp E p μ} {u₀ : Lp E p μ}
    (hweak : ∀ g : StrongDual ℝ (Lp E p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀)))
    (hint : ∀ n, Integrable (fun x => f x (u n x)) μ)
    (hint₀ : Integrable (fun x => f x (u₀ x)) μ)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n => ∫ x, f x (u n x) ∂μ)) :
    ∫ x, f x (u₀ x) ∂μ ≤ liminf (fun n => ∫ x, f x (u n x) ∂μ) atTop := by
  -- a measurable representative of `a` and a measurable null set outside which all is good
  have ha_m := ha.aestronglyMeasurable
  set a' : α → ℝ := ha_m.mk a with ha'
  have ha'_meas : Measurable a' := ha_m.stronglyMeasurable_mk.measurable
  have hgood : ∀ᵐ x ∂μ, a x = a' x ∧ ∀ v, -a x ≤ f x v := by
    filter_upwards [ha_m.ae_eq_mk, hfa] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hgood)
  -- the nonnegative integrand
  classical
  set g : α → E → ℝ := fun x v => if x ∈ N then 0 else f x v + a' x with hg
  have hg_meas : ∀ v, Measurable fun x => g x v := fun v =>
    Measurable.ite hN_meas measurable_const ((hmeas v).add ha'_meas)
  have hg_cont : ∀ x, Continuous (g x) := by
    intro x
    by_cases hx : x ∈ N
    · simp only [hg, hx, ite_true]; exact continuous_const
    · simp only [hg, hx, ite_false]; exact (hcont x).add continuous_const
  have hg_conv : ∀ x, ConvexOn ℝ Set.univ (g x) := by
    intro x
    by_cases hx : x ∈ N
    · simp only [hg, hx, ite_true]; exact convexOn_const 0 convex_univ
    · simp only [hg, hx, ite_false]; exact (hconv x).add (convexOn_const (a' x) convex_univ)
  have hg0 : ∀ x v, 0 ≤ g x v := by
    intro x v
    by_cases hx : x ∈ N
    · simp [hg, hx]
    · have hx' : ¬ ¬ (a x = a' x ∧ ∀ v, -a x ≤ f x v) := fun h => hx (hN_sub h)
      push Not at hx'
      simp only [hg, hx, ite_false]
      have := hx'.2 v
      rw [hx'.1] at this
      linarith
  have hmain := lintegral_le_liminf_of_weakly_tendsto_caratheodory hg_meas hg_cont hg_conv hg0 hweak
  -- identify the lower integrals
  have hident : ∀ (v : Lp E p μ), Integrable (fun x => f x (v x)) μ →
      ∫⁻ x, ENNReal.ofReal (g x (v x)) ∂μ =
        ENNReal.ofReal ((∫ x, f x (v x) ∂μ) + ∫ x, a x ∂μ) := by
    intro v hv
    have hae : ∀ᵐ x ∂μ, x ∉ N := by
      rw [ae_iff]; simpa using hN_null
    have hint_sum : Integrable (fun x => f x (v x) + a x) μ := hv.add ha
    have hnn : 0 ≤ᵐ[μ] fun x => f x (v x) + a x := by
      filter_upwards [hgood] with x hx
      have := hx.2 (v x)
      simp only [Pi.zero_apply]
      linarith
    rw [← integral_add hv ha, ofReal_integral_eq_lintegral_ofReal hint_sum hnn]
    refine lintegral_congr_ae ?_
    filter_upwards [hae, hgood] with x hx1 hx2
    simp only [hg, hx1, ite_false]
    rw [← hx2.1]
  have hAn : ∀ n, 0 ≤ (∫ x, f x (u n x) ∂μ) + ∫ x, a x ∂μ := by
    intro n
    rw [← integral_add (hint n) ha]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hgood] with x hx
    have := hx.2 (u n x)
    simp only [Pi.zero_apply]
    linarith
  have hbdd' : IsBoundedUnder (· ≤ ·) atTop
      (fun n => (∫ x, f x (u n x) ∂μ) + ∫ x, a x ∂μ) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B + ∫ x, a x ∂μ, ?_⟩
    rw [eventually_map] at hB ⊢
    filter_upwards [hB] with n hn
    linarith
  have h2 := le_liminf_of_ofReal_le_liminf hAn hbdd' (by
    have e0 := hident u₀ hint₀
    have en : ∀ n, ∫⁻ x, ENNReal.ofReal (g x (u n x)) ∂μ =
        ENNReal.ofReal ((∫ x, f x (u n x) ∂μ) + ∫ x, a x ∂μ) :=
      fun n => hident (u n) (hint n)
    rw [e0] at hmain
    simpa only [en] using hmain)
  have hbelow : IsBoundedUnder (· ≥ ·) atTop (fun n => ∫ x, f x (u n x) ∂μ) := by
    refine ⟨-∫ x, a x ∂μ, eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
    have := hAn n
    simp only [ge_iff_le]
    linarith
  have h3 := liminf_add_const atTop (fun n => ∫ x, f x (u n x) ∂μ) (∫ x, a x ∂μ)
    hbdd.isCoboundedUnder_flip hbelow
  rw [h3] at h2
  linarith

end Bochner

section Curve

/-- **Weak lower semicontinuity along a fixed continuous curve.** For `L` jointly continuous,
convex in the second variable and bounded below by `-b`, and `y` continuous on `[t, T]`, weak
convergence `ω n ⇀ ω₀` in `L^p(t, T; E)` gives
`∫_t^T L (y s) (ω₀ s) ds ≤ liminf ∫_t^T L (y s) (ω n s) ds`, provided the integrals exist and
the integrals along the sequence are bounded above. -/
theorem integral_le_liminf_of_weakly_tendsto_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {t T : ℝ} {L : E → E → ℝ}
    (hL : Continuous (Function.uncurry L)) (hconv : ∀ z, ConvexOn ℝ Set.univ (L z))
    {b : ℝ} (hb : ∀ z v, -b ≤ L z v) {y : ℝ → E} (hy : ContinuousOn y (Icc t T))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : ℕ → Lp E p (volume.restrict (Ioc t T))}
    {ω₀ : Lp E p (volume.restrict (Ioc t T))}
    (hweak : ∀ g : StrongDual ℝ (Lp E p (volume.restrict (Ioc t T))),
      Tendsto (fun n => g (ω n)) atTop (𝓝 (g ω₀)))
    (hint : ∀ n, IntegrableOn (fun s => L (y s) (ω n s)) (Ioc t T))
    (hint₀ : IntegrableOn (fun s => L (y s) (ω₀ s)) (Ioc t T))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n => ∫ s in Ioc t T, L (y s) (ω n s))) :
    ∫ s in Ioc t T, L (y s) (ω₀ s) ≤
      liminf (fun n => ∫ s in Ioc t T, L (y s) (ω n s)) atTop := by
  by_cases hTt : t ≤ T
  swap
  · have : Ioc t T = ∅ := Ioc_eq_empty (not_lt.mpr (not_le.mp hTt).le)
    simp [this]
  -- extend `y` continuously to `ℝ`
  set y' : ℝ → E := Set.IccExtend hTt (fun x : Icc t T => y x) with hy'
  have hy'_cont : Continuous y' :=
    (continuousOn_iff_continuous_domRestrict.mp hy).Icc_extend'
  have hy_eq : ∀ᵐ s ∂(volume.restrict (Ioc t T)), y' s = y s := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
    exact IccExtend_of_mem hTt (fun x : Icc t T => y x) ⟨hs.1.le, hs.2⟩
  have hcongr : ∀ (v : ℝ → E), (fun s => L (y' s) (v s)) =ᵐ[volume.restrict (Ioc t T)]
      fun s => L (y s) (v s) := fun v => by
    filter_upwards [hy_eq] with s hs
    rw [hs]
  have hint' : ∀ n, Integrable (fun s => L (y' s) (ω n s)) (volume.restrict (Ioc t T)) :=
    fun n => (hint n).congr (hcongr _).symm
  have hint₀' : Integrable (fun s => L (y' s) (ω₀ s)) (volume.restrict (Ioc t T)) :=
    hint₀.congr (hcongr _).symm
  have hI : ∀ v : ℝ → E, ∫ s in Ioc t T, L (y' s) (v s) = ∫ s in Ioc t T, L (y s) (v s) :=
    fun v => integral_congr_ae (hcongr v)
  have hmain := integral_le_liminf_of_weakly_tendsto_caratheodory
    (μ := volume.restrict (Ioc t T)) (f := fun s v => L (y' s) v)
    (fun v => (hL.comp (hy'_cont.prodMk continuous_const)).measurable)
    (fun s => hL.comp (continuous_const.prodMk continuous_id))
    (fun s => hconv (y' s)) (a := fun _ => b) (integrable_const b)
    (Eventually.of_forall fun s v => hb _ _) hweak hint' hint₀'
    (by simpa only [hI] using hbdd)
  simpa only [hI] using hmain

end Curve

end AnalysisBase.Convex
