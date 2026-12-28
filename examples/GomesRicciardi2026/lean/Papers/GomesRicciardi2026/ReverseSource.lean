/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ReverseDefs

/-!
# `reverse`, steps S1–S3: `(u, f(m)) ∈ 𝒦` (paper 2178)

Record: `docs/proposals/GR-REVERSE.md`. From a weak solution `(u,m)` of
Definition `defmfg`:

* `source_bound`, `source_aestronglyMeasurable`, `source_memLp`: the source `α = f(t,x,m)` is in
  `L^{q'}` (growth of `f`, with the vacuum value `f(t,x,0)` bounded by `C`);
* `grad_memLp`: `∇u ∈ L^r` componentwise, from item 4 (`(1+m)|∇u|^r ∈ L¹`);
* `weakData`, `weakData_isAdmissible`: the datum `(u, f(m))` with the witnesses of the weak solution
  is in the relaxed class `𝒦`. Fields used: `value_bv`, `density_lq`, `density_nonneg`,
  `weighted_gradient`, `hj_sub`, `terminal_trace`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

section Source

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
include hp

/-- `|f(t,x,s)| ≤ C (s^{q-1} + 1)` for `s ≥ 0` (growth of `f`; at `s = 0` the bound
`|f(t,x,0)| ≤ C` is the right limit). -/
theorem source_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {x : Point N} (hx : x ∈ boxOpen a b)
    {s : ℝ} (hs : 0 ≤ s) : |f t x s| ≤ C * (s ^ (q - 1) + 1) := by
  have hq := hp.q_gt
  have hC := hp.C_pos
  have h0 : 0 ≤ s ^ (q - 1) := Real.rpow_nonneg hs _
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    have := f_zero_abs_le hp ht hx
    rw [Real.zero_rpow (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := hp.f_growth t ht x hx s h
    have h3 : 0 ≤ C⁻¹ * s ^ (q - 1) := mul_nonneg (inv_nonneg.mpr hC.le) h0
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hC.le h0]

/-- `z ↦ f(t,x,m(z))` is a.e. strongly measurable on the cylinder for `m ≥ 0` a.e. strongly
measurable (`f` is continuous on `m > 0` and the vacuum value is a.e. measurable). -/
theorem source_aestronglyMeasurable {m : SpaceTime N → ℝ}
    (hm : AEStronglyMeasurable m (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) :
    AEStronglyMeasurable (fun z : SpaceTime N => f z.1 z.2 (m z)) (cylMeasure a b T) := by
  classical
  set S : Set (ℝ × Point N × ℝ) := Icc 0 T ×ˢ boxOpen a b ×ˢ Ioi 0 with hS
  have hSm : MeasurableSet S :=
    measurableSet_Icc.prod ((measurableSet_boxOpen a b).prod measurableSet_Ioi)
  have hFc : Measurable (S.piecewise (fun w : ℝ × Point N × ℝ => f w.1 w.2.1 w.2.2)
      (fun _ => 0)) := hp.f_continuous.measurable_piecewise continuousOn_const hSm
  set m' : SpaceTime N → ℝ := hm.mk m with hm'
  have hm'm : Measurable m' := hm.stronglyMeasurable_mk.measurable
  have h1 : Measurable (fun z : SpaceTime N =>
      S.piecewise (fun w : ℝ × Point N × ℝ => f w.1 w.2.1 w.2.2) (fun _ => 0)
        (z.1, z.2, m' z)) :=
    hFc.comp (measurable_fst.prodMk (measurable_snd.prodMk hm'm))
  have hf0 := f_zero_aemeasurable (a := a) (b := b) (T := T) hp
  have h2 : Measurable (fun z : SpaceTime N => if 0 < m' z then
      S.piecewise (fun w : ℝ × Point N × ℝ => f w.1 w.2.1 w.2.2) (fun _ => 0) (z.1, z.2, m' z)
      else hf0.mk _ z) :=
    Measurable.ite (measurableSet_lt measurable_const hm'm) h1 hf0.measurable_mk
  refine h2.aestronglyMeasurable.congr ?_
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  filter_upwards [hm.ae_eq_mk, hcyl, hm0, hf0.ae_eq_mk] with z hz1 hz2 hz3 hz4
  rw [← hm'] at hz1
  by_cases hpos : 0 < m' z
  · have hmem : (z.1, z.2, m' z) ∈ S := ⟨Ioo_subset_Icc_self hz2.1, hz2.2, hpos⟩
    simp [hpos, Set.piecewise, hmem, hz1]
  · have : m z = 0 := le_antisymm (by rw [hz1]; exact not_lt.mp hpos) hz3
    simp [hpos, this, ← hz4]

/-- **The source `α = f(t,x,m)` is in `L^{q'}`** (2178; growth of `f`, 819–825). -/
theorem source_memLp {m : SpaceTime N → ℝ} (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) :
    MemLp (fun z : SpaceTime N => f z.1 z.2 (m z)) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T) := by
  have hq := hp.q_gt
  have hC := hp.C_pos
  have hq' := one_lt_conjExp hq
  have hq'pos : 0 < conjExp q := by linarith
  have hmeas := source_aestronglyMeasurable hp hmq.aestronglyMeasurable hm0
  refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hq'pos).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq'pos.le]
  have hmqi : Integrable (fun z => m z ^ q) (cylMeasure a b T) := by
    have := hmq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    refine this.congr ?_
    filter_upwards [hm0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  refine ((hmqi.add (integrable_const 1)).const_mul (C ^ conjExp q * 2 ^ conjExp q)).mono'
    (hmeas.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hm0, hcyl] with z hz hzc
  have hb := source_bound hp (Ioo_subset_Icc_self hzc.1) hzc.2 hz
  set y : ℝ := m z ^ (q - 1) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hz _
  have hyq : y ^ conjExp q = m z ^ q := by
    rw [hy, ← Real.rpow_mul hz]
    congr 1
    unfold conjExp
    have : q - 1 ≠ 0 := by linarith
    field_simp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
  calc |f z.1 z.2 (m z)| ^ conjExp q ≤ (C * (y + 1)) ^ conjExp q :=
        Real.rpow_le_rpow (abs_nonneg _) hb hq'pos.le
    _ = C ^ conjExp q * (1 + y) ^ conjExp q := by
        rw [Real.mul_rpow hC.le (by linarith), add_comm y 1]
    _ ≤ C ^ conjExp q * (2 ^ conjExp q * (1 + y ^ conjExp q)) :=
        mul_le_mul_of_nonneg_left (one_add_rpow_le hy0 hq'pos.le)
          (Real.rpow_nonneg hC.le _)
    _ = C ^ conjExp q * 2 ^ conjExp q * (m z ^ q + 1) := by rw [hyq]; ring

end Source

section Weak

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)
  {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
include hp

/-- **`∇u ∈ L^r`** (2178), componentwise: from item 4, `(1+m)|∇u|^r ∈ L¹`, and `m ≥ 0`. -/
theorem grad_memLp (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) (i : Fin N) :
    MemLp (fun z => g z i) (ENNReal.ofReal r) (cylMeasure a b T) := by
  have hr := hp.r_gt
  have hrpos : 0 < r := by linarith
  have hgi := (hw.value_bv.integrable_g i).aestronglyMeasurable
  refine (integrable_norm_rpow_iff hgi (ENNReal.ofReal_pos.mpr hrpos).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hrpos.le]
  refine hw.weighted_gradient.mono' (hgi.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hw.density_nonneg] with z hz
  have h1 : ‖g z i‖ ≤ vnorm (g z) := (norm_le_pi_norm (g z) i).trans (norm_le_vnorm _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖g z i‖ ^ r ≤ vnorm (g z) ^ r := Real.rpow_le_rpow (norm_nonneg _) h1 hrpos.le
    _ ≤ (1 + m z) * vnorm (g z) ^ r := by
        have := Real.rpow_nonneg (vnorm_nonneg (g z)) r
        nlinarith

/-- The relaxed datum `(u, f(t,x,m))` with the BV witnesses of the weak solution. -/
def weakData (f : ℝ → Point N → ℝ → ℝ) (u m : SpaceTime N → ℝ) (g : SpaceTime N → Point N)
    (τ : SignedMeasure (SpaceTime N)) (u0 uEnd : Point N → ℝ) (uLat : SpaceTime N → ℝ) :
    RelaxedData N :=
  ⟨u, fun z => f z.1 z.2 (m z), g, τ, u0, uEnd, uLat⟩

/-- **`(u, α) ∈ 𝒦`** (2178), `α = f(t,x,m)`. Fields used: `value_bv`, `density_lq`,
`density_nonneg`, `weighted_gradient`, `hj_sub`, `terminal_trace`. -/
theorem weakData_isAdmissible
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    (weakData f u m g τ u0 uEnd uLat).IsAdmissible a b T H uT q r where
  bv := hw.value_bv
  alpha_mem := source_memLp hp hw.density_lq hw.density_nonneg
  grad_mem := grad_memLp hp hw
  hj := fun φ hφ => ⟨(hw.hj_sub φ hφ).1, (hw.hj_sub φ hφ).2.2⟩
  terminal := by
    filter_upwards [hw.terminal_trace] with x hx
    change uEnd x ≤ uT x
    rw [hx]

end Weak

end GomesRicciardiChallenge
end
