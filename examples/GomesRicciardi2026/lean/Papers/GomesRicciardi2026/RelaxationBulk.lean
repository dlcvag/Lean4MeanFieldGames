/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedSmooth
import Papers.GomesRicciardi2026.DualityUnique

/-!
# The bulk term of `thm:duality` (packet P8, paper 1750–1757, `eq:primaF`)

Record: `docs/proposals/GR-RELAXATION.md`. No definition is new.

The paper concludes `limsup ∫ F*(α^ε) ≤ ∫ F*(α)` from the upper bound of `F*` and "Fatou's lemma
applied to `{-F*(t,x,α^ε)}`" (`gap:integral-continuity`). Fatou's lemma for `-F*(α^ε)` needs an
integrable lower bound, which the sequence does not have (`F*` is only bounded above by
`K(|s|^{q'}+1)`), so the printed step is not a proof. Here the step is replaced by the continuity
of the Nemytskii operator `α ↦ F*(·,·,α)` from `L^{q'}` to `L¹`, with a quantitative estimate.

* `convex_mono_diff_le`: for `φ` convex, nondecreasing, `0 ≤ φ s ≤ K((s⁺)^p + 1)`, and `c ≤ a`:
  `φ a - φ c ≤ K(2^p+1)(1+|a|)^{p-1}(a-c)` (the chord slope on `[a, a+1+|a|]`);
* `Fstar_diff_le`: the same for `F*(t,x,·)`, uniformly in `(t,x) ∈ [0,T] × Ω`;
* `integrable_Fstar_comp`: `F*(·,·,h)` is integrable on the cylinder for `h ∈ L^{q'}`;
* `tendsto_integral_Fstar`: `S_n → α` in `L^{q'}` implies `∫ F*(S_n) → ∫ F*(α)`. The limit is an
  equality, not only a `limsup`, and no sign condition on `α` is needed (the paper's reduction
  to `α ≥ 0` is not used).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Pure

/-- A convex, nondecreasing function with `p`-growth increases at most like `(1+|a|)^{p-1}`:
the chord slope on `[a, a+h]`, `h = 1+|a|`, bounds the chord slope on `[c, a]`. -/
theorem convex_mono_diff_le {φ : ℝ → ℝ} (hconv : ConvexOn ℝ univ φ) (hnn : ∀ s, 0 ≤ φ s)
    {K p : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) (hg : ∀ s, φ s ≤ K * ((max s 0) ^ p + 1)) {c a : ℝ}
    (hca : c ≤ a) :
    φ a - φ c ≤ K * (2 ^ p + 1) * (1 + |a|) ^ (p - 1) * (a - c) := by
  rcases hca.eq_or_lt with h | h
  · subst h
    simp
  set h1 : ℝ := 1 + |a| with hh1
  have hh1pos : 1 ≤ h1 := by have := abs_nonneg a; linarith
  have hslope := hconv.slope_mono_adjacent (mem_univ c) (mem_univ (a + h1)) h
    (by linarith : a < a + h1)
  have e : a + h1 - a = h1 := by ring
  rw [e] at hslope
  have hb : φ (a + h1) ≤ K * (2 ^ p + 1) * h1 ^ p := by
    have h2 : max (a + h1) 0 ≤ 2 * h1 :=
      max_le (by have := le_abs_self a; linarith) (by linarith)
    have h3 : (max (a + h1) 0) ^ p ≤ (2 * h1) ^ p :=
      Real.rpow_le_rpow (le_max_right _ _) h2 (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h3
    have h4 : 1 ≤ h1 ^ p := Real.one_le_rpow hh1pos (by linarith)
    have h5 : (max (a + h1) 0) ^ p + 1 ≤ (2 ^ p + 1) * h1 ^ p := by nlinarith [h3, h4]
    calc φ (a + h1) ≤ K * ((max (a + h1) 0) ^ p + 1) := hg _
      _ ≤ K * ((2 ^ p + 1) * h1 ^ p) := mul_le_mul_of_nonneg_left h5 hK
      _ = K * (2 ^ p + 1) * h1 ^ p := by ring
  have h6 : (φ (a + h1) - φ a) / h1 ≤ K * (2 ^ p + 1) * h1 ^ (p - 1) := by
    have hne : h1 ≠ 0 := (by linarith : (0 : ℝ) < h1).ne'
    rw [div_le_iff₀ (by linarith), Real.rpow_sub_one hne]
    have := hnn a
    calc φ (a + h1) - φ a ≤ K * (2 ^ p + 1) * h1 ^ p := by linarith
      _ = K * (2 ^ p + 1) * (h1 ^ p / h1) * h1 := by field_simp
  have h7 : (φ a - φ c) / (a - c) ≤ K * (2 ^ p + 1) * h1 ^ (p - 1) := hslope.trans h6
  rw [div_le_iff₀ (sub_pos.2 h)] at h7
  exact h7

end Pure

section Bulk

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- **The Lipschitz-type estimate for `F*`**, uniform in `(t,x) ∈ [0,T] × Ω`:
`|F*(s) - F*(s')| ≤ K((1+|s|)^{q'-1} + (1+|s'|)^{q'-1})|s - s'|`. -/
theorem Fstar_diff_le (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ boxOpen a b, ∀ s s' : ℝ,
      |Fstar f t x s - Fstar f t x s'| ≤
        K * ((1 + |s|) ^ (conjExp q - 1) + (1 + |s'|) ^ (conjExp q - 1)) * |s - s'| := by
  obtain ⟨K0, hK0, hKb⟩ := Fstar_bounds hp
  have hp1 : 1 ≤ conjExp q := (one_lt_conjExp hp.q_gt).le
  refine ⟨K0 * (2 ^ conjExp q + 1), by positivity, fun t ht x hx s s' => ?_⟩
  have hnn := Fstar_nonneg hp ht hx
  have hmono := Fstar_monotone hp ht hx
  have hconv := Fstar_convexOn hp ht hx
  have hg : ∀ s, Fstar f t x s ≤ K0 * ((max s 0) ^ conjExp q + 1) :=
    fun s => (hKb t ht x hx s).2.2.2
  have hnonneg : ∀ y : ℝ, 0 ≤ (1 + |y|) ^ (conjExp q - 1) := fun y =>
    Real.rpow_nonneg (by positivity) _
  have hK : 0 ≤ K0 * (2 ^ conjExp q + 1) := by positivity
  rcases le_total s' s with h | h
  · have h1 := convex_mono_diff_le hconv hnn hp1 hK0.le hg h
    have h0 : 0 ≤ Fstar f t x s - Fstar f t x s' := sub_nonneg.2 (hmono h)
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h)]
    refine h1.trans ?_
    have := mul_nonneg (mul_nonneg hK (hnonneg s')) (sub_nonneg.2 h)
    nlinarith [this]
  · have h1 := convex_mono_diff_le hconv hnn hp1 hK0.le hg h
    have h0 : 0 ≤ Fstar f t x s' - Fstar f t x s := sub_nonneg.2 (hmono h)
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    refine h1.trans ?_
    have := mul_nonneg (mul_nonneg hK (hnonneg s)) (sub_nonneg.2 h)
    nlinarith [this]

/-- The growth `0 ≤ F*(s) ≤ K(|s|^{q'} + 1)`, uniform in `(t,x) ∈ [0,T] × Ω`. -/
theorem Fstar_abs_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ boxOpen a b, ∀ s : ℝ,
      0 ≤ Fstar f t x s ∧ Fstar f t x s ≤ K * (|s| ^ conjExp q + 1) := by
  obtain ⟨K0, hK0, hKb⟩ := Fstar_bounds hp
  refine ⟨K0, hK0, fun t ht x hx s => ⟨Fstar_nonneg hp ht hx s, ?_⟩⟩
  refine (hKb t ht x hx s).2.2.2.trans ?_
  have h1 : (max s 0) ^ conjExp q ≤ |s| ^ conjExp q :=
    Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self s) (abs_nonneg s))
      (conjExp_pos hp.q_gt).le
  exact mul_le_mul_of_nonneg_left (by linarith) hK0.le

/-- `(x+y)^P ≤ 2^P (x^P + y^P)` for nonnegative `x, y`. -/
theorem add_rpow_le_two_mul {x y P : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hP : 0 ≤ P) :
    (x + y) ^ P ≤ 2 ^ P * (x ^ P + y ^ P) := by
  have hxP : 0 ≤ x ^ P := Real.rpow_nonneg hx _
  have hyP : 0 ≤ y ^ P := Real.rpow_nonneg hy _
  have h2 : (0 : ℝ) ≤ 2 ^ P := Real.rpow_nonneg (by norm_num) _
  rcases le_total x y with h | h
  · calc (x + y) ^ P ≤ (2 * y) ^ P := Real.rpow_le_rpow (by positivity) (by linarith) hP
      _ = 2 ^ P * y ^ P := Real.mul_rpow (by norm_num) hy
      _ ≤ 2 ^ P * (x ^ P + y ^ P) := mul_le_mul_of_nonneg_left (by linarith) h2
  · calc (x + y) ^ P ≤ (2 * x) ^ P := Real.rpow_le_rpow (by positivity) (by linarith) hP
      _ = 2 ^ P * x ^ P := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ P * (x ^ P + y ^ P) := mul_le_mul_of_nonneg_left (by linarith) h2

/-- If `‖D_n‖_{L^p} → 0` then `∫ ‖D_n‖^p → 0`. -/
theorem tendsto_integral_rpow_norm_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {D : ℕ → α → ℝ} (hD : ∀ n, MemLp (D n) (ENNReal.ofReal p) μ)
    (h : Tendsto (fun n => eLpNorm (D n) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, ‖D n z‖ ^ p ∂μ) atTop (𝓝 0) := by
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have h1 : Tendsto (fun n => (eLpNorm (D n) (ENNReal.ofReal p) μ).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    exact this
  have h2 : ∀ n, (eLpNorm (D n) (ENNReal.ofReal p) μ).toReal =
      (∫ z, ‖D n z‖ ^ p ∂μ) ^ p⁻¹ := by
    intro n
    rw [(hD n).eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun z => by positivity) _),
      ENNReal.toReal_ofReal hp.le]
  have h3 := h1.rpow_const (p := p) (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at h3
  refine Tendsto.congr (fun n => ?_) h3
  rw [h2 n, Real.rpow_inv_rpow (integral_nonneg fun z => by positivity) hp.ne']

/-- `(P-1) q = P` and `P/(P-1) = q` for `P = q'`. -/
theorem conjExp_mul_identities {q : ℝ} (hq : 1 < q) :
    (conjExp q - 1) * q = conjExp q ∧ conjExp q / (conjExp q - 1) = q := by
  have h : q - 1 ≠ 0 := by linarith
  have h0 : q ≠ 0 := by linarith
  have e : conjExp q - 1 = 1 / (q - 1) := by unfold conjExp; field_simp; ring
  have hne : conjExp q - 1 ≠ 0 := by rw [e]; positivity
  constructor
  · rw [e]; unfold conjExp; field_simp
  · rw [e]; unfold conjExp; field_simp

section Integral

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- `z ↦ F*(z, h z)` is a.e. strongly measurable on the cylinder for measurable `h`. -/
theorem aestronglyMeasurable_Fstar_comp {h : SpaceTime N → ℝ}
    (hh : AEMeasurable h (cylMeasure a b T)) :
    AEStronglyMeasurable (fun z => Fstar f z.1 z.2 (h z)) (cylMeasure a b T) := by
  classical
  set D : Set (ℝ × Point N × ℝ) := Icc (0 : ℝ) T ×ˢ boxOpen a b ×ˢ (univ : Set ℝ) with hD
  have hDm : MeasurableSet D :=
    measurableSet_Icc.prod ((measurableSet_boxOpen a b).prod MeasurableSet.univ)
  have hmeas := (Fstar_continuousOn hp).measurable_piecewise (s := D)
    (f := fun w : ℝ × Point N × ℝ => Fstar (N := N) f w.1 w.2.1 w.2.2) (g := fun _ => 0)
    continuousOn_const hDm
  have hΨ : AEMeasurable (fun z : SpaceTime N => (z.1, z.2, h z)) (cylMeasure a b T) :=
    measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk hh)
  refine (hmeas.comp_aemeasurable hΨ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  have : (z.1, z.2, h z) ∈ D := ⟨Ioo_subset_Icc_self hz.1, hz.2, mem_univ _⟩
  simp [Set.piecewise, this]

/-- **`F*(·,·,h)` is integrable** on the cylinder for `h ∈ L^{q'}`. -/
theorem integrable_Fstar_comp {h : SpaceTime N → ℝ}
    (hh : MemLp h (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) :
    Integrable (fun z => Fstar f z.1 z.2 (h z)) (cylMeasure a b T) := by
  obtain ⟨K, hK, hKb⟩ := Fstar_abs_bound hp
  have hmeas := aestronglyMeasurable_Fstar_comp hp hh.aestronglyMeasurable.aemeasurable
  have hq0 := conjExp_pos hp.q_gt
  have hint : Integrable (fun z => K * (‖h z‖ ^ conjExp q + 1)) (cylMeasure a b T) := by
    have := hh.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at this
    exact (this.add (integrable_const 1)).const_mul K
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  obtain ⟨h1, h2⟩ := hKb z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2 (h z)
  rw [Real.norm_of_nonneg h1]
  simpa using h2

/-- **Continuity of the Nemytskii operator** `α ↦ F*(·,·,α)`, from `L^{q'}` to `L¹`: if
`S_n → α` in `L^{q'}` then `∫ F*(S_n) → ∫ F*(α)` (this replaces the printed use of Fatou's lemma,
`gap:integral-continuity`, 1750–1757). -/
theorem tendsto_integral_Fstar {S : ℕ → SpaceTime N → ℝ} {α : SpaceTime N → ℝ}
    (hS : ∀ n, MemLp (S n) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hα : MemLp α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hconv : Tendsto (fun n => eLpNorm (fun z => S n z - α z) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, Fstar f z.1 z.2 (S n z) ∂(cylMeasure a b T)) atTop
      (𝓝 (∫ z, Fstar f z.1 z.2 (α z) ∂(cylMeasure a b T))) := by
  classical
  set μ := cylMeasure a b T with hμ
  set P := conjExp q with hP
  have hq := hp.q_gt
  have hP1 : 1 < P := one_lt_conjExp hq
  have hP0 : 0 < P := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨hPq, hqP⟩ := conjExp_mul_identities hq
  obtain ⟨K, hK, hKb⟩ := Fstar_diff_le hp
  have hHC : Real.HolderConjugate q P := holderConjugate_conjExp hq
  set D : ℕ → SpaceTime N → ℝ := fun n z => S n z - α z with hDdef
  have hD : ∀ n, MemLp (D n) (ENNReal.ofReal P) μ := fun n => (hS n).sub hα
  have hE := tendsto_integral_rpow_norm_of_eLpNorm hP0 hD hconv
  -- the weights `Φ s = (1 + |s|)^{P-1}`
  set Φ : (SpaceTime N → ℝ) → SpaceTime N → ℝ := fun s z => (1 + |s z|) ^ (P - 1) with hΦ
  have hΦnn : ∀ s z, 0 ≤ Φ s z := fun s z => Real.rpow_nonneg (by positivity) _
  have hΦmem : ∀ s : SpaceTime N → ℝ, MemLp s (ENNReal.ofReal P) μ →
      MemLp (Φ s) (ENNReal.ofReal q) μ := by
    intro s hs
    have h1 : MemLp (fun z => 1 + ‖s z‖) (ENNReal.ofReal P) μ := (memLp_const 1).add hs.norm
    have h2 := h1.norm_rpow_div (ENNReal.ofReal (P - 1))
    rw [← ENNReal.ofReal_div_of_pos (y := P - 1) (by linarith), hqP] at h2
    have e : (fun z => ‖1 + ‖s z‖‖ ^ (ENNReal.ofReal (P - 1)).toReal) = Φ s := by
      funext z
      rw [ENNReal.toReal_ofReal (by linarith), Real.norm_of_nonneg (by positivity)]
      simp only [hΦ, Real.norm_eq_abs]
    rwa [e] at h2
  have hΦq : ∀ s : SpaceTime N → ℝ, MemLp s (ENNReal.ofReal P) μ →
      Integrable (fun z => Φ s z ^ q) μ := by
    intro s hs
    have := (hΦmem s hs).integrable_norm_rpow (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top
    exact this.congr (Eventually.of_forall fun z => by
      simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hΦnn s z)])
  have hΦint : ∀ s : SpaceTime N → ℝ, ∫ z, Φ s z ^ q ∂μ = ∫ z, (1 + |s z|) ^ P ∂μ := by
    intro s
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hΦ]
    rw [← Real.rpow_mul (by positivity), hPq]
  have hI1 : ∀ s : SpaceTime N → ℝ, MemLp s (ENNReal.ofReal P) μ →
      Integrable (fun z => (1 + |s z|) ^ P) μ := by
    intro s hs
    have h1 : MemLp (fun z => 1 + ‖s z‖) (ENNReal.ofReal P) μ := (memLp_const 1).add hs.norm
    have := h1.integrable_norm_rpow (ENNReal.ofReal_pos.2 hP0).ne' ENNReal.ofReal_ne_top
    exact this.congr (Eventually.of_forall fun z => by
      have h0 : (0 : ℝ) ≤ 1 + |s z| := by positivity
      simp only [ENNReal.toReal_ofReal hP0.le, Real.norm_eq_abs, abs_of_nonneg h0])
  have hDP : ∀ n, Integrable (fun z => ‖D n z‖ ^ P) μ := by
    intro n
    have := (hD n).integrable_norm_rpow (ENNReal.ofReal_pos.2 hP0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hP0.le] at this
  -- integrability of the products `Φ s ‖D_n‖` and the Hölder bound
  have hprod : ∀ s : SpaceTime N → ℝ, MemLp s (ENNReal.ofReal P) μ → ∀ n,
      Integrable (fun z => Φ s z * ‖D n z‖) μ := by
    intro s hs n
    refine Integrable.mono' (((hΦq s hs).div_const q).add ((hDP n).div_const P))
      ((hΦmem s hs).aestronglyMeasurable.mul (hD n).aestronglyMeasurable.norm)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hΦnn s z) (norm_nonneg _))]
    exact Real.young_inequality_of_nonneg (hΦnn s z) (norm_nonneg _) hHC
  have hholder : ∀ s : SpaceTime N → ℝ, MemLp s (ENNReal.ofReal P) μ → ∀ n,
      ∫ z, Φ s z * ‖D n z‖ ∂μ ≤
        (∫ z, (1 + |s z|) ^ P ∂μ) ^ (1 / q) * (∫ z, ‖D n z‖ ^ P ∂μ) ^ (1 / P) := by
    intro s hs n
    have := integral_mul_le_Lp_mul_Lq_of_nonneg hHC (Eventually.of_forall (hΦnn s))
      (Eventually.of_forall fun z => norm_nonneg (D n z)) (hΦmem s hs) (hD n).norm
    rwa [hΦint s] at this
  -- the bound on `∫ (1 + |S_n|)^P`
  set A : ℝ := ∫ z, (1 + |α z|) ^ P ∂μ with hA
  set E : ℕ → ℝ := fun n => ∫ z, ‖D n z‖ ^ P ∂μ with hEdef
  have hAn : ∀ n, ∫ z, (1 + |S n z|) ^ P ∂μ ≤ 2 ^ P * (A + E n) := by
    intro n
    have hint : Integrable (fun z => 2 ^ P * ((1 + |α z|) ^ P + ‖D n z‖ ^ P)) μ :=
      ((hI1 α hα).add (hDP n)).const_mul _
    have := integral_mono (hI1 (S n) (hS n)) hint (fun z => by
      have h1 : 1 + |S n z| ≤ (1 + |α z|) + ‖D n z‖ := by
        have : |S n z| ≤ |α z| + |S n z - α z| := by
          have := abs_add_le (α z) (S n z - α z)
          simpa using this
        simp only [hDdef, Real.norm_eq_abs]; linarith
      exact (Real.rpow_le_rpow (by positivity) h1 hP0.le).trans
        (add_rpow_le_two_mul (by positivity) (norm_nonneg _) hP0.le))
    rw [integral_const_mul, integral_add (hI1 α hα) (hDP n)] at this
    exact this
  -- the pointwise estimate and the integral estimate
  have hbound : ∀ n, |∫ z, Fstar f z.1 z.2 (S n z) ∂μ - ∫ z, Fstar f z.1 z.2 (α z) ∂μ| ≤
      K * ((2 ^ P * (A + E n)) ^ (1 / q) + A ^ (1 / q)) * (E n) ^ (1 / P) := by
    intro n
    have hG1 := integrable_Fstar_comp hp (hS n)
    have hG2 := integrable_Fstar_comp hp hα
    have hint : Integrable (fun z => K * (Φ (S n) z * ‖D n z‖ + Φ α z * ‖D n z‖)) μ :=
      ((hprod (S n) (hS n) n).add (hprod α hα n)).const_mul K
    rw [← integral_sub hG1 hG2]
    have h1 := norm_integral_le_of_norm_le
      (f := fun z => Fstar f z.1 z.2 (S n z) - Fstar f z.1 z.2 (α z)) hint (Eventually.mono
      (ae_restrict_mem (measurableSet_cylinder a b T)) fun z hz => by
        have := hKb z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2 (S n z) (α z)
        rw [Real.norm_eq_abs]
        refine this.trans (le_of_eq ?_)
        simp only [hΦ, hDdef, Real.norm_eq_abs]; ring)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [integral_const_mul, integral_add (hprod (S n) (hS n) n) (hprod α hα n)]
    have h2 := hholder (S n) (hS n) n
    have h3 := hholder α hα n
    have hEn : 0 ≤ E n := integral_nonneg fun z => by positivity
    have hAn0 : 0 ≤ ∫ z, (1 + |S n z|) ^ P ∂μ := integral_nonneg fun z => by positivity
    have h4 : (∫ z, (1 + |S n z|) ^ P ∂μ) ^ (1 / q) ≤ (2 ^ P * (A + E n)) ^ (1 / q) :=
      Real.rpow_le_rpow hAn0 (hAn n) (by positivity)
    have h5 : 0 ≤ (E n) ^ (1 / P) := Real.rpow_nonneg hEn _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    calc K * (∫ z, Φ (S n) z * ‖D n z‖ ∂μ + ∫ z, Φ α z * ‖D n z‖ ∂μ) ≤
        K * ((2 ^ P * (A + E n)) ^ (1 / q) * (E n) ^ (1 / P) + A ^ (1 / q) * (E n) ^ (1 / P)) :=
          mul_le_mul_of_nonneg_left (add_le_add (h2.trans h6) h3) hK.le
      _ = K * ((2 ^ P * (A + E n)) ^ (1 / q) + A ^ (1 / q)) * (E n) ^ (1 / P) := by ring
  have hB : Tendsto (fun n => K * ((2 ^ P * (A + E n)) ^ (1 / q) + A ^ (1 / q)) *
      (E n) ^ (1 / P)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun e : ℝ => K * ((2 ^ P * (A + e)) ^ (1 / q) + A ^ (1 / q)) *
        e ^ (1 / P)) 0 := by
      refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const
        (ContinuousAt.add ?_ continuousAt_const)) ?_
      · exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).rpow_const
          (Or.inr (by positivity))
      · exact Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
    have := hc.tendsto.comp hE
    have h0 : K * ((2 ^ P * (A + 0)) ^ (1 / q) + A ^ (1 / q)) * (0 : ℝ) ^ (1 / P) = 0 := by
      rw [Real.zero_rpow (one_div_pos.2 hP0).ne', mul_zero]
    rw [h0] at this
    exact this
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hbound n) hB

end Integral

end Bulk

end GomesRicciardiChallenge
end
