/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.PointwiseGradient
import Papers.GomesRicciardi2026.CouplingFacts
import Papers.GomesRicciardi2026.DualityWeak

/-!
# Fenchel defects, their equality cases and what a vanishing integral gives
(`gap:fenchel-defect`, 2063–2142, `cost_true`, `eq:lim_zero`, `drift_true`, `reverse` 2189–2217)

Record: `docs/proposals/GR-POINTWISE.md`.

**Coupling defect.** `couplingDefect f t x s m = F^*(s) + F(m) - s m ≥ 0` (`couplingDefect_nonneg`),
and it vanishes iff `0 < m ∧ f(m) = s` or `m = 0 ∧ s ≤ f(0)` (`couplingDefect_eq_zero_iff`, from
`Fstar_equality_iff`). A nonnegative integrable function with zero integral vanishes a.e.
(`ae_zero_of_integral_zero`), and `coupling_conclusion` is the form `teo:ex_mfg` uses:
a.e. `f(m) = α` on `{m > 0}` and `α ≤ f(0)` on `{m = 0}`; if moreover `α ≥ f(0)` (the paper's
clipping, 2046) then `α = f(t,x,m)` a.e. everywhere (`cost_true`). Without the clipping the
equality at the vacuum is false (only the complementarity form holds, `GR-CLASSICAL-VACUUM`).

**Hamiltonian defect.** For `m ≥ 0`, `w`, `p`: `m L(x,w/m) + w ⬝ p + m H(x,p) ≥ 0` with the
vacuum convention of the perspective (`hamDefectE_nonneg`), and for `m > 0` it vanishes iff
`w = -m H_p(x,p)` (`hamDefect_pos_eq_zero_iff`, from the equality case of Fenchel–Young for `H`,
`Hstar_add_H_iff`). `Hp_eq_of_defect_tendsto` is the pointwise limit step of `drift_true`
(2120–2134),
which needs only the continuity of `H(x,·)`, not that of `H_p`.

**Reverse direction.** `Fstar_tangent`, `Fprim_tangent`: the tangent inequalities used in `reverse`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-! ### The coupling defect -/

/-- The coupling defect `F^*(t,x,s) + F(t,x,m) - s m`. -/
def couplingDefect (f : ℝ → Point N → ℝ → ℝ) (t : ℝ) (x : Point N) (s m : ℝ) : ℝ :=
  Fstar f t x s + Fprim f t x m - s * m

section Coupling

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
  {x : Point N} (hx : x ∈ boxOpen a b)
include hp ht hx

theorem couplingDefect_nonneg {m : ℝ} (hm : 0 ≤ m) (s : ℝ) : 0 ≤ couplingDefect f t x s m := by
  have := fenchel_young_F hp ht hx hm s
  unfold couplingDefect; linarith

/-- The defect vanishes exactly in the Fenchel equality cases. -/
theorem couplingDefect_eq_zero_iff {m : ℝ} (hm : 0 ≤ m) (s : ℝ) :
    couplingDefect f t x s m = 0 ↔ (0 < m ∧ f t x m = s) ∨ (m = 0 ∧ s ≤ f t x 0) := by
  rw [← Fstar_equality_iff hp ht hx hm s]
  unfold couplingDefect
  constructor <;> intro h <;> linarith

/-- The Fenchel equality at the optimizer: `F^*(f(m)) + F(m) = f(m) m`. -/
theorem Fstar_f_eq {m : ℝ} (hm : 0 ≤ m) :
    Fstar f t x (f t x m) + Fprim f t x m = f t x m * m := by
  rw [Fstar_equality_iff hp ht hx hm]
  rcases eq_or_lt_of_le hm with h | h
  · exact Or.inr ⟨h.symm, by rw [← h]⟩
  · exact Or.inl ⟨h, rfl⟩

/-- **Tangent inequality for `F^*`** (`reverse`, 2192): `F^*(s) ≥ F^*(f(m)) + m (s - f(m))`. -/
theorem Fstar_tangent {m : ℝ} (hm : 0 ≤ m) (s : ℝ) :
    Fstar f t x (f t x m) + m * (s - f t x m) ≤ Fstar f t x s := by
  have h1 := fenchel_young_F hp ht hx hm s
  have h2 := Fstar_f_eq hp ht hx hm
  nlinarith

/-- **Tangent inequality for `F`** (`reverse`, 2217): `F(μ) ≥ F(m) + f(m) (μ - m)`, `m, μ ≥ 0`. -/
theorem Fprim_tangent {m μ : ℝ} (hm : 0 ≤ m) (hμ : 0 ≤ μ) :
    Fprim f t x m + f t x m * (μ - m) ≤ Fprim f t x μ := by
  have h1 := fenchel_young_F hp ht hx hμ (f t x m)
  have h2 := Fstar_f_eq hp ht hx hm
  nlinarith

/-- `F^*` is unchanged by clipping its argument at the flat threshold `f(t,x,0)`
(2046, `rem23`). -/
theorem Fstar_max_eq (s : ℝ) : Fstar f t x (max s (f t x 0)) = Fstar f t x s := by
  rcases le_total s (f t x 0) with h | h
  · rw [max_eq_right h, Fstar_eq_zero_of_le hp ht hx le_rfl, Fstar_eq_zero_of_le hp ht hx h]
  · rw [max_eq_left h]

end Coupling

/-- A nonnegative integrable function with zero integral vanishes almost everywhere. -/
theorem ae_zero_of_integral_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : α → ℝ}
    (hd : ∀ᵐ z ∂μ, 0 ≤ d z) (hint : Integrable d μ) (h0 : ∫ z, d z ∂μ = 0) :
    ∀ᵐ z ∂μ, d z = 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hd hint).mp h0

/-- **The form of `teo:ex_mfg` for the coupling** (2063–2086, `cost_true`,
`GR-CLASSICAL-VACUUM`): if the integrable defect `F^*(α) + F(m) - α m` has zero integral on the
cylinder, then a.e. `f(m) = α` on `{m > 0}` and `α ≤ f(0)` on `{m = 0}`. -/
theorem coupling_conclusion (hp : Hypothesis a b T H Hp f m0 j uT q r C) {α m : SpaceTime N → ℝ}
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (hint : Integrable (fun z => couplingDefect f z.1 z.2 (α z) (m z)) (cylMeasure a b T))
    (hzero : ∫ z, couplingDefect f z.1 z.2 (α z) (m z) ∂(cylMeasure a b T) = 0) :
    ∀ᵐ z ∂(cylMeasure a b T), (0 < m z → f z.1 z.2 (m z) = α z) ∧
      (m z = 0 → α z ≤ f z.1 z.2 0) := by
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  have hnn : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ couplingDefect f z.1 z.2 (α z) (m z) := by
    filter_upwards [hm0, hcyl] with z hz hzc
    exact couplingDefect_nonneg hp (Ioo_subset_Icc_self hzc.1) hzc.2 hz _
  filter_upwards [ae_zero_of_integral_zero hnn hint hzero, hm0, hcyl] with z hz hzm hzc
  have := (couplingDefect_eq_zero_iff hp (Ioo_subset_Icc_self hzc.1) hzc.2 hzm _).mp hz
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun h => absurd h h1.ne'⟩
  · exact ⟨fun h => by rw [h1] at h; exact absurd h (lt_irrefl 0), fun _ => h2⟩

/-- **`cost_true`** (2086–2090): with the clipping `α ≥ f(t,x,0)`, `α = f(t,x,m)` a.e. in the
cylinder (the value `f(t,x,0)` at the vacuum is the right limit of the hypotheses). -/
theorem coupling_eq_of_ge (hp : Hypothesis a b T H Hp f m0 j uT q r C) {α m : SpaceTime N → ℝ}
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (hint : Integrable (fun z => couplingDefect f z.1 z.2 (α z) (m z)) (cylMeasure a b T))
    (hzero : ∫ z, couplingDefect f z.1 z.2 (α z) (m z) ∂(cylMeasure a b T) = 0)
    (hge : ∀ᵐ z ∂(cylMeasure a b T), f z.1 z.2 0 ≤ α z) :
    ∀ᵐ z ∂(cylMeasure a b T), α z = f z.1 z.2 (m z) := by
  filter_upwards [coupling_conclusion hp hm0 hint hzero, hge, hm0] with z hz hg hm
  rcases eq_or_lt_of_le hm with h | h
  · rw [← h]; exact le_antisymm (hz.2 h.symm) hg
  · exact (hz.1 h).symm

/-! ### The Hamiltonian defect -/

section Ham

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N} (hx : x ∈ boxOpen a b)
include hp hx

/-- Fenchel–Young for `H`: `H^*(x,y) ≥ y ⬝ p - H(x,p)`. -/
theorem Hstar_ge (y p : Point N) : y ⬝ p - H x p ≤ Hstar H x y := by
  have := le_ciSup (Hstar_bddAbove hp hx y) p
  rw [dotProduct_comm]
  exact this

/-- **Equality case of Fenchel–Young for `H`**: `H^*(x,y) + H(x,p) = y ⬝ p` iff `H_p(x,p) = y`. -/
theorem Hstar_add_H_iff (y p : Point N) : Hstar H x y + H x p = y ⬝ p ↔ Hp x p = y := by
  constructor
  · intro h
    -- `p` maximizes `q ↦ q ⬝ y - H(x,q)`, so the derivative vanishes at `p`.
    have hmax : IsLocalMax (fun q' : Point N => y ⬝ q' - H x q') p := by
      refine Filter.Eventually.of_forall fun q' => ?_
      have h1 := Hstar_ge hp hx y q'
      change y ⬝ q' - H x q' ≤ y ⬝ p - H x p
      linarith
    have hd : HasFDerivAt (fun q' : Point N => y ⬝ q' - H x q')
        (dotFunctional y - dotFunctional (Hp x p)) p := by
      have e : (fun q' : Point N => y ⬝ q') = ⇑(dotFunctional y) :=
        funext fun q' => (dotFunctional_apply y q').symm
      have h1 : HasFDerivAt (fun q' : Point N => y ⬝ q') (dotFunctional y) p := by
        rw [e]; exact (dotFunctional y).hasFDerivAt
      exact h1.sub (hp.H_deriv x hx p)
    have h0 := hmax.hasFDerivAt_eq_zero hd
    ext i
    have h1 := congrArg (fun L : Point N →L[ℝ] ℝ => L (Pi.single i 1)) h0
    simp only [sub_apply, dotFunctional_apply, zero_apply,
      dotProduct_single, mul_one] at h1
    linarith
  · intro h
    have := Hstar_Hp hp hx p
    rw [h] at this
    rw [this, dotProduct_comm]; ring

/-- For `m > 0` the Hamiltonian defect `m H^*(x,-w/m) + (w ⬝ p + m H(x,p))` is nonnegative. -/
theorem hamDefect_pos_nonneg {m : ℝ} (hm : 0 < m) (w p : Point N) :
    0 ≤ m * Hstar H x (-(m⁻¹ • w)) + (w ⬝ p + m * H x p) := by
  have h := Hstar_ge hp hx (-(m⁻¹ • w)) p
  have e : (-(m⁻¹ • w)) ⬝ p = -(m⁻¹ * (w ⬝ p)) := by
    rw [neg_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hm.le
  have h3 : m * (-(m⁻¹ * (w ⬝ p)) - H x p) = -(w ⬝ p) - m * H x p := by field_simp
  linarith

/-- For `m > 0` the Hamiltonian defect vanishes iff `w = -m H_p(x,p)` (`drift_true`, 2134). -/
theorem hamDefect_pos_eq_zero_iff {m : ℝ} (hm : 0 < m) (w p : Point N) :
    m * Hstar H x (-(m⁻¹ • w)) + (w ⬝ p + m * H x p) = 0 ↔ w = -(m • Hp x p) := by
  set y : Point N := -(m⁻¹ • w) with hy
  have hyp : y ⬝ p = -(m⁻¹ * (w ⬝ p)) := by
    rw [hy, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have key : m * Hstar H x y + (w ⬝ p + m * H x p) = m * (Hstar H x y + H x p - y ⬝ p) := by
    rw [hyp]; field_simp; ring
  rw [key, mul_eq_zero, or_iff_right hm.ne', sub_eq_zero, Hstar_add_H_iff hp hx y p]
  constructor
  · intro h
    rw [h, hy, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  · intro h
    rw [hy, h, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]

/-- **Nonnegativity of the Hamiltonian defect with the vacuum convention** (`eq:lim_zero`, 2120;
`cor:dual`, 1824; `reverse`, 2208): `0 ≤ m L(x,w/m) + w ⬝ p + m H(x,p)` for `m ≥ 0`, where
`L(x,v) = H^*(x,-v)` and the term at `m = 0` is the perspective (`0` for `w = 0`, `+∞` else). -/
theorem hamDefectE_nonneg {m : ℝ} (hm : 0 ≤ m) (w p : Point N) :
    0 ≤ perspective (LagE H x) (m, toE w) + ((w ⬝ p + m * H x p : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hm with h0 | hmpos
  · subst h0
    by_cases hw : w = 0
    · subst hw
      have : ((0 : ℝ), toE (0 : Point N)) = (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
        ext <;> simp [toE]
      rw [this, perspective_zero]
      simp
    · have hne : ((0 : ℝ), toE w) ≠ (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
        intro h
        apply hw
        have h' : toE w = toE (0 : Point N) := (congrArg Prod.snd h).trans (by simp [toE])
        exact toE_injective h'
      rw [perspective_of_not_pos _ (lt_irrefl 0) hne, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · rw [perspective_of_pos _ hmpos, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have := hamDefect_pos_nonneg hp hx hmpos w p
    have hv : WithLp.ofLp (m⁻¹ • toE w) = m⁻¹ • w := by simp [toE]
    unfold LagE
    rw [hv]
    exact this

/-- **The pointwise limit step of `drift_true`** (2120–2134). If `p_n → p` and the Hamiltonian
defects `H^*(x,y) + H(x,p_n) - y ⬝ p_n → 0`, then `H_p(x,p) = y`. Only the continuity of `H(x,·)`
is used (the paper passes through the continuity of `H_p`). -/
theorem Hp_eq_of_defect_tendsto (y : Point N) {pn : ℕ → Point N} {p : Point N}
    (hpn : Tendsto pn atTop (𝓝 p))
    (hδ : Tendsto (fun n => Hstar H x y + H x (pn n) - y ⬝ pn n) atTop (𝓝 0)) :
    Hp x p = y := by
  have hHc : Continuous (H x) := by
    have : ContinuousOn (fun p' : Point N => H x p') univ :=
      hp.H_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p' _ => ⟨hx, mem_univ _⟩)
    exact continuousOn_univ.mp this
  have hdot : Continuous (fun p' : Point N => y ⬝ p') := by unfold dotProduct; fun_prop
  have hlim : Tendsto (fun n => Hstar H x y + H x (pn n) - y ⬝ pn n) atTop
      (𝓝 (Hstar H x y + H x p - y ⬝ p)) :=
    ((hHc.tendsto p).comp hpn |>.const_add _).sub ((hdot.tendsto p).comp hpn)
  have := tendsto_nhds_unique hlim hδ
  exact (Hstar_add_H_iff hp hx y p).mp (by linarith)

end Ham

end GomesRicciardiChallenge
end
