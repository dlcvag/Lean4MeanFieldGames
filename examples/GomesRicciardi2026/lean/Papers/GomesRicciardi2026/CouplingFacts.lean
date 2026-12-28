/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.Exponents
import Papers.GomesRicciardi2026.Spec.Definitions
import AnalysisBase.Convex.ActionConjugate
import AnalysisBase.Convex.CouplingPrimitive
import AnalysisBase.Convex.PowerConjugate
import AnalysisBase.Convex.ConjugateOptimizer

/-!
# Facts about `F` and `F^*` (paper `def:F`, `rem21`, `rem23`, `vanish_Fstar`, `hp:FFstar`)

Record: `docs/proposals/GR-DUALITY.md`. `Fprim f t x m = ∫₀^m f(t,x,s) ds` is the paper's
`F` on `m ≥ 0` (`+∞` for `m < 0` is not stored: every statement is for `m ≥ 0`), and
`Fstar f t x s = sup_{m ≥ 0} (s m - F(t,x,m))`, a real number under `Hypothesis`.

The paper's claim that `F^*` is strictly convex (633, 637) is false: `F^*` vanishes on
`s ≤ f(t,x,0)` (653–655), where it is not strictly convex (`GR-FSTAR-STRICT`). What is true, and
proved here, is `Fstar_convexOn` (convex on `ℝ`), `Fstar_strictConvexOn` (strictly convex on
`(f(t,x,0), ∞)`), `Fstar_strictMonoOn` (strictly increasing on `[f(t,x,0), ∞)`), `Fstar_monotone`
and `Fstar_eq_zero_of_le`.

Results (all for `t ∈ [0,T]`, `x` in the open box, with `Hypothesis`):

* `Fprim_strictConvexOn`, `Fprim_growth`: `F` is strictly convex on `[0,∞)` with growth `m^q`;
* `f_zero_lt`, `Fprim_hasDerivWithinAt`, `Fprim_ge`: the vacuum value `f(t,x,0)` (right limit) is
  the derivative of `F` at `0`;
* `Fstar_eq_conjugate`: `Fstar` is the extended-real conjugate of `F` extended by `+∞`;
* `Fstar_eq_zero_of_le`, `Fstar_monotone`, `Fstar_nonneg` (`rem23`, 653–657);
* `Fstar_growth` (`hp:FFstar`, 640), `continuous_Fstar` (joint continuity);
* `Fstar_equality_iff`: the Fenchel equality `F^*(s) + F(m) = s m` holds iff `f(m) = s` with
  `m > 0`,
  or `m = 0` and `s ≤ f(0)` (at the vacuum the condition is a subgradient inequality,
  `GR-CONJ-DOMAIN`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- The paper's `F(t,x,m) = ∫₀^m f(t,x,s) ds` for `m ≥ 0` (`def:F`, 445). -/
def Fprim (f : ℝ → Point N → ℝ → ℝ) (t : ℝ) (x : Point N) (m : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..m, f t x s

/-- The paper's `F^*(t,x,s) = sup_{m ≥ 0} {s m - F(t,x,m)}` (`legtransF`, 453). It is real-valued
under `Hypothesis` (`Fstar_bddAbove`); where it were unbounded `⨆` would be `0`. -/
def Fstar (f : ℝ → Point N → ℝ → ℝ) (t : ℝ) (x : Point N) (s : ℝ) : ℝ :=
  ⨆ m : Ici (0 : ℝ), s * m - Fprim f t x m

/-- The parameter set `[0,T] × Ω`, as a topological space. -/
abbrev ParamSet (a b : Point N) (T : ℝ) : Type := ↥(Icc (0 : ℝ) T ×ˢ boxOpen a b)

theorem Fprim_zero (f : ℝ → Point N → ℝ → ℝ) (t : ℝ) (x : Point N) : Fprim f t x 0 = 0 := by
  simp [Fprim]

/-- The slice `m ↦ f(t,x,m)` is continuous on `(0,∞)`. -/
theorem f_continuousOn_slice (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ}
    (ht : t ∈ Icc 0 T) {x : Point N} (hx : x ∈ boxOpen a b) : ContinuousOn (f t x) (Ioi 0) := by
  have h := hp.f_continuous.comp (f := fun m : ℝ => (t, x, m)) (by fun_prop)
    (fun m hm => ⟨ht, hx, hm⟩)
  exact h

/-- Uniform bounds and strict convexity of `F` (`rem21`, 637–641). -/
theorem Fprim_growth (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ boxOpen a b,
      StrictConvexOn ℝ (Ici 0) (Fprim f t x) ∧ ∀ m, 0 ≤ m →
        IntervalIntegrable (f t x) volume 0 m ∧
        K⁻¹ * m ^ q - K ≤ Fprim f t x m ∧ Fprim f t x m ≤ K * (m ^ q + 1) := by
  obtain ⟨K, hK, hKb⟩ := coupling_primitive
    (fun (z : ParamSet a b T) (m : ℝ) => f z.1.1 z.1.2 m) q C hp.q_gt hp.C_pos
    (fun z => f_continuousOn_slice hp z.2.1 z.2.2)
    (fun z => hp.f_strictMono z.1.1 z.2.1 z.1.2 z.2.2)
    (fun z m hm => hp.f_growth z.1.1 z.2.1 z.1.2 z.2.2 m hm)
  exact ⟨K, hK, fun t ht x hx => hKb ⟨(t, x), ht, hx⟩⟩

/-- The vacuum value is the right limit and is below `f(t,x,m)` for `m > 0`. -/
theorem f_zero_lt (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ}
    (ht : t ∈ Icc 0 T) {x : Point N} (hx : x ∈ boxOpen a b) {m : ℝ} (hm : 0 < m) :
    f t x 0 < f t x m := by
  have hlim := hp.f_vacuum t ht x hx
  have hmono := (hp.f_strictMono t ht x hx)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (m / 2) :=
    Ioo_mem_nhdsGT (show (0 : ℝ) < m / 2 by linarith)
  have h1 : f t x 0 ≤ f t x (m / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hev] with s hs
    exact hmono.monotoneOn hs.1 (show 0 < m / 2 by linarith) hs.2.le
  exact h1.trans_lt (hmono (show 0 < m / 2 by linarith) hm (by linarith))

/-- `f(t,x,0)` is the derivative of `F(t,x,·)` at `0`, from the right (the vacuum value of `f`). -/
theorem Fprim_hasDerivWithinAt (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ}
    (ht : t ∈ Icc 0 T) {x : Point N} (hx : x ∈ boxOpen a b) {m : ℝ} (hm : 0 ≤ m) :
    HasDerivWithinAt (Fprim f t x) (f t x m) (Ici 0) m := by
  obtain ⟨a₀, ha, hd⟩ := coupling_endpoint (f t x) q C hp.q_gt hp.C_pos
    (f_continuousOn_slice hp ht hx) (hp.f_strictMono t ht x hx).monotoneOn
    (fun m hm => hp.f_growth t ht x hx m hm)
  have ha0 : a₀ = f t x 0 := tendsto_nhds_unique ha (hp.f_vacuum t ht x hx)
  have := hd m hm
  have e : Fprim f t x = fun n => ∫ s in (0 : ℝ)..n, f t x s := rfl
  rw [e]
  by_cases h0 : m = 0
  · subst h0; simpa [ha0] using this
  · simpa [h0] using this

/-- `f(t,x,0) m ≤ F(t,x,m)` for `m ≥ 0` (650). -/
theorem Fprim_ge (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ}
    (ht : t ∈ Icc 0 T) {x : Point N} (hx : x ∈ boxOpen a b) {m : ℝ} (hm : 0 ≤ m) :
    f t x 0 * m ≤ Fprim f t x m := by
  obtain ⟨K, hK, hKb⟩ := Fprim_growth hp
  have hii := (hKb t ht x hx).2 m hm |>.1
  unfold Fprim
  have : ∫ s in (0 : ℝ)..m, f t x 0 ≤ ∫ s in (0 : ℝ)..m, f t x s := by
    refine intervalIntegral.integral_mono_on hm (by simp) hii fun s hs => ?_
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]
    · exact (f_zero_lt hp ht hx h).le
  simpa [mul_comm] using this

/-- `F` extended by `+∞` on `m < 0`, as an extended-real function (the paper's `F`, 445–449). -/
def Fext (f : ℝ → Point N → ℝ → ℝ) (t : ℝ) (x : Point N) : ℝ → EReal :=
  fun m => if 0 ≤ m then (Fprim f t x m : EReal) else ⊤

theorem Fext_term (f : ℝ → Point N → ℝ → ℝ) (t : ℝ) (x : Point N) (s m : ℝ) :
    (((s • ContinuousLinearMap.id ℝ ℝ) m : ℝ) : EReal) - Fext f t x m =
      if 0 ≤ m then ((s * m - Fprim f t x m : ℝ) : EReal) else ⊥ := by
  have h : ((s • ContinuousLinearMap.id ℝ ℝ) m : ℝ) = s * m := by simp
  rw [h]
  by_cases hm : 0 ≤ m
  · simp only [Fext, hm, ite_true]
    rw [← EReal.coe_sub]
  · simp only [Fext, hm, ite_false]
    exact EReal.sub_top _

/-- Bounds for `F^*`, and the supremum defining it is bounded above (`hp:FFstar`, 640). -/
theorem Fstar_bounds (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ boxOpen a b, ∀ s : ℝ,
      BddAbove (range fun m : Ici (0 : ℝ) => s * m - Fprim f t x m) ∧
      conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) = ((Fstar f t x s : ℝ) : EReal) ∧
      K⁻¹ * (max s 0) ^ conjExp q - K ≤ Fstar f t x s ∧
      Fstar f t x s ≤ K * ((max s 0) ^ conjExp q + 1) := by
  obtain ⟨K₀, hK₀, hKb⟩ := Fprim_growth hp
  obtain ⟨K, hK, hKc⟩ := conjugate_halfLine_power_bounds
    (fun (z : ParamSet a b T) (m : ℝ) => Fprim f z.1.1 z.1.2 m) q K₀ hp.q_gt hK₀
    (fun z => Fprim_zero f _ _)
    (fun z m hm => ⟨((hKb z.1.1 z.2.1 z.1.2 z.2.2).2 m hm).2.1,
      ((hKb z.1.1 z.2.1 z.1.2 z.2.2).2 m hm).2.2⟩)
  refine ⟨K, hK, fun t ht x hx s => ?_⟩
  obtain ⟨h1, h2⟩ := hKc ⟨(t, x), ht, hx⟩ s
  have h1' : ((K⁻¹ * (max s 0) ^ (q / (q - 1)) - K : ℝ) : EReal) ≤
      conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) := h1
  have h2' : conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) ≤
      ((K * ((max s 0) ^ (q / (q - 1)) + 1) : ℝ) : EReal) := h2
  have hb : BddAbove (range fun m : Ici (0 : ℝ) => s * m - Fprim f t x m) := by
    refine ⟨K * ((max s 0) ^ (q / (q - 1)) + 1), ?_⟩
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    have hle : ((s * m - Fprim f t x m : ℝ) : EReal) ≤
        conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) := by
      refine le_trans ?_ (le_iSup _ m)
      have hm' : 0 ≤ m := hm
      rw [Fext_term]
      simp [hm']
    exact EReal.coe_le_coe_iff.mp (hle.trans h2')
  have hconj : conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) =
      ((Fstar f t x s : ℝ) : EReal) := by
    unfold conjugate
    refine le_antisymm (iSup_le fun m => ?_) ?_
    · rw [Fext_term]
      by_cases hm : 0 ≤ m
      · simp only [hm, ite_true, EReal.coe_le_coe_iff]
        exact le_ciSup hb (⟨m, hm⟩ : Ici (0 : ℝ))
      · simp [hm]
    · refine le_of_forall_lt fun c hc => ?_
      induction c using EReal.rec with
      | bot =>
        refine lt_of_lt_of_le (EReal.bot_lt_coe (s * 0 - Fprim f t x 0)) (le_iSup_of_le 0 ?_)
        rw [Fext_term]
        simp
      | top => exact absurd hc (not_lt_of_ge le_top)
      | coe c' =>
        obtain ⟨⟨m, hm⟩, hlt⟩ := exists_lt_of_lt_ciSup (EReal.coe_lt_coe_iff.mp hc)
        refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (le_iSup_of_le m ?_)
        have hm' : 0 ≤ m := hm
        rw [Fext_term]
        simp [hm']
  refine ⟨hb, hconj, ?_⟩
  rw [hconj] at h1' h2'
  exact ⟨EReal.coe_le_coe_iff.mp h1', EReal.coe_le_coe_iff.mp h2'⟩

section Properties

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
  {x : Point N} (hx : x ∈ boxOpen a b)

include hp ht hx

theorem Fstar_bddAbove (s : ℝ) :
    BddAbove (range fun m : Ici (0 : ℝ) => s * m - Fprim f t x m) := by
  obtain ⟨K, -, hK⟩ := Fstar_bounds hp
  exact (hK t ht x hx s).1

theorem Fstar_eq_conjugate (s : ℝ) :
    conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) = ((Fstar f t x s : ℝ) : EReal) := by
  obtain ⟨K, -, hK⟩ := Fstar_bounds hp
  exact (hK t ht x hx s).2.1

/-- Fenchel–Young: `s m ≤ F^*(s) + F(m)` for `m ≥ 0`. -/
theorem fenchel_young_F {m : ℝ} (hm : 0 ≤ m) (s : ℝ) : s * m ≤ Fstar f t x s + Fprim f t x m := by
  have := le_ciSup (Fstar_bddAbove hp ht hx s) (⟨m, hm⟩ : Ici (0 : ℝ))
  unfold Fstar
  linarith

/-- `F^* ≥ 0` (take `m = 0`). -/
theorem Fstar_nonneg (s : ℝ) : 0 ≤ Fstar f t x s := by
  have := fenchel_young_F hp ht hx (le_refl (0 : ℝ)) s
  simpa [Fprim_zero] using this

/-- `F^*` vanishes on `s ≤ f(t,x,0)` (`vanish_Fstar`, 654), and is non-decreasing (`rem23`, 649). -/
theorem Fstar_eq_zero_of_le {s : ℝ} (hs : s ≤ f t x 0) : Fstar f t x s = 0 := by
  obtain ⟨hmono, hzero⟩ := conjugate_halfLine_threshold (Fprim f t x) (f t x 0) (Fprim_zero f t x)
    (fun m hm => Fprim_ge hp ht hx hm)
  have h := hzero s hs
  have h' : conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) = 0 := h
  rw [Fstar_eq_conjugate hp ht hx] at h'
  exact_mod_cast h'

theorem Fstar_monotone : Monotone (Fstar f t x) := by
  obtain ⟨hmono, -⟩ := conjugate_halfLine_threshold (Fprim f t x) (f t x 0) (Fprim_zero f t x)
    (fun m hm => Fprim_ge hp ht hx hm)
  intro s s' h
  have this : conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) ≤
      conjugate (Fext f t x) (s' • ContinuousLinearMap.id ℝ ℝ) := hmono h
  rw [Fstar_eq_conjugate hp ht hx s, Fstar_eq_conjugate hp ht hx s'] at this
  exact_mod_cast this

/-- `F^*(t,x,·)` is convex on `ℝ` (the correct form of the claim at 633, 637). -/
theorem Fstar_convexOn : ConvexOn ℝ univ (Fstar f t x) := by
  refine ⟨convex_univ, fun s _ s' _ u v hu hv huv => ?_⟩
  unfold Fstar
  refine ciSup_le fun m => ?_
  have h1 := le_ciSup (Fstar_bddAbove hp ht hx s) m
  have h2 := le_ciSup (Fstar_bddAbove hp ht hx s') m
  simp only [smul_eq_mul]
  have : (u * s + v * s') * (m : ℝ) - Fprim f t x m =
      u * (s * m - Fprim f t x m) + v * (s' * m - Fprim f t x m) := by
    have : v = 1 - u := by linarith
    subst this; ring
  rw [this]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)

theorem Fstar_funext : (fun s : ℝ => (conjugate (Fext f t x)
    (s • ContinuousLinearMap.id ℝ ℝ)).toReal) = Fstar f t x := by
  funext s
  rw [Fstar_eq_conjugate hp ht hx s, EReal.toReal_coe]

/-- **The optimizer in the Fenchel equality** (`rem21`, `hp:CC`, 565; `rem23`). For every `s` there
is a unique `m ≥ 0` attaining `sup_{n ≥ 0} (s n - F(n))`; it is `0` iff `s ≤ f(t,x,0)`, it solves
`f(t,x,m) = s` otherwise, and it is the derivative `∂_s F^*(t,x,s)`. -/
theorem Fstar_optimizer (s : ℝ) :
    ∃! m : ℝ, 0 ≤ m ∧ Fstar f t x s = s * m - Fprim f t x m ∧
      HasDerivAt (Fstar f t x) m s ∧ (m = 0 ↔ s ≤ f t x 0) ∧ (0 < m → f t x m = s) := by
  obtain ⟨K₀, hK₀, hKb⟩ := Fprim_growth hp
  obtain ⟨-, hB⟩ := halfLine_conjugate_optimizer (Fprim f t x) (f t x) q K₀ hp.q_gt hK₀
    (hKb t ht x hx).1 (fun m hm => Fprim_hasDerivWithinAt hp ht hx hm)
    (fun m hm => ((hKb t ht x hx).2 m hm).2.1)
  have hfun := Fstar_funext hp ht hx
  obtain ⟨m, ⟨h0, hc, hd, hiff, hf⟩, huniq⟩ := hB s
  have hc' : Fstar f t x s = s * m - Fprim f t x m := by
    have h : conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) =
        ((s * m - Fprim f t x m : ℝ) : EReal) := hc
    rw [Fstar_eq_conjugate hp ht hx s] at h
    exact_mod_cast h
  have hd' : HasDerivAt (Fstar f t x) m s := by rw [← hfun]; exact hd
  refine ⟨m, ⟨h0, hc', hd', hiff, hf⟩, fun m' ⟨h0', hc'', hd'', hiff', hf'⟩ =>
    huniq m' ⟨h0', ?_, ?_, hiff', hf'⟩⟩
  · have : conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) =
        ((s * m' - Fprim f t x m' : ℝ) : EReal) := by
      rw [Fstar_eq_conjugate hp ht hx s, hc'']
    exact this
  · have : HasDerivAt (fun s => (conjugate (Fext f t x)
        (s • ContinuousLinearMap.id ℝ ℝ)).toReal) m' s := by rw [hfun]; exact hd''
    exact this

/-- `F^*(t,x,·)` is strictly convex on `(f(t,x,0), ∞)`. -/
theorem Fstar_strictConvexOn : StrictConvexOn ℝ (Ioi (f t x 0)) (Fstar f t x) := by
  obtain ⟨K₀, hK₀, hKb⟩ := Fprim_growth hp
  obtain ⟨hA, -⟩ := halfLine_conjugate_optimizer (Fprim f t x) (f t x) q K₀ hp.q_gt hK₀
    (hKb t ht x hx).1 (fun m hm => Fprim_hasDerivWithinAt hp ht hx hm)
    (fun m hm => ((hKb t ht x hx).2 m hm).2.1)
  rw [← Fstar_funext hp ht hx]
  exact hA

/-- `F^*(t,x,·)` is differentiable with derivative the optimizer, hence continuous. -/
theorem Fstar_continuous : Continuous (Fstar f t x) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨m, ⟨-, -, hd, -⟩, -⟩ := Fstar_optimizer hp ht hx s
  exact hd.continuousAt

/-- `F^*(t,x,·)` is strictly increasing on `[f(t,x,0), ∞)` (the correct form of 637;
`GR-FSTAR-STRICT`). -/
theorem Fstar_strictMonoOn : StrictMonoOn (Fstar f t x) (Ici (f t x 0)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (Fstar_continuous hp ht hx).continuousOn ?_
  intro s hs
  rw [interior_Ici] at hs
  obtain ⟨m, ⟨h0, -, hd, hiff, -⟩, -⟩ := Fstar_optimizer hp ht hx s
  rw [hd.deriv]
  rcases eq_or_lt_of_le h0 with h | h
  · exact absurd (hiff.mp h.symm) (not_le.mpr hs)
  · exact h

/-- **The Fenchel equality cases** (`hp:CC`; `GR-CONJ-DOMAIN`). For `m ≥ 0`:
`F^*(s) + F(m) = s m` iff `m > 0` and `f(m) = s`, or `m = 0` and `s ≤ f(0)`. At the vacuum the
condition is the subgradient inequality `s ≤ f(0)`, not an equality of derivatives. -/
theorem Fstar_equality_iff {m : ℝ} (hm : 0 ≤ m) (s : ℝ) :
    Fstar f t x s + Fprim f t x m = s * m ↔ (0 < m ∧ f t x m = s) ∨ (m = 0 ∧ s ≤ f t x 0) := by
  obtain ⟨m', ⟨h0, hc, hd, hiff, hf⟩, huniq⟩ := Fstar_optimizer hp ht hx s
  -- every maximizer equals `m'` by strict concavity of `n ↦ s n - F(n)`
  have hmax : Fstar f t x s + Fprim f t x m = s * m → m = m' := by
    intro heq
    by_contra hne
    obtain ⟨K₀, hK₀, hKb⟩ := Fprim_growth hp
    have hsc := (hKb t ht x hx).1
    have hmid : ((m + m') / 2) ∈ Ici (0 : ℝ) := by
      simp only [mem_Ici]; linarith
    have hlt := hsc.2 (show m ∈ Ici (0 : ℝ) from hm) (show m' ∈ Ici (0 : ℝ) from h0) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    have hy := fenchel_young_F hp ht hx (show 0 ≤ (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • m' by
      simp only [smul_eq_mul]; linarith) s
    simp only [smul_eq_mul] at hlt hy
    nlinarith
  constructor
  · intro heq
    have := hmax heq
    subst this
    rcases eq_or_lt_of_le hm with h | h
    · exact Or.inr ⟨h.symm, hiff.mp h.symm⟩
    · exact Or.inl ⟨h, hf h⟩
  · intro h
    have hmm : m = m' := by
      rcases h with ⟨hpos, hfm⟩ | ⟨hz, hs⟩
      · rcases eq_or_lt_of_le h0 with h' | h'
        · exfalso
          have := hiff.mp h'.symm
          have := f_zero_lt hp ht hx hpos
          linarith
        · exact (hp.f_strictMono t ht x hx).injOn hpos h' (hfm.trans (hf h').symm)
      · subst hz; exact (hiff.mpr hs).symm.symm ▸ rfl
    subst hmm
    linarith

end Properties

/-- **Joint continuity.** `(t,x,s) ↦ F^*(t,x,s)` is continuous on `[0,T] × Ω × ℝ`
(`rem21`, 637; needed to make `𝒢` lower semicontinuous, 1175). -/
theorem Fstar_continuousOn (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ContinuousOn (fun w : ℝ × Point N × ℝ => Fstar f w.1 w.2.1 w.2.2)
      (Icc 0 T ×ˢ boxOpen a b ×ˢ univ) := by
  obtain ⟨K₀, hK₀, hKb⟩ := Fprim_growth hp
  have hg : Continuous (fun zm : ParamSet a b T × ℝ => (zm.1.1.1, zm.1.1.2, zm.2)) := by
    fun_prop
  have hF : ContinuousOn (fun zm : ParamSet a b T × ℝ => f zm.1.1.1 zm.1.1.2 zm.2)
      (univ ×ˢ Ioi 0) :=
    hp.f_continuous.comp hg.continuousOn (fun zm hzm => ⟨zm.1.2.1, zm.1.2.2, hzm.2⟩)
  have hcp := continuous_coupling_primitive
    (fun (z : ParamSet a b T) (m : ℝ) => f z.1.1 z.1.2 m) q C hp.q_gt hp.C_pos hF
    (fun z m hm => hp.f_growth z.1.1 z.2.1 z.1.2 z.2.2 m hm)
  have hcont := continuous_halfLine_conjugate
    (fun (z : ParamSet a b T) (m : ℝ) => Fprim f z.1.1 z.1.2 m) q K₀ hp.q_gt hK₀ hcp
    (fun z m hm => ((hKb z.1.1 z.2.1 z.1.2 z.2.2).2 m hm).2.1)
  have hcont' : Continuous (fun zs : ParamSet a b T × ℝ => Fstar f zs.1.1.1 zs.1.1.2 zs.2) := by
    have e : (fun zs : ParamSet a b T × ℝ => Fstar f zs.1.1.1 zs.1.1.2 zs.2) =
        fun zs => (conjugate (fun m => if 0 ≤ m then (Fprim f zs.1.1.1 zs.1.1.2 m : EReal) else ⊤)
          (zs.2 • ContinuousLinearMap.id ℝ ℝ)).toReal := by
      funext zs
      have := Fstar_eq_conjugate hp zs.1.2.1 zs.1.2.2 zs.2
      change _ = (conjugate (Fext f zs.1.1.1 zs.1.1.2) (zs.2 • ContinuousLinearMap.id ℝ ℝ)).toReal
      rw [this, EReal.toReal_coe]
    rw [e]; exact hcont.2
  rw [continuousOn_iff_continuous_domRestrict]
  have hφ : Continuous (fun w : ↥(Icc 0 T ×ˢ boxOpen a b ×ˢ (univ : Set ℝ)) =>
      ((⟨(w.1.1, w.1.2.1), w.2.1, w.2.2.1⟩ : ParamSet a b T), w.1.2.2)) := by
    fun_prop
  exact hcont'.comp hφ

end GomesRicciardiChallenge
