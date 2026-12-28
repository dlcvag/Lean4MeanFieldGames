/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Subgradient

/-!
# Conjugate continuity and optimizers

Uniform superlinear lower growth gives finite continuous conjugates by compact maximization.
Strict convexity gives unique optimizers; differentiability identifies inverse derivatives.
For a half-line cost, strictness is restricted to slopes above the boundary derivative.

Sources: GR variational plan, G4; Gomes–Ricciardi, `final_version.tex`, lines 588–599,
633–659 and 1175–1184; Ekeland–Temam, Proposition I.5.1, p. 21; Rockafellar,
Theorems 26.5–26.6, pp. 258–260. Parameter continuity is a derived compactness bridge.
-/

open Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace

namespace AnalysisBase.Convex

private lemma power_bound_radius (r C A B : ℝ) (hr : 1 < r) (hC : 0 < C) :
    ∃ R > 0, ∀ t, R ≤ t → A * t - C⁻¹ * t ^ r + C < B := by
  obtain ⟨R, hR⟩ := (tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (sub_pos.mpr hr))) (C * (A + 1))
  refine ⟨max (max R 1) (C - B + 1), lt_of_lt_of_le zero_lt_one
    ((le_max_right R 1).trans (le_max_left _ _)), ?_⟩
  intro t ht
  have htR : R ≤ t := (le_max_left R 1).trans ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right R 1).trans ((le_max_left _ _).trans ht)
  have htB : C - B + 1 ≤ t := (le_max_right _ _).trans ht
  have hp := hR t htR
  have hpow : t ^ r = t ^ (r - 1) * t := by
    simpa only [sub_add_cancel] using Real.rpow_add_one (by linarith : t ≠ 0) (r - 1)
  have hi : 0 < C⁻¹ := inv_pos.mpr hC
  have hm := mul_le_mul_of_nonneg_left hp hi.le
  have hc : C⁻¹ * (C * (A + 1)) = A + 1 := by field_simp
  rw [hc] at hm
  have hm' := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ t)
  rw [hpow]
  nlinarith


/-- A power upper bound tending to minus infinity ensures an attained maximum. -/
lemma exists_max_of_power_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (φ : E → ℝ) (r C A : ℝ)
    (hr : 1 < r) (hC : 0 < C) (hφ : Continuous φ)
    (hbound : ∀ x, φ x ≤ A * ‖x‖ - C⁻¹ * ‖x‖ ^ r + C) :
    ∃ x, ∀ y, φ y ≤ φ x := by
  obtain ⟨R, hR, hlarge⟩ := power_bound_radius r C A (φ 0) hr hC
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, by simpa using hR.le⟩ hφ.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : E) R
  · exact hmax hy
  · have hyR : R ≤ ‖y‖ := le_of_lt (by simpa using hy)
    exact ((hbound y).trans (hlarge ‖y‖ hyR).le).trans
      (hmax (by simpa using hR.le))

/-- Uniform power decay makes the supremum of a continuous family continuous. -/
lemma continuous_sSup_of_power_bound {Z E : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (φ : Z → E → ℝ) (A : Z → ℝ) (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hφ : Continuous (fun z : Z × E => φ z.1 z.2)) (hA : Continuous A)
    (hbound : ∀ z x, φ z x ≤ A z * ‖x‖ - C⁻¹ * ‖x‖ ^ r + C) :
    Continuous (fun z => sSup (Set.range (φ z))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨R, hR, hlarge⟩ := power_bound_radius r C (A z + 1) (φ z 0 - 1) hr hC
  have hc : Continuous (fun z => sSup (φ z '' Metric.closedBall (0 : E) R)) :=
    (isCompact_closedBall (0 : E) R).continuous_sSup hφ
  apply hc.continuousAt.congr_of_eventuallyEq
  have hAn : ∀ᶠ w in 𝓝 z, A w < A z + 1 :=
    (hA.continuousAt.eventually (gt_mem_nhds (by linarith)))
  have hφn : ∀ᶠ w in 𝓝 z, φ z 0 - 1 < φ w 0 :=
    ((hφ.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by dsimp; linarith)))
  filter_upwards [hAn, hφn] with w hwA hwφ
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, by simpa using hR.le⟩
    (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hglobal : ∀ y, φ w y ≤ φ w x := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : E) R
    · exact hmax hy
    · have hyR : R ≤ ‖y‖ := le_of_lt (by simpa using hy)
      have hb := hbound w y
      have hm := mul_le_mul_of_nonneg_right hwA.le (norm_nonneg y)
      have hl := hlarge ‖y‖ hyR
      have hzero : φ w 0 ≤ φ w x := hmax (by simpa using hR.le)
      linarith
  have hfull : sSup (Set.range (φ w)) = φ w x :=
    (show IsGreatest (Set.range (φ w)) (φ w x) from
      ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hglobal y⟩).csSup_eq
  have hlocal : sSup (φ w '' Metric.closedBall (0 : E) R) = φ w x :=
    (show IsGreatest (φ w '' Metric.closedBall (0 : E) R) (φ w x) from
      ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩).csSup_eq
  exact hfull.trans hlocal.symm

/-- Uniform coercivity gives joint continuity of the finite-dimensional conjugate. -/
theorem continuous_conjugate {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    (H : Z → EuclideanSpace ℝ (Fin d) → ℝ) (r C : ℝ)
    (hr : 1 < r) (hC : 0 < C) (hcont : Continuous (fun z : Z × EuclideanSpace ℝ (Fin d) =>
      H z.1 z.2))
    (hlower : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x) :
    (∀ z p, conjugate (fun x => (H z x : EReal)) (innerSL ℝ p) ≠ ⊤) ∧
    Continuous (fun z : Z × EuclideanSpace ℝ (Fin d) =>
      (conjugate (fun x => (H z.1 x : EReal)) (innerSL ℝ z.2)).toReal) := by
  let φ : (Z × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z x => inner ℝ z.2 x - H z.1 x
  have hc : Continuous (fun z : (Z × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) => φ z.1 z.2) := by
    exact (continuous_fst.snd.inner continuous_snd).sub
      (hcont.comp (continuous_fst.fst.prodMk continuous_snd))
  have hb : ∀ z x, φ z x ≤ ‖z.2‖ * ‖x‖ - C⁻¹ * ‖x‖ ^ r + C := by
    intro z x
    dsimp [φ]
    have hi := real_inner_le_norm z.2 x
    have hl := hlower z.1 x
    linarith
  have heq : ∀ z : Z × EuclideanSpace ℝ (Fin d),
      conjugate (fun x => (H z.1 x : EReal)) (innerSL ℝ z.2) =
        (sSup (Set.range (φ z)) : ℝ) := by
    intro z
    obtain ⟨x, hx⟩ := exists_max_of_power_bound (φ z) r C ‖z.2‖ hr hC
      (hc.comp (continuous_const.prodMk continuous_id)) (hb z)
    have hs : sSup (Set.range (φ z)) = φ z x :=
      (show IsGreatest (Set.range (φ z)) (φ z x) from
        ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hx y⟩).csSup_eq
    rw [hs, conjugate]
    apply le_antisymm
    · apply iSup_le
      intro y
      simpa only [innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        using hx y
    · exact le_iSup_of_le x (by simp [φ])
  constructor
  · intro z p
    rw [heq (z, p)]
    exact EReal.coe_ne_top _
  · have hreal : (fun z : Z × EuclideanSpace ℝ (Fin d) =>
        (conjugate (fun x => (H z.1 x : EReal)) (innerSL ℝ z.2)).toReal) =
        (fun z => sSup (Set.range (φ z))) := by
      funext z
      rw [heq z, EReal.toReal_coe]
    rw [hreal]
    exact continuous_sSup_of_power_bound φ (fun z => ‖z.2‖) r C hr hC hc
      continuous_snd.norm hb



private theorem optimizer_unique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (hs : StrictConvexOn ℝ univ H)
    (p x y : E)
    (hx : ∀ z, inner ℝ p z - H z ≤ inner ℝ p x - H x)
    (hy : ∀ z, inner ℝ p z - H z ≤ inner ℝ p y - H y) : x = y := by
  apply (hs.sub_concaveOn ((innerSL ℝ p).toLinearMap.concaveOn convex_univ)).eq_of_isMinOn
    (x := x) (y := y)
  · intro z _
    change H x - inner ℝ p x ≤ H z - inner ℝ p z
    linarith [hx z]
  · intro z _
    change H y - inner ℝ p y ≤ H z - inner ℝ p z
    linarith [hy z]
  · exact mem_univ _
  · exact mem_univ _

private theorem optimizer_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (hd : Differentiable ℝ H)
    (p x : E) (hx : ∀ z, inner ℝ p z - H z ≤ inner ℝ p x - H x) :
    HasFDerivAt H (innerSL ℝ p) x := by
  have hmax : IsLocalMax (fun z => inner ℝ p z - H z) x :=
    Filter.Eventually.of_forall hx
  have heq := hmax.hasFDerivAt_eq_zero
    ((innerSL ℝ p).hasFDerivAt.sub (hd x).hasFDerivAt)
  have heq' : fderiv ℝ H x = innerSL ℝ p := (sub_eq_zero.mp heq).symm
  exact heq' ▸ (hd x).hasFDerivAt

private theorem conjugate_of_optimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (p x : E)
    (hx : ∀ z, inner ℝ p z - H z ≤ inner ℝ p x - H x) :
    conjugate (fun z => (H z : EReal)) (innerSL ℝ p) =
      ((inner ℝ p x - H x : ℝ) : EReal) := by
  unfold conjugate
  apply le_antisymm
  · apply iSup_le
    intro z
    simpa only [← EReal.coe_sub, innerSL_apply_apply, EReal.coe_le_coe_iff] using hx z
  · simpa only [← EReal.coe_sub, innerSL_apply_apply] using
      (le_iSup (fun z => ((innerSL ℝ p) z : EReal) - (H z : EReal)) x)

private theorem continuous_maximizer {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [ProperSpace E] (φ : P → E → ℝ)
    (hφ : Continuous (fun z : P × E => φ z.1 z.2)) (g : P → E)
    (hmax : ∀ p x, φ p x ≤ φ p (g p))
    (hunique : ∀ p x, (∀ y, φ p y ≤ φ p x) → x = g p)
    (hbound : ∀ p, ∃ R, ∀ᶠ q in 𝓝 p, ‖g q‖ ≤ R) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨R, hR⟩ := hbound p
  apply (isCompact_closedBall (0 : E) R).tendsto_nhds_of_unique_mapClusterPt
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hR)
  intro x _ hx
  apply hunique p x
  let l : Filter P := comap g (𝓝 x) ⊓ 𝓝 p
  have : l.NeBot := neBot_inf_comap_iff_map'.mpr hx
  have hp : Tendsto (fun q : P => q) l (𝓝 p) := tendsto_id.mono_left inf_le_right
  have hg : Tendsto g l (𝓝 x) := tendsto_comap.mono_left inf_le_left
  intro y
  apply le_of_tendsto_of_tendsto
    (hφ.tendsto (p, y) |>.comp (hp.prodMk_nhds tendsto_const_nhds))
    (hφ.tendsto (p, x) |>.comp (hp.prodMk_nhds hg))
  exact Filter.Eventually.of_forall (fun q => hmax q y)

private theorem conjugate_optimizer_selection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (hs : StrictConvexOn ℝ univ H)
    (hd : Differentiable ℝ H) (g : E → E) (hg : Continuous g)
    (hmax : ∀ p z, inner ℝ p z - H z ≤ inner ℝ p (g p) - H (g p)) :
    StrictConvexOn ℝ univ (fun p =>
      (conjugate (fun x => (H x : EReal)) (innerSL ℝ p)).toReal) ∧
    ∀ p, ∃! x, conjugate (fun y => (H y : EReal)) (innerSL ℝ p) =
      ((inner ℝ p x - H x : ℝ) : EReal) ∧
      HasFDerivAt H (innerSL ℝ p) x ∧
      HasFDerivAt (fun q =>
        (conjugate (fun y => (H y : EReal)) (innerSL ℝ q)).toReal)
        (innerSL ℝ x) p := by
  let V : E → ℝ := fun p =>
    (conjugate (fun x => (H x : EReal)) (innerSL ℝ p)).toReal
  have hV (p : E) : V p = inner ℝ p (g p) - H (g p) := by
    dsimp [V]
    rw [conjugate_of_optimizer H p (g p) (hmax p), EReal.toReal_coe]
  have hle (p x : E) : inner ℝ p x - H x ≤ V p := by
    rw [hV]
    exact hmax p x
  have hder (p : E) : HasFDerivAt H (innerSL ℝ p) (g p) :=
    optimizer_deriv H hd p (g p) (hmax p)
  have hsub (p q : E) : V p + inner ℝ (g p) (q - p) ≤ V q := by
    rw [hV, inner_sub_right, real_inner_comm q (g p), real_inner_comm p (g p)]
    linarith [hle q (g p)]
  have hVder (p : E) : HasFDerivAt V (innerSL ℝ (g p)) p :=
    hasFDerivAt_of_continuous_subgradient hg hsub p
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro p _ q _ hpq a b ha hb hab
    change V (a • p + b • q) < a * V p + b * V q
    let x := g (a • p + b • q)
    have hx : V (a • p + b • q) = a * (inner ℝ p x - H x) +
        b * (inner ℝ q x - H x) := by
      rw [hV]
      dsimp [x]
      simp only [inner_add_left, real_inner_smul_left]
      linear_combination H (g (a • p + b • q)) * hab
    have hpx := hle p x
    have hqx := hle q x
    have hweak : V (a • p + b • q) ≤ a * V p + b * V q := by
      rw [hx]
      nlinarith
    apply lt_of_le_of_ne hweak
    intro heq
    have heqp : inner ℝ p x - H x = V p := by nlinarith
    have heqq : inner ℝ q x - H x = V q := by nlinarith
    have hxp : HasFDerivAt H (innerSL ℝ p) x :=
      optimizer_deriv H hd p x (fun z => (hle p z).trans_eq heqp.symm)
    have hxq : HasFDerivAt H (innerSL ℝ q) x :=
      optimizer_deriv H hd q x (fun z => (hle q z).trans_eq heqq.symm)
    apply hpq
    apply ext_inner_right ℝ
    intro z
    exact congrArg (fun L : E →L[ℝ] ℝ => L z) (hxp.unique hxq)
  · intro p
    refine ⟨g p, ⟨conjugate_of_optimizer H p (g p) (hmax p), hder p, hVder p⟩, ?_⟩
    intro x hx
    apply optimizer_unique H hs p x (g p) _ (hmax p)
    intro z
    have heq : inner ℝ p x - H x = V p := by
      dsimp [V]
      rw [hx.1, EReal.toReal_coe]
    exact (hle p z).trans_eq heq.symm

/-- A differentiable strictly convex coercive Hamiltonian has a differentiable strict conjugate. -/
theorem conjugate_optimizer {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hstrict : StrictConvexOn ℝ univ H) (hdiff : Differentiable ℝ H)
    (hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ H x) :
    StrictConvexOn ℝ univ (fun p =>
      (conjugate (fun x => (H x : EReal)) (innerSL ℝ p)).toReal) ∧
    ∀ p, ∃! x, conjugate (fun y => (H y : EReal)) (innerSL ℝ p) =
      ((inner ℝ p x - H x : ℝ) : EReal) ∧
      HasFDerivAt H (innerSL ℝ p) x ∧
      HasFDerivAt (fun q =>
        (conjugate (fun y => (H y : EReal)) (innerSL ℝ q)).toReal)
        (innerSL ℝ x) p := by
  have hupper (p x : EuclideanSpace ℝ (Fin d)) :
      inner ℝ p x - H x ≤ ‖p‖ * ‖x‖ - C⁻¹ * ‖x‖ ^ r + C := by
    linarith [real_inner_le_norm p x, hlower x]
  have hex (p : EuclideanSpace ℝ (Fin d)) :
      ∃ x, ∀ y, inner ℝ p y - H y ≤ inner ℝ p x - H x := by
    exact exists_max_of_power_bound (fun x => inner ℝ p x - H x) r C ‖p‖ hr hC
      ((innerSL ℝ p).continuous.sub hdiff.continuous) (hupper p)
  choose g hg using hex
  apply conjugate_optimizer_selection H hstrict hdiff g _ hg
  apply continuous_maximizer (fun p x => inner ℝ p x - H x)
    (continuous_fst.inner continuous_snd |>.sub (hdiff.continuous.comp continuous_snd)) g hg
  · intro p x hx
    exact optimizer_unique H hstrict p x (g p) hx (hg p)
  · intro p
    obtain ⟨R, _, hb⟩ := power_bound_radius r C (‖p‖ + 1) (-H 0) hr hC
    refine ⟨R, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually
      (eventually_lt_nhds (show ‖p‖ < ‖p‖ + 1 by linarith))] with q hq
    by_contra hnot
    have hnorm : R ≤ ‖g q‖ := le_of_not_ge hnot
    have hup : inner ℝ q (g q) - H (g q) ≤
        (‖p‖ + 1) * ‖g q‖ - C⁻¹ * ‖g q‖ ^ r + C := by
      have hn := mul_le_mul_of_nonneg_right hq.le (norm_nonneg (g q))
      linarith [hupper q (g q)]
    have hout := hup.trans_lt (hb ‖g q‖ hnorm)
    have hzero := hg q 0
    simp only [inner_zero_right, zero_sub] at hzero
    linarith



private theorem halfLine_support (F f : ℝ → ℝ)
    (hc : ConvexOn ℝ (Ici 0) F)
    (hd : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    F m + f m * (n - m) ≤ F n := by
  rcases lt_trichotomy m n with h | h | h
  · have hh := hc.le_slope_of_hasDerivWithinAt hm hn h (hd m hm)
    rw [slope_def_field] at hh
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    linarith
  · subst n
    simp
  · have hh := hc.slope_le_of_hasDerivWithinAt hn hm h (hd m hm)
    rw [slope_def_field] at hh
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    nlinarith

private theorem halfLine_unique (F : ℝ → ℝ)
    (hc : StrictConvexOn ℝ (Ici 0) F) (s m n : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hmx : ∀ x, 0 ≤ x → s * x - F x ≤ s * m - F m)
    (hnx : ∀ x, 0 ≤ x → s * x - F x ≤ s * n - F n) : n = m := by
  have hlin : ConcaveOn ℝ (Ici 0) (fun x : ℝ => s * x) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  exact (hlin.sub_strictConvexOn hc).eq_of_isMaxOn hnx hmx hn hm

private theorem halfLine_zero_slope (F f : ℝ → ℝ)
    (hd : HasDerivWithinAt F (f 0) (Ici 0) 0) (s : ℝ)
    (hmx : ∀ n, 0 ≤ n → s * n - F n ≤ s * 0 - F 0) : s ≤ f 0 := by
  have hlim : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 (f 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hd.mono Ioi_subset_Ici_self)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with n hn
  rw [slope_def_field]
  apply (le_div_iff₀ (by simpa using hn)).mpr
  have := hmx n hn.le
  nlinarith

private theorem halfLine_positive_slope (F f : ℝ → ℝ)
    (hd : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (s m : ℝ) (hm : 0 < m)
    (hmx : ∀ n, 0 ≤ n → s * n - F n ≤ s * m - F m) : f m = s := by
  have hmax : IsMaxOn (fun n => s * n - F n) (Ici 0) m := hmx
  have hh := (hmax.isLocalMax (Ici_mem_nhds hm)).hasDerivAt_eq_zero
    (((hasDerivAt_id m).const_mul s).sub ((hd m hm.le).hasDerivAt (Ici_mem_nhds hm)))
  simpa using (sub_eq_zero.mp hh).symm

private theorem halfLine_conjugate_eq_max (F : ℝ → ℝ) (s m : ℝ) (hm : 0 ≤ m)
    (hmx : ∀ n, 0 ≤ n → s * n - F n ≤ s * m - F m) :
    conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ) = ((s * m - F m : ℝ) : EReal) := by
  unfold conjugate
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases hn : 0 ≤ n
    · simp only [ite_eq_left hn, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (hmx n hn)
    · simp [hn]
  · exact le_iSup_of_le m (by simp [hm, EReal.coe_sub])

private theorem halfLine_optimizer_core (F f : ℝ → ℝ)
    (hstrict : StrictConvexOn ℝ (Ici 0) F)
    (hderiv : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (hex : ∀ s : ℝ, ∃ m, 0 ≤ m ∧ ∀ n, 0 ≤ n → s * n - F n ≤ s * m - F m) :
    StrictConvexOn ℝ (Ioi (f 0)) (fun s =>
      (conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ)).toReal) ∧
    ∀ s, ∃! m, 0 ≤ m ∧
      conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ) = ((s * m - F m : ℝ) : EReal) ∧
      HasDerivAt (fun t =>
        (conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
          (t • ContinuousLinearMap.id ℝ ℝ)).toReal) m s ∧
      (m = 0 ↔ s ≤ f 0) ∧ (0 < m → f m = s) := by
  classical
  choose M hMnonneg hMmax using hex
  have hMmono : Monotone M := by
    intro s t hst
    by_cases h : s = t
    · simp [h]
    · by_contra hn
      have hm : M t < M s := lt_of_not_ge hn
      have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne hst h)) (sub_pos.mpr hm)
      have hs := hMmax s (M t) (hMnonneg t)
      have ht := hMmax t (M s) (hMnonneg s)
      nlinarith
  have hMsurj : Function.Surjective (fun s => (⟨M s, hMnonneg s⟩ : Ici (0 : ℝ))) := by
    intro m
    refine ⟨f m, Subtype.ext ?_⟩
    symm
    apply halfLine_unique F hstrict (f m) (M (f m)) m (hMnonneg _) m.property
      (hMmax _)
    intro n hn
    have := halfLine_support F f hstrict.convexOn hderiv m n m.property hn
    nlinarith
  have hMcont : Continuous M := by
    have hm : Monotone (fun s => (⟨M s, hMnonneg s⟩ : Ici (0 : ℝ))) := hMmono
    exact continuous_subtype_val.comp (hm.continuous_of_surjective hMsurj)
  let G : ℝ → ℝ := fun s =>
    (conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ)).toReal
  have hG (s : ℝ) : G s = s * M s - F (M s) := by
    dsimp [G]
    rw [halfLine_conjugate_eq_max F s (M s) (hMnonneg s) (hMmax s)]
    exact EReal.toReal_coe _
  have hGderiv (s : ℝ) : HasDerivAt G (M s) s := by
    have hh := hasFDerivAt_of_continuous_subgradient hMcont (f := G) (g := M)
      (fun s t => ?_) s
    · simpa using hh.hasDerivAt
    · rw [hG s, hG t]
      have ht := hMmax t (M s) (hMnonneg s)
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith
  have hzero (s : ℝ) : M s = 0 ↔ s ≤ f 0 := by
    constructor
    · intro hm
      apply halfLine_zero_slope F f (hderiv 0 le_rfl) s
      simpa [hm] using hMmax s
    · intro hs
      apply halfLine_unique F hstrict s 0 (M s) le_rfl (hMnonneg s) _ (hMmax s)
      intro n hn
      have hh := halfLine_support F f hstrict.convexOn hderiv 0 n le_rfl hn
      have := mul_le_mul_of_nonneg_right hs hn
      nlinarith
  have hpositive (s : ℝ) (hm : 0 < M s) : f (M s) = s :=
    halfLine_positive_slope F f hderiv s (M s) hm (hMmax s)
  constructor
  · apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun s => (hGderiv s).continuousAt)).continuousOn
    · intro s hs t ht hst
      rw [interior_Ioi] at hs ht
      rw [(hGderiv s).deriv, (hGderiv t).deriv]
      have hsp : 0 < M s := lt_of_le_of_ne (hMnonneg s) (fun h =>
        (not_le.mpr hs) ((hzero s).mp h.symm))
      have htp : 0 < M t := lt_of_le_of_ne (hMnonneg t) (fun h =>
        (not_le.mpr ht) ((hzero t).mp h.symm))
      have hle := hMmono hst.le
      apply lt_of_le_of_ne hle
      intro heq
      have hs' := hpositive s hsp
      have ht' := hpositive t htp
      rw [heq] at hs'
      exact (ne_of_lt hst) (hs'.symm.trans ht')
  · intro s
    refine ⟨M s, ⟨hMnonneg s, halfLine_conjugate_eq_max F s (M s)
      (hMnonneg s) (hMmax s), hGderiv s, hzero s, hpositive s⟩, ?_⟩
    intro m hm
    apply halfLine_unique F hstrict s (M s) m (hMnonneg s) hm.1 (hMmax s)
    intro n hn
    have hle : ((s * n - F n : ℝ) : EReal) ≤
        conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) := by
      unfold conjugate
      exact le_iSup_of_le n (by simp [hn, EReal.coe_sub])
    rw [hm.2.1] at hle
    exact EReal.coe_le_coe_iff.mp hle

/-- On the active half-line the conjugate is strictly convex; its derivative is the optimizer. -/
theorem halfLine_conjugate_optimizer (F f : ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hstrict : StrictConvexOn ℝ (Ici 0) F)
    (hderiv : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (hlower : ∀ m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F m) :
    StrictConvexOn ℝ (Ioi (f 0)) (fun s =>
      (conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ)).toReal) ∧
    ∀ s, ∃! m, 0 ≤ m ∧
      conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ) = ((s * m - F m : ℝ) : EReal) ∧
      HasDerivAt (fun t =>
        (conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
          (t • ContinuousLinearMap.id ℝ ℝ)).toReal) m s ∧
      (m = 0 ↔ s ≤ f 0) ∧ (0 < m → f m = s) := by
  apply halfLine_optimizer_core F f hstrict hderiv
  intro s
  obtain ⟨R, hRpos, hR⟩ := power_bound_radius q C s (-F 0) hq hC
  have hcont : ContinuousOn F (Ici 0) := fun m hm => (hderiv m hm).continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hRpos.le)
    ((continuous_const.mul continuous_id).continuousOn.sub
      (hcont.mono Icc_subset_Ici_self))
  refine ⟨m, hm.1, ?_⟩
  intro n hn
  by_cases hnR : n ≤ R
  · exact hmax ⟨hn, hnR⟩
  · have hh := hR n (le_of_not_ge hnR)
    have hl := hlower n hn
    have h0 := hmax (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, hRpos.le⟩)
    change s * 0 - F 0 ≤ s * m - F m at h0
    simp only [mul_zero, zero_sub] at h0
    linarith

end AnalysisBase.Convex
