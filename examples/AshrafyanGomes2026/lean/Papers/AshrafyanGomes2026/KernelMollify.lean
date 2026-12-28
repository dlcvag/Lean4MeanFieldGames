/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.KernelSmooth
import AnalysisBase.Sobolev.OpenWeakMollify
import AnalysisBase.Lp.Mollification

/-!
# Lemma 4.1 on a ball: mollification

If `u ∈ L¹(Ω)` has `TD²u = 0` in distributions, then on every ball `B_r(c)` with
`B_{2r}(c) ⊆ Ω`, `u` is a.e. a polynomial `α/2 (x² + y²) + βx + γy + δ`.

The paper (lines 791–833) differentiates `TD²u = 0` to third order in distributions. Here, as the
owner chose on 2 December 2026, `u` is mollified instead: `uₙ = u ⋆ ρₙ` is smooth with
`TD²uₙ = 0` near `B_r(c)`, hence a polynomial there by `exists_eqOn_kernelPoly`, and `uₙ → u` in
`L¹`. The polynomials form a four-dimensional, hence closed, subspace of `L¹(B_r(c))`, so `u` is
one of them. Balls are those of the sup norm of `ℝ × ℝ`.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Topology Metric ContinuousLinearMap
open scoped ContDiff Convolution ENNReal

/-- The standard mollifier `ρₙ` of the library, supported in the ball of radius `1/(n+1)`. -/
abbrev mol (n : ℕ) : ℝ × ℝ → ℝ :=
  AnalysisBase.Sobolev.BoxSobolev.mollifier (ℝ × ℝ) volume n

theorem mol_props :
    (∀ n, ContDiff ℝ ∞ (mol n)) ∧
    (∀ n, tsupport (mol n) ⊆ closedBall (0 : ℝ × ℝ) (1 / ((n : ℝ) + 1))) ∧
    (∀ n, ∫ x, mol n x = 1) ∧ (∀ n x, 0 ≤ mol n x) :=
  AnalysisBase.Sobolev.BoxSobolev.mollifier_props (ℝ × ℝ) volume

theorem hasCompactSupport_mol (n : ℕ) : HasCompactSupport (mol n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (mol_props.2.1 n)

/-! ### Partial derivatives of a convolution and of a reflection -/

variable {f h : ℝ × ℝ → ℝ}

theorem contDiff_dx' (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (dx h) := contDiff_dx hh
theorem contDiff_dy' (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (dy h) := contDiff_dy hh

theorem hasCompactSupport_dx (hc : HasCompactSupport h) : HasCompactSupport (dx h) :=
  hc.fderiv_apply (𝕜 := ℝ) (1, 0)

theorem hasCompactSupport_dy (hc : HasCompactSupport h) : HasCompactSupport (dy h) :=
  hc.fderiv_apply (𝕜 := ℝ) (0, 1)

theorem conv_apply (f h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (f ⋆[lsmul ℝ ℝ, volume] h) z = ∫ t, f t * h (z - t) := by
  rw [convolution_def]
  simp [lsmul_apply]

theorem dx_conv (hf : LocallyIntegrable f volume) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    dx (f ⋆[lsmul ℝ ℝ, volume] h) = f ⋆[lsmul ℝ ℝ, volume] (dx h) := by
  funext z
  rw [dx, AnalysisBase.Sobolev.OpenWeak.fderiv_convolution_right_apply hf (hh.of_le (by simp)) hc,
    conv_apply]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [dx]
  ring

theorem dy_conv (hf : LocallyIntegrable f volume) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    dy (f ⋆[lsmul ℝ ℝ, volume] h) = f ⋆[lsmul ℝ ℝ, volume] (dy h) := by
  funext z
  rw [dy, AnalysisBase.Sobolev.OpenWeak.fderiv_convolution_right_apply hf (hh.of_le (by simp)) hc,
    conv_apply]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [dy]
  ring

theorem hasFDerivAt_comp_sub (hh : Differentiable ℝ h) (z t : ℝ × ℝ) :
    HasFDerivAt (fun s => h (z - s))
      ((fderiv ℝ h (z - t)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) t :=
  (hh (z - t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub z)

theorem dx_comp_sub (hh : Differentiable ℝ h) (z t : ℝ × ℝ) :
    dx (fun s => h (z - s)) t = -dx h (z - t) := by
  simp only [dx]
  rw [(hasFDerivAt_comp_sub hh z t).fderiv]
  simp

theorem dy_comp_sub (hh : Differentiable ℝ h) (z t : ℝ × ℝ) :
    dy (fun s => h (z - s)) t = -dy h (z - t) := by
  simp only [dy]
  rw [(hasFDerivAt_comp_sub hh z t).fderiv]
  simp

theorem dx_neg (k : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : dx (fun s => -k s) t = -dx k t := by
  simp [dx, fderiv_neg]

theorem dy_neg (k : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : dy (fun s => -k s) t = -dy k t := by
  simp [dy, fderiv_neg]

/-- Second derivatives of the reflection `t ↦ h(z - t)`. -/
theorem second_comp_sub (hh : ContDiff ℝ ∞ h) (z t : ℝ × ℝ) :
    dx (dy fun s => h (z - s)) t = dx (dy h) (z - t) ∧
    dx (dx fun s => h (z - s)) t = dx (dx h) (z - t) ∧
    dy (dy fun s => h (z - s)) t = dy (dy h) (z - t) := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hdx : Differentiable ℝ (dx h) := (contDiff_dx hh).differentiable (by simp)
  have hdy : Differentiable ℝ (dy h) := (contDiff_dy hh).differentiable (by simp)
  have ey : (dy fun s => h (z - s)) = fun s => -dy h (z - s) := funext (dy_comp_sub hd z)
  have ex : (dx fun s => h (z - s)) = fun s => -dx h (z - s) := funext (dx_comp_sub hd z)
  refine ⟨?_, ?_, ?_⟩
  · rw [ey, dx_neg, dx_comp_sub hdy, neg_neg]
  · rw [ex, dx_neg, dx_comp_sub hdx, neg_neg]
  · rw [ey, dy_neg, dy_comp_sub hdy, neg_neg]

/-- The reflection of the mollifier about `z` is a test function on `Ω` once the closed ball of
radius `1/(n+1)` about `z` lies in `Ω`. -/
theorem isTestFn_mol_reflect {Ω : Set (ℝ × ℝ)} {n : ℕ} {z : ℝ × ℝ}
    (hz : closedBall z (1 / ((n : ℝ) + 1)) ⊆ Ω) : IsTestFn Ω (fun t => mol n (z - t)) := by
  have hsupp : tsupport (fun t => mol n (z - t)) ⊆ closedBall z (1 / ((n : ℝ) + 1)) := by
    refine closure_minimal (fun t ht => ?_) isClosed_closedBall
    have h1 : z - t ∈ tsupport (mol n) := subset_tsupport _ ht
    have h2 := mol_props.2.1 n h1
    rw [mem_closedBall, dist_zero_right] at h2
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact h2
  refine ⟨(mol_props.1 n).comp (contDiff_const.sub contDiff_id), ?_, hsupp.trans hz⟩
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp

/-! ### `TD²` of the mollification -/

/-- The mollification of `u 1_Ω`, with the kernel on the right. -/
def molU (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (n : ℕ) : ℝ × ℝ → ℝ :=
  Ω.indicator u ⋆[lsmul ℝ ℝ, volume] mol n

theorem contDiff_molU {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) {u : ℝ × ℝ → ℝ}
    (hu : IntegrableOn u Ω) (n : ℕ) : ContDiff ℝ ∞ (molU Ω u n) :=
  (hasCompactSupport_mol n).contDiff_convolution_right (lsmul ℝ ℝ)
    (hu.integrable_indicator hΩ).locallyIntegrable (mol_props.1 n)

/-- `(u 1_Ω) ⋆ k` at `z`, for a kernel `k` with `k(z - t)` a second derivative of the reflected
mollifier, is the pairing of `u` with that derivative. -/
theorem conv_indicator_apply {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (u k : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : (Ω.indicator u ⋆[lsmul ℝ ℝ, volume] k) z = ∫ t in Ω, u t * k (z - t) := by
  rw [conv_apply, ← integral_indicator hΩ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ω <;> simp [ht]

theorem TD2_molU {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) {u : ℝ × ℝ → ℝ}
    (hu : IntegrableOn u Ω) (h : TD2VanishesOn Ω u) {n : ℕ} {z : ℝ × ℝ}
    (hz : closedBall z (1 / ((n : ℝ) + 1)) ⊆ Ω) :
    dx (dy (molU Ω u n)) z = 0 ∧ dx (dx (molU Ω u n)) z - dy (dy (molU Ω u n)) z = 0 := by
  have hloc := (hu.integrable_indicator hΩ).locallyIntegrable
  have hm := mol_props.1 n
  have hc := hasCompactSupport_mol n
  have hdym := contDiff_dy hm
  have hdxm := contDiff_dx hm
  obtain ⟨h1, h2⟩ := h _ (isTestFn_mol_reflect hz)
  have r := fun t => second_comp_sub hm z t
  refine ⟨?_, ?_⟩
  · rw [molU, dy_conv hloc hm hc, dx_conv hloc hdym (hasCompactSupport_dy hc),
      conv_indicator_apply hΩ]
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [(r t).1]
  · rw [molU, dx_conv hloc hm hc, dx_conv hloc hdxm (hasCompactSupport_dx hc),
      dy_conv hloc hm hc, dy_conv hloc hdym (hasCompactSupport_dy hc),
      conv_indicator_apply hΩ, conv_indicator_apply hΩ, ← integral_sub]
    · rw [← h2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [(r t).2.1, (r t).2.2]
      ring
    · have := (((hasCompactSupport_dx (hasCompactSupport_dx hc)).convolutionExists_right
        (lsmul ℝ ℝ) hloc (contDiff_dx hdxm).continuous) z).integrable
      refine this.restrict.congr ((ae_restrict_mem hΩ).mono fun t ht => ?_)
      simp [ht]
    · have := (((hasCompactSupport_dy (hasCompactSupport_dy hc)).convolutionExists_right
        (lsmul ℝ ℝ) hloc (contDiff_dy hdym).continuous) z).integrable
      refine this.restrict.congr ((ae_restrict_mem hΩ).mono fun t ht => ?_)
      simp [ht]

/-! ### The polynomials are closed in `L¹` of a ball -/

/-- The polynomials `α/2 (x² + y²) + βx + γy + δ` are a closed set of `L¹(V)`: an `L¹(V)` limit of
them is one of them, a.e. on `V`. -/
theorem exists_ae_eq_kernelPoly_of_tendsto {V : Set (ℝ × ℝ)} (hV : Bornology.IsBounded V)
    {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u V) (a b c d : ℕ → ℝ)
    (hlim : Tendsto (fun n => eLpNorm (kernelPoly (a n) (b n) (c n) (d n) - u) 1
      (volume.restrict V)) atTop (𝓝 0)) :
    ∃ α β γ δ, u =ᵐ[volume.restrict V] kernelPoly α β γ δ := by
  set μ := volume.restrict V
  have hfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_restrict.mpr ?_
    exact (hV.measure_lt_top).ne
  have hmem : ∀ g : ℝ × ℝ → ℝ, Continuous g → MemLp g 1 μ := by
    intro g hg
    obtain ⟨R, hR⟩ := hV.subset_closedBall 0
    have hi : IntegrableOn g (closedBall 0 R) :=
      hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
    exact memLp_one_iff_integrable.mpr (hi.mono_set hR)
  let e : Fin 4 → ℝ × ℝ → ℝ := ![fun p => (p.1 ^ 2 + p.2 ^ 2) / 2, fun p => p.1, fun p => p.2,
    fun _ => 1]
  have he : ∀ i, Continuous (e i) := by
    intro i; fin_cases i <;> simp [e] <;> fun_prop
  let v : Fin 4 → Lp ℝ 1 μ := fun i => (hmem _ (he i)).toLp (e i)
  let S : Submodule ℝ (Lp ℝ 1 μ) := Submodule.span ℝ (Set.range v)
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hS : IsClosed (S : Set (Lp ℝ 1 μ)) := Submodule.closed_of_finiteDimensional S
  have hkc : ∀ α β γ δ, Continuous (kernelPoly α β γ δ) := by
    intro α β γ δ; unfold kernelPoly; fun_prop
  -- `toLp` of a polynomial is the combination of the `v i`
  have hcomb : ∀ α β γ δ, (hmem _ (hkc α β γ δ)).toLp (kernelPoly α β γ δ) =
      α • v 0 + β • v 1 + γ • v 2 + δ • v 3 := by
    intro α β γ δ
    have e1 : kernelPoly α β γ δ = α • e 0 + β • e 1 + γ • e 2 + δ • e 3 := by
      funext p; simp [kernelPoly, e]; ring
    have m0 := hmem _ (he 0); have m1 := hmem _ (he 1)
    have m2 := hmem _ (he 2); have m3 := hmem _ (he 3)
    have hsum : MemLp (α • e 0 + β • e 1 + γ • e 2 + δ • e 3) 1 μ :=
      (((m0.const_smul α).add (m1.const_smul β)).add (m2.const_smul γ)).add (m3.const_smul δ)
    rw [(MemLp.toLp_eq_toLp_iff (hmem _ (hkc α β γ δ)) hsum).mpr (EventuallyEq.of_eq e1)]
    have s01 := (m0.const_smul α).add (m1.const_smul β)
    have s012 := s01.add (m2.const_smul γ)
    rw [MemLp.toLp_add s012 (m3.const_smul δ), MemLp.toLp_add s01 (m2.const_smul γ),
      MemLp.toLp_add (m0.const_smul α) (m1.const_smul β), MemLp.toLp_const_smul,
      MemLp.toLp_const_smul, MemLp.toLp_const_smul, MemLp.toLp_const_smul]
  have hinS : ∀ α β γ δ, (hmem _ (hkc α β γ δ)).toLp (kernelPoly α β γ δ) ∈ S := by
    intro α β γ δ
    rw [hcomb]
    have hv : ∀ i, v i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem α (hv 0)) (S.smul_mem β (hv 1)))
      (S.smul_mem γ (hv 2))) (S.smul_mem δ (hv 3))
  have hu1 : MemLp u 1 μ := memLp_one_iff_integrable.mpr hu
  have ht : Tendsto (fun n => (hmem _ (hkc (a n) (b n) (c n) (d n))).toLp
      (kernelPoly (a n) (b n) (c n) (d n))) atTop (𝓝 (hu1.toLp u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => kernelPoly (a n) (b n) (c n) (d n))
      (fun n => hmem _ (hkc (a n) (b n) (c n) (d n))) u hu1).mpr hlim
  have hmemS : hu1.toLp u ∈ S :=
    hS.mem_of_tendsto ht (Eventually.of_forall fun n => hinS _ _ _ _)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmemS
  refine ⟨w 0, w 1, w 2, w 3, ?_⟩
  have hk := hcomb (w 0) (w 1) (w 2) (w 3)
  rw [Fin.sum_univ_four] at hw
  rw [hw] at hk
  exact ((MemLp.toLp_eq_toLp_iff hu1 (hmem _ (hkc _ _ _ _))).mp hk.symm)

/-! ### Lemma 4.1 on a ball -/

/-- **Lemma 4.1 on a ball.** If `u ∈ L¹(Ω)` has `TD²u = 0` in distributions on the open set `Ω`,
then on every ball `B_r(c)` with `B_{2r}(c) ⊆ Ω`, `u` is a.e. a polynomial
`α/2 (x² + y²) + βx + γy + δ`. -/
theorem exists_ae_eq_kernelPoly_ball {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ}
    (hu : IntegrableOn u Ω) (h : TD2VanishesOn Ω u) {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hcr : ball c (2 * r) ⊆ Ω) :
    ∃ α β γ δ, u =ᵐ[volume.restrict (ball c r)] kernelPoly α β γ δ := by
  have hΩm := hΩ.measurableSet
  have hint := hu.integrable_indicator hΩm
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  have hsmall : ∀ n : ℕ, 1 / (((n + N : ℕ) : ℝ) + 1) < r := by
    intro n
    refine lt_of_le_of_lt ?_ hN
    gcongr
    push_cast
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  -- on `B_r(c)`, each `molU Ω u (n + N)` is a polynomial
  have hpoly : ∀ n : ℕ, ∃ α β γ δ,
      EqOn (molU Ω u (n + N)) (kernelPoly α β γ δ) (ball c r) := by
    intro n
    have hz : ∀ z ∈ ball c r, closedBall z (1 / (((n + N : ℕ) : ℝ) + 1)) ⊆ Ω := by
      intro z hz t ht
      apply hcr
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at ht
      calc dist t c ≤ dist t z + dist z c := dist_triangle _ _ _
        _ < r + r := add_lt_add_of_le_of_lt (ht.trans (hsmall n).le) hz
        _ = 2 * r := by ring
    exact exists_eqOn_kernelPoly isOpen_ball (convex_ball c r).isPreconnected
      (contDiff_molU hΩm hu _)
      (fun z hz' => (TD2_molU hΩm hu h (hz z hz')).1)
      (fun z hz' => (TD2_molU hΩm hu h (hz z hz')).2)
  choose a b cc d hcoef using hpoly
  -- `molU Ω u n → u 1_Ω` in `L¹`
  obtain ⟨-, -, -, hlim⟩ := AnalysisBase.Sobolev.BoxSobolev.mollifier_tendsto_lp_of_haar
    (μ := volume) le_rfl ENNReal.one_ne_top mol_props.1 mol_props.2.1 mol_props.2.2.1
    mol_props.2.2.2 (memLp_one_iff_integrable.mpr hint)
  have hlim' := (tendsto_add_atTop_iff_nat N).mpr hlim
  have hball : ball c r ⊆ Ω := (ball_subset_ball (by linarith)).trans hcr
  refine exists_ae_eq_kernelPoly_of_tendsto isBounded_ball (hu.mono_set hball) a b cc d ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => zero_le)
    (fun n => ?_)
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine (ae_restrict_mem measurableSet_ball).mono fun x hx => ?_
  simp only [Pi.sub_apply]
  rw [← hcoef n hx, Set.indicator_of_mem (hball hx)]
  simp only [molU]
  rw [AnalysisBase.Lp.convolution_lsmul_comm]

end CrowdCollision
