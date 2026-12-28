/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Sobolev.LipschitzExtension
import AnalysisBase.Sobolev.LipschitzPoincareAux

/-!
# Sobolev embeddings `W^{1,p}(Ω) → L^q(Ω)` on bounded Lipschitz domains

For a bounded open `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary, `1 ≤ p < ∞` and `1 ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / (n + 1)` we prove `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`
(`exists_eLpNorm_value_le_enorm`). This is Evans, *PDE*, §5.6.1, Theorem 2 and §5.6.2, in the
form needed for the Poincaré inequalities of `AnalysisBase.Sobolev.LipschitzPoincare`:

* for `n ≥ 1` we lower the exponent to `r ≤ p` with `r < n + 1` and `q ≤ r⋆`, and apply the
  Sobolev embedding of `LipschitzExtension` (`W^{1,p}(Ω) ⊆ W^{1,r}(Ω)` on bounded `Ω`);
* for `n = 0` (`Ω ⊆ ℝ`) we lower the exponent to `r = 1` and use `‖φ‖_∞ ≤ ‖φ'‖_{L¹}` for test
  functions, transferred to `W^{1,1}_0` of a ball by closure.
-/

open MeasureTheory TopologicalSpace Metric Module
open scoped ENNReal NNReal Distributions
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-! ### Generalities -/

/-- From a bound `‖a‖ ≤ K ‖b‖` on real norms to the same bound on extended norms. -/
theorem enorm_le_mul_of_norm_le {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    {a : G} {b : H} {K : ℝ≥0∞} (hK : K ≠ ⊤) (h : ‖a‖ ≤ K.toReal * ‖b‖) :
    ‖a‖ₑ ≤ K * ‖b‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  calc ENNReal.ofReal ‖a‖ ≤ ENNReal.ofReal (K.toReal * ‖b‖) := ENNReal.ofReal_le_ofReal h
    _ = K * ENNReal.ofReal ‖b‖ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]

/-- A neighbourhood of the closure of a bounded set: a ball. -/
theorem exists_ball_closure_subset' (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) :
    ∃ R : ℝ, closure (Ω : Set (Ambient (n + 1))) ⊆ Metric.ball (0 : Ambient (n + 1)) R := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Ambient (n + 1))
  exact ⟨R + 1, (closure_mono hR).trans (Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (by linarith)))⟩

/-- The domain has finite Lebesgue measure when bounded. -/
theorem isFiniteMeasure_restrict_of_isBounded
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

/-- Lowering the exponent of a Sobolev function on a bounded domain is bounded in norm. -/
theorem exists_enorm_ofExponentLE_le
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] (hp : p ≠ ⊤) (hrp : r ≤ p) :
    have := isFiniteMeasure_restrict_of_isBounded hb
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      ‖TauCeti.W1p.ofExponentLE hrp u‖ₑ ≤ K * ‖u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  have hr0 : 0 < r := lt_of_lt_of_le one_pos Fact.out
  obtain ⟨K, hK, hKf⟩ := exists_eLpNorm_le_mul_eLpNorm
    (μ := volume.restrict (Ω : Set (Ambient (n + 1))))
    (F := TauCeti.Sobolev1Jet (Ambient (n + 1))) hr0 hp hrp
  refine ⟨K, hK, fun u => enorm_le_mul_of_norm_le hK ?_⟩
  have h1 : ‖TauCeti.W1p.ofExponentLE hrp u‖ =
      (eLpNorm (⇑(u : TauCeti.Sobolev1JetLp volume Ω p)) r
        (volume.restrict (Ω : Set (Ambient (n + 1))))).toReal := by
    change ‖((TauCeti.W1p.ofExponentLE hrp u : W1p volume Ω r) :
      TauCeti.Sobolev1JetLp volume Ω r)‖ = _
    rw [TauCeti.W1p.coe_ofExponentLE, Lp.norm_def]
  have h2 : ‖u‖ = (eLpNorm (⇑(u : TauCeti.Sobolev1JetLp volume Ω p)) p
        (volume.restrict (Ω : Set (Ambient (n + 1))))).toReal := by
    change ‖(u : TauCeti.Sobolev1JetLp volume Ω p)‖ = _
    rw [Lp.norm_def]
  rw [h1, h2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK (Lp.eLpNorm_ne_top _)) (hKf _)

/-! ### Extension to a ball, with vanishing boundary values -/

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- Extension of `W^{1,p}(Ω)` into `W^{1,p}_0(V)` for a bounded open `V ⊇ Ω`. -/
theorem exists_extension_mem_w1p0 (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    ∃ (V : Opens (Ambient (n + 1))) (F : W1p volume Ω p →L[ℝ] W1p volume V p),
      Bornology.IsBounded (V : Set (Ambient (n + 1))) ∧
      (Ω : Set (Ambient (n + 1))) ⊆ (V : Set (Ambient (n + 1))) ∧
      (∀ u, F u ∈ w1p0Submodule volume V p) ∧
      ∀ u, ∀ᵐ x ∂(volume.restrict (Ω : Set (Ambient (n + 1)))),
        TauCeti.W1p.value (F u) x = TauCeti.W1p.value u x := by
  obtain ⟨R, hR⟩ := exists_ball_closure_subset' hb
  obtain ⟨ext, hext⟩ := exists_extensionL_of_hasLipschitzBoundary hb hΩ
    (Metric.isOpen_ball (x := (0 : Ambient (n + 1))) (ε := R)) hR p
  obtain ⟨V', hV'⟩ : ∃ V' : Opens (Ambient (n + 1)),
      (V' : Set (Ambient (n + 1))) = Metric.ball (0 : Ambient (n + 1)) (R + 1) :=
    ⟨⟨_, Metric.isOpen_ball⟩, rfl⟩
  have hΩV' : (Ω : Set (Ambient (n + 1))) ⊆ (V' : Set (Ambient (n + 1))) := by
    rw [hV']
    exact fun y hy => Metric.ball_subset_ball (by linarith) (hR (subset_closure hy))
  have hKV' : Metric.closedBall (0 : Ambient (n + 1)) R ⊆ (V' : Set (Ambient (n + 1))) := by
    rw [hV']
    exact Metric.closedBall_subset_ball (by linarith)
  have hV'b : Bornology.IsBounded (V' : Set (Ambient (n + 1))) := by
    rw [hV']
    exact Metric.isBounded_ball
  obtain ⟨F, hF⟩ : ∃ F : W1p volume Ω p →L[ℝ] W1p volume V' p, ∀ u : W1p volume Ω p,
      ∀ᵐ x ∂(volume.restrict (V' : Set (Ambient (n + 1)))),
        TauCeti.W1p.value (F u) x = TauCeti.W1p.value (ext u) x :=
    ⟨(w1p_restrictL (le_top : V' ≤ ⊤)).comp ext,
      fun u => w1p_value_restrictL_ae (le_top : V' ≤ ⊤) (ext u)⟩
  refine ⟨V', F, hV'b, hΩV', fun u => ?_, fun u => ?_⟩
  · refine w1p_mem_w1p0Submodule_of_isCompact hp (isCompact_closedBall (0 : Ambient (n + 1)) R)
      hKV' ?_
    filter_upwards [hF u, ae_restrict_of_ae (hext u).2] with x e1 e2 hx
    rw [e1]
    exact e2 fun h => hx (Metric.ball_subset_closedBall h)
  · have e1 : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
          (TauCeti.W1p.value (ext u) : Ambient (n + 1) → ℝ) := by
      have := w1p_value_restrictL_ae (le_top : Ω ≤ ⊤) (ext u)
      rwa [(hext u).1] at this
    have e6 := ae_restrict_of_ae_restrict_of_subset hΩV' (hF u)
    filter_upwards [e1, e6] with x a b
    exact b.trans a.symm

/-! ### Dimension one: `‖φ‖_∞ ≤ ‖φ'‖_{L¹}` -/

section DimOne

/-- The embedding `ℝ → ℝ^1`, `t ↦ t • e₀`. -/
private noncomputable abbrev dimOneIota : ℝ →L[ℝ] Ambient 1 :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private theorem dimOneIota_apply (t : ℝ) : dimOneIota t = EuclideanSpace.single (0 : Fin 1) t := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [ContinuousLinearMap.toSpanSingleton_apply]

private theorem norm_dimOneIota (t : ℝ) : ‖dimOneIota t‖ = ‖t‖ := by
  rw [dimOneIota_apply]
  simp

private theorem isometry_dimOneIota : Isometry (⇑dimOneIota) :=
  AddMonoidHomClass.isometry_of_norm _ norm_dimOneIota

private theorem measurePreserving_dimOneIota : MeasurePreserving (⇑dimOneIota) volume volume := by
  have h := (PiLp.volume_preserving_toLp (Fin 1)).comp
    (MeasurePreserving.symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (volume_preserving_funUnique (Fin 1) ℝ))
  convert h using 1
  funext t
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp

private theorem isClosedEmbedding_dimOneIota : Topology.IsClosedEmbedding (⇑dimOneIota) :=
  isometry_dimOneIota.isClosedEmbedding

/-- The sup of a `C¹` compactly supported function on `ℝ^1` is bounded by the `L¹` norm of its
derivative. -/
private theorem enorm_le_lintegral_fderiv_dim_one {φ : Ambient 1 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (x : Ambient 1) :
    ‖φ x‖ₑ ≤ ∫⁻ z, ‖fderiv ℝ φ z‖ₑ := by
  set ι : ℝ →L[ℝ] Ambient 1 := dimOneIota with hι
  have hψd : ContDiff ℝ 1 (φ ∘ ι) := hφ.comp ι.contDiff
  have hψc : HasCompactSupport (φ ∘ ι) := hc.comp_isClosedEmbedding isClosedEmbedding_dimOneIota
  have hnorm : ‖ι 1‖ = 1 := by
    rw [hι, norm_dimOneIota]
    simp
  have hder : ∀ t, ‖deriv (φ ∘ ι) t‖ₑ ≤ ‖fderiv ℝ φ (ι t)‖ₑ := by
    intro t
    have h1 : HasDerivAt (φ ∘ ι) (fderiv ℝ φ (ι t) (ι 1)) t :=
      ((hφ.differentiable one_ne_zero (ι t)).hasFDerivAt).comp_hasDerivAt t ι.hasDerivAt
    rw [h1.deriv]
    refine enorm_le_iff_norm_le.2 ?_
    calc ‖fderiv ℝ φ (ι t) (ι 1)‖ ≤ ‖fderiv ℝ φ (ι t)‖ * ‖ι 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ φ (ι t)‖ := by rw [hnorm, mul_one]
  have hx : ι (x 0) = x := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [hι]
  calc ‖φ x‖ₑ = ‖(φ ∘ ι) (x 0)‖ₑ := by rw [Function.comp_apply, hx]
    _ ≤ ∫⁻ y in Set.Iic (x 0), ‖deriv (φ ∘ ι) y‖ₑ :=
        HasCompactSupport.enorm_le_lintegral_Ici_deriv hψd hψc (x 0)
    _ ≤ ∫⁻ y, ‖deriv (φ ∘ ι) y‖ₑ := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ y, ‖fderiv ℝ φ (ι y)‖ₑ := lintegral_mono hder
    _ = ∫⁻ z, ‖fderiv ℝ φ z‖ₑ :=
        measurePreserving_dimOneIota.lintegral_comp_emb
          isClosedEmbedding_dimOneIota.measurableEmbedding (fun z => ‖fderiv ℝ φ z‖ₑ)

/-- An `L^q` bound for a `C¹` function on `ℝ^1` vanishing outside a ball, by its `L¹`-gradient. -/
private theorem eLpNorm_le_mul_eLpNorm_fderiv_dim_one {φ : Ambient 1 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) {R : ℝ} (hR : ∀ x : Ambient 1, R ≤ ‖x‖ → φ x = 0)
    (q : ℝ≥0∞) :
    eLpNorm φ q volume ≤
      volume (ball (0 : Ambient 1) R) ^ q.toReal⁻¹ * eLpNorm (fderiv ℝ φ) 1 volume := by
  have hsupp : Function.support φ ⊆ ball (0 : Ambient 1) R := by
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra h
    exact hx (hR x (not_lt.1 h))
  rw [← eLpNorm_restrict_eq_of_support_subset hφ.continuous.aestronglyMeasurable hsupp]
  have hsup : ∀ᵐ x ∂(volume.restrict (ball (0 : Ambient 1) R)),
      ‖φ x‖ₑ ≤ eLpNorm (fderiv ℝ φ) 1 volume := Filter.Eventually.of_forall fun x => by
    rw [eLpNorm_one_eq_lintegral_enorm (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    exact enorm_le_lintegral_fderiv_dim_one hφ hc x
  have h := eLpNorm_le_of_ae_enorm_bound (p := q) hφ.continuous.aestronglyMeasurable hsup
  rw [Measure.restrict_apply_univ, smul_eq_mul, mul_comm] at h
  exact h

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- Sobolev embedding `W^{1,1}(Ω) ⊆ L^q(Ω)` for every finite `q` when `Ω ⊆ ℝ^1`. -/
theorem exists_eLpNorm_value_le_enorm_dim_one {Ω : Opens (Ambient 1)}
    (hb : Bornology.IsBounded (Ω : Set (Ambient 1)))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient 1))) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω 1,
      eLpNorm (TauCeti.W1p.value u : Ambient 1 → ℝ) q (volume.restrict (Ω : Set (Ambient 1))) ≤
        C * ‖u‖ₑ := by
  obtain ⟨V, F, hVb, hΩV, hFmem, hFval⟩ :=
    exists_extension_mem_w1p0 (p := 1) hb hΩ ENNReal.one_ne_top
  obtain ⟨R, hR⟩ := hVb.subset_ball (0 : Ambient 1)
  set C0 : ℝ≥0∞ := volume (ball (0 : Ambient 1) R) ^ q.toReal⁻¹ with hC0
  have hC0t : C0 ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) measure_ball_lt_top.ne
  have hV : ∀ w : W1p volume V 1, w ∈ w1p0Submodule volume V 1 →
      eLpNorm (TauCeti.W1p.value w : Ambient 1 → ℝ) q (volume.restrict (V : Set (Ambient 1))) ≤
        C0 * ‖TauCeti.W1p.gradient w‖ₑ := by
    intro w hw
    have h := TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction (mu := volume) (Omega := V)
      (p := 1) (q := q) (C := C0.toNNReal) (fun phi => by
        rw [ENNReal.coe_toNNReal hC0t]
        have hφ : ContDiff ℝ 1 (phi : Ambient 1 → ℝ) := phi.contDiff.of_le (by simp)
        exact eLpNorm_le_mul_eLpNorm_fderiv_dim_one (R := R) hφ phi.hasCompactSupport
          (fun x hx => by
            by_contra hne
            have hxV : x ∈ (V : Set (Ambient 1)) := phi.tsupport_subset (subset_tsupport _ hne)
            have := hR hxV
            rw [mem_ball_zero_iff] at this
            linarith) q) hw
    rwa [ENNReal.coe_toNNReal hC0t] at h
  refine ⟨C0 * ‖F‖ₑ, ENNReal.mul_ne_top hC0t enorm_ne_top, fun u => ?_⟩
  have hFu : (TauCeti.W1p.value (F u) : Ambient 1 → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient 1))] (TauCeti.W1p.value u : Ambient 1 → ℝ) := hFval u
  calc eLpNorm (TauCeti.W1p.value u : Ambient 1 → ℝ) q
        (volume.restrict (Ω : Set (Ambient 1)))
      = eLpNorm (TauCeti.W1p.value (F u) : Ambient 1 → ℝ) q
        (volume.restrict (Ω : Set (Ambient 1))) := eLpNorm_congr_ae hFu.symm
    _ ≤ eLpNorm (TauCeti.W1p.value (F u) : Ambient 1 → ℝ) q
        (volume.restrict (V : Set (Ambient 1))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hΩV le_rfl)
    _ ≤ C0 * ‖TauCeti.W1p.gradient (F u)‖ₑ := hV _ (hFmem u)
    _ ≤ C0 * ‖F u‖ₑ := by
        gcongr
        exact enorm_le_iff_norm_le.2 (TauCeti.W1p.norm_gradient_le _)
    _ ≤ C0 * (‖F‖ₑ * ‖u‖ₑ) := by gcongr; exact F.le_opENorm u
    _ = _ := (mul_assoc _ _ _).symm

end DimOne

/-! ### The embedding theorem -/

set_option maxHeartbeats 4000000 in
-- the statement and proof involve large instance unification problems
/-- The embedding for `n = 0`, i.e. `Ω ⊆ ℝ`: lower the exponent to `1`. -/
theorem exists_eLpNorm_value_le_enorm_of_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hn : n = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  subst hn
  obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_value_le_enorm_dim_one (Ω := Ω) hb hΩ q
  obtain ⟨K, hK, hKf⟩ := exists_enorm_ofExponentLE_le (Ω := Ω) hb (r := 1) hp hp1
  refine ⟨C * K, ENNReal.mul_ne_top hC hK, fun u => ?_⟩
  have e := eLpNorm_congr_ae (p := q)
    (μ := volume.restrict (Ω : Set (Ambient (0 + 1))))
    (TauCeti.W1p.value_ofExponentLE_ae hp1 u).symm
  have h1 := hCf (TauCeti.W1p.ofExponentLE hp1 u)
  have h2 := hKf u
  calc _ = _ := e
    _ ≤ C * ‖TauCeti.W1p.ofExponentLE hp1 u‖ₑ := h1
    _ ≤ C * (K * ‖u‖ₑ) := mul_le_mul' le_rfl h2
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 4000000 in
-- the statement and proof involve large instance unification problems
/-- The embedding for `n ≥ 1`: lower the exponent to `r ≤ p`, `r < n + 1`, `q ≤ r⋆`. -/
theorem exists_eLpNorm_value_le_enorm_of_pos
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    (hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (hn : 0 < n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  have := isFiniteMeasure_restrict_of_isBounded hb
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hd2 : (2 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
    have : 2 ≤ n + 1 := by omega
    exact_mod_cast this
  have hdinv : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < 1 := by
    calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 hd2
      _ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  have hd0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_two hd2)
  have hdinv0 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hd0
  have hqinv : 0 < q⁻¹ := ENNReal.inv_pos.2 hq
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0∞, t = min (q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) 1 := ⟨_, rfl⟩
  have hta : t ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by rw [ht]; exact min_le_left _ _
  have ht1 : t ≤ 1 := by rw [ht]; exact min_le_right _ _
  have hdt : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < t := by
    rw [ht]
    refine lt_min ?_ hdinv
    exact (ENNReal.lt_add_right hdinv0 hqinv.ne').trans_eq (add_comm _ _)
  have ht0 : t ≠ 0 := (lt_of_le_of_lt zero_le hdt).ne'
  have hpt : p⁻¹ ≤ t := by rw [ht]; exact le_min hpq (ENNReal.inv_le_one.2 hp1)
  have hr1 : 1 ≤ t⁻¹ := ENNReal.one_le_inv.2 ht1
  have hrp : t⁻¹ ≤ p := by
    calc t⁻¹ ≤ (p⁻¹)⁻¹ := ENNReal.inv_le_inv.2 hpt
      _ = p := inv_inv p
  have : Fact (1 ≤ t⁻¹) := ⟨hr1⟩
  have hs0 : t - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := (tsub_pos_of_lt hdt).ne'
  have hstop : (t - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hs0
  have hexp : ((t - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)⁻¹)⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = (t⁻¹)⁻¹ := by
    rw [inv_inv, inv_inv]
    exact tsub_add_cancel_of_le hdt.le
  have hqs : q ≤ (t - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)⁻¹ := by
    refine ENNReal.inv_le_inv.1 ?_
    rw [inv_inv]
    exact tsub_le_iff_right.2 hta
  obtain ⟨C, hC, hCf⟩ := exists_eLpNorm_le_of_hasLipschitzBoundary hb hΩ (p := t⁻¹) hstop hexp
  obtain ⟨K, hK, hKf⟩ := exists_enorm_ofExponentLE_le (Ω := Ω) hb hp hrp
  obtain ⟨H, hH, hHf⟩ := exists_eLpNorm_le_mul_eLpNorm
    (μ := volume.restrict (Ω : Set (Ambient (n + 1)))) (F := ℝ)
    (lt_of_lt_of_le one_pos hq1) hstop hqs
  refine ⟨H * (C * K), ENNReal.mul_ne_top hH (ENNReal.mul_ne_top hC hK), fun u => ?_⟩
  have h1 := hCf (TauCeti.W1p.ofExponentLE hrp u)
  have h2 := hKf u
  have h3 := hHf (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
  have e := eLpNorm_congr_ae (p := (t - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)⁻¹)
    (μ := volume.restrict (Ω : Set (Ambient (n + 1))))
    (TauCeti.W1p.value_ofExponentLE_ae hrp u)
  rw [e] at h1
  calc _ ≤ _ := h3
    _ ≤ H * (C * ‖TauCeti.W1p.ofExponentLE hrp u‖ₑ) := mul_le_mul' le_rfl h1
    _ ≤ H * (C * (K * ‖u‖ₑ)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)
    _ = _ := by rw [mul_assoc, mul_assoc]

/-- **Sobolev embedding** on a bounded Lipschitz domain, for `1 ≤ p < ∞`, `1 ≤ q < ∞` and
`1 / p ≤ 1 / q + 1 / (n + 1)`: `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem exists_eLpNorm_value_le_enorm
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    (hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
        (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact exists_eLpNorm_value_le_enorm_of_eq_zero hb hΩ hp hn
  · exact exists_eLpNorm_value_le_enorm_of_pos hb hΩ hp hq1 hq hpq hn

end AnalysisBase.Sobolev
