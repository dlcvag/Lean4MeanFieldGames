/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceCompact
import AnalysisBase.Lp.VectorWeakCompactness
import AnalysisBase.Lp.Reflexive
import AnalysisBase.BoundedVariation.BoxBVCompactnessLimit

/-!
# Weak limits of the gradients and of the sources (packet P9, paper 1933–1942, step E10)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

`weak_limits`: on a further subsequence of the one of `compact_limit`, the gradients `∇v_k`
converge weakly in `L^r(Q_T; ℝᴺ)` to a class `G` that is the gradient `g` of the BV limit
(identification by the weights of `L^{r'}`), and the sources `α_k` converge weakly in `L^{q'}` to
a class `A` (reflexivity of `L^{q'}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.BoundedVariation

namespace GomesRicciardiChallenge

/-- Weak convergence against the dual is convergence in the weak topology. -/
theorem tendsto_toWeakSpace_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E}
    (h : ∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    Tendsto (fun n => toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ E).flip)
    fun _ _ h => ?_).mpr h
  by_contra hne
  obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
  exact hf (DFunLike.congr_fun h f)

section Weak

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- **Weak limits** (E10): see the file header. -/
theorem weak_limits [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (conjExp q))]
    (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hLH : LateralHolder a b T H uT q) (E : ℝ)
    {v : ℕ → C1Cyl a b T} (hv : ∀ k, v k ∈ termSet a b T uT)
    (hE : ∀ k, primalI f H m0 j (v k) ≤ E) :
    ∃ (φ : ℕ → ℕ) (vb : SpaceTime (n + 1) → ℝ) (g : SpaceTime (n + 1) → Point (n + 1))
      (τ : SignedMeasure (SpaceTime (n + 1))) (v0 vEnd : Point (n + 1) → ℝ)
      (vLat : SpaceTime (n + 1) → ℝ)
      (G : Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r) (cylMeasure a b T))
      (A : Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)),
      StrictMono φ ∧ HasBoxBV a b T vb g τ v0 vEnd vLat ∧
      Tendsto (fun m => ∫ z, |(v (φ m)).val z - vb z| ∂(cylMeasure a b T)) atTop (𝓝 0) ∧
      (∀ (i : Fin (n + 1)) (w : SpaceTime (n + 1) → ℝ),
        MemLp w (ENNReal.conjExponent (ENNReal.ofReal r)) (cylMeasure a b T) →
        Tendsto (fun m => ∫ z, (v (φ m)).grad z i * w z ∂(cylMeasure a b T)) atTop
          (𝓝 (∫ z, g z i * w z ∂(cylMeasure a b T)))) ∧
      (∀ f' : Point (n + 1) → ℝ, ContDiff ℝ 1 f' → (∀ y ∈ Icc a b, 0 ≤ f' y) →
        (∫ x, vEnd x * f' x ∂(boxMeasure a b)) ≤ ∫ x, uT x * f' x ∂(boxMeasure a b)) ∧
      (∀ᵐ z ∂(cylMeasure a b T), G z = WithLp.toLp 2 (g z)) ∧
      (∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r)
          (cylMeasure a b T)),
        Tendsto (fun m => ℓ ((memLp_grad_toLp (v (φ m)) r).toLp _)) atTop (𝓝 (ℓ G))) ∧
      (∀ ℓ : StrongDual ℝ (Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)),
        Tendsto (fun m => ℓ ((clipSrc_memLp hp (v (φ m))).toLp _)) atTop (𝓝 (ℓ A))) := by
  classical
  have hr := hp.r_gt
  have hq' := one_lt_conjExp hp.q_gt
  obtain ⟨φ1, vb, g, τ, v0, vEnd, vLat, hφ1, hbv, hL1, hgw, hterm⟩ :=
    compact_limit hp hpos hLH E hv hE
  obtain ⟨K, hK⟩ := smooth_bounds_grad hp hpos hLH E
  obtain ⟨K1, hK1⟩ := smooth_bounds hp hpos hLH E
  set μ := cylMeasure a b T with hμ
  set p : ENNReal := ENNReal.ofReal r with hpdef
  have hp1 : 1 < p := by rw [hpdef]; exact (ENNReal.one_lt_ofReal).2 hr
  have hp_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK0 : 0 ≤ K := (integral_nonneg fun z => Real.rpow_nonneg (Real.sqrt_nonneg _) _).trans
    (hK (v 0) (hv 0) (hE 0)).1
  -- the gradients, as elements of `L^r(Q_T; ℝᴺ)`
  set Gk : ℕ → Lp (EuclideanSpace ℝ (Fin (n + 1))) p μ :=
    fun m => (memLp_grad_toLp (v (φ1 m)) r).toLp _ with hGk
  have hGkb : Bornology.IsBounded (Set.range Gk) := by
    refine (isBounded_iff_forall_norm_le).2 ⟨K ^ r⁻¹, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [hGk, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hK0 _)
      (eLpNorm_grad_toLp_le hr (v (φ1 m)) (hK (v (φ1 m)) (hv _) (hE _)).1)
  obtain ⟨G, φ2, hφ2, hGw⟩ :=
    AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp_vector (μ := μ) hp1 hp_top hGkb
  -- identification of `G` with the gradient `g` of the limit
  have hGi : ∀ i : Fin (n + 1), ∀ᵐ z ∂μ,
      ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ G) z = G z i := fun i =>
    ContinuousLinearMap.coeFn_compLpL _ G
  have hGint : ∀ i : Fin (n + 1), Integrable (fun z => G z i) μ := fun i =>
    ((Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL p μ G)).integrable hp1.le).congr
      (hGi i)
  have hid : ∀ i : Fin (n + 1), (fun z => G z i) =ᵐ[μ] fun z => g z i := by
    intro i
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => (hGint i).integrableOn)
      (fun s _ _ => (hbv.integrable_g i).integrableOn) fun s hs _ => ?_
    have hψ : MemLp (s.indicator (fun _ => (1 : ℝ))) (ENNReal.conjExponent p) μ :=
      (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
    have h1 := (hGw (AnalysisBase.BoundedVariation.coordWeightLpCLM _ hψ i))
    have h2 := (hgw i _ hψ).comp (hφ2.tendsto_atTop)
    have h3 : ∀ m, AnalysisBase.BoundedVariation.coordWeightLpCLM _ hψ i (Gk (φ2 m)) =
        ∫ z, (v (φ1 (φ2 m))).grad z i * s.indicator (fun _ => (1 : ℝ)) z ∂μ := fun m => by
      rw [AnalysisBase.BoundedVariation.coordWeightLpCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_grad_toLp (v (φ1 (φ2 m))) r).coeFn_toLp] with z hz
      rw [hz]
    simp only [h3] at h1
    have h4 := tendsto_nhds_unique h1 h2
    rw [AnalysisBase.BoundedVariation.coordWeightLpCLM_apply] at h4
    have e : ∀ F : SpaceTime (n + 1) → ℝ,
        ∫ z, F z * s.indicator (fun _ => (1 : ℝ)) z ∂μ = ∫ z in s, F z ∂μ := by
      intro F
      rw [← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ s <;> simp [hz]
    rw [e, e] at h4
    exact h4
  have hGg : ∀ᵐ z ∂μ, G z = WithLp.toLp 2 (g z) := by
    filter_upwards [ae_all_iff.2 hid] with z hz
    ext i
    simpa using hz i
  -- the sources
  have hq1 : 1 < ENNReal.ofReal (conjExp q) := (ENNReal.one_lt_ofReal).2 hq'
  set Sk : ℕ → Lp ℝ (ENNReal.ofReal (conjExp q)) μ :=
    fun m => (clipSrc_memLp hp (v (φ1 (φ2 m)))).toLp _ with hSk
  have hSkb : Bornology.IsBounded (Set.range Sk) := by
    refine (isBounded_iff_forall_norm_le).2 ⟨max K1 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [hSk, Lp.norm_toLp]
    exact ((hK1 (v (φ1 (φ2 m))) (hv _) (hE _)).1).trans (le_max_left _ _)
  obtain ⟨A, φ3, hφ3, hAw⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive
      (AnalysisBase.Lp.reflexive_lp hq1 ENNReal.ofReal_ne_top) hSkb
  refine ⟨φ1 ∘ φ2 ∘ φ3, vb, g, τ, v0, vEnd, vLat, G, A, hφ1.comp (hφ2.comp hφ3), hbv,
    hL1.comp (hφ2.comp hφ3).tendsto_atTop, fun i w hw => (hgw i w hw).comp
    (hφ2.comp hφ3).tendsto_atTop, hterm, hGg, ?_, ?_⟩
  · exact fun ℓ => (hGw ℓ).comp hφ3.tendsto_atTop
  · exact hAw

end Weak

end GomesRicciardiChallenge
end
