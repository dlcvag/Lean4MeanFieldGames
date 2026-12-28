/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceLateralBound
import AnalysisBase.BoundedVariation.BoxBVTraces
import AnalysisBase.FunctionalAnalysis.ReflexiveGeneral

/-!
# The lateral term along the minimizing sequence (packet P9, paper 1977–1995, E14)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

The paper's route, followed step by step: `v_k` is bounded in `W^{1,1}(Q_T)`, hence in `L^{1*}`
(Sobolev, `smooth_sobolev`), and `∇v_k` in `L^r`, so `v_k` is bounded in
`L^s(0,T; W^{1,s}(Ω))`, `s = min{1*, r}` (`smooth_cylW1p_bound`); this space is reflexive (a closed
subspace of `L^s × (L^s)^N`), so a subsequence converges weakly; the functional
`z ↦ ∬ z j` is continuous on it (`tendsto_lateral_of_weak`); the weak limit is `(v̄, ∇v̄)` (the
`L¹` limit and the weak limit of the gradients), whose lateral trace is the BV lateral trace
`uLat` (`HasBoxBV.uLat_ae_eq_cylTrace`).

* `lateral_limit`: along a subsequence, `∬ j v_k → ∬ j v̄`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.BoundedVariation AnalysisBase.Sobolev.BoxSobolev

namespace GomesRicciardiChallenge

section Lateral

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- A function continuous on the closed cylinder is in every `L^p` of the cylinder. -/
theorem memLp_of_continuousOn_Icc {F : SpaceTime (n + 1) → ℝ}
    (hF : ContinuousOn F (Icc (0 : ℝ) T ×ˢ Icc a b)) (p : ENNReal) :
    MemLp F p (cylMeasure a b T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b)).exists_bound_of_continuousOn hF
  refine MemLp.of_bound (boxBV_integrable_cylinder_of_continuousOn a b T hF).aestronglyMeasurable
    M ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  exact hM z (boxBV_cylinder_subset_Icc a b T hz)

/-- Two integrable functions with the same integrals against indicators of measurable sets agree
almost everywhere. -/
theorem ae_eq_of_indicator_integrals {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {f1 f2 : α → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h : ∀ A : Set α, MeasurableSet A →
      ∫ z, f1 z * A.indicator (fun _ => (1 : ℝ)) z ∂μ =
        ∫ z, f2 z * A.indicator (fun _ => (1 : ℝ)) z ∂μ) : f1 =ᵐ[μ] f2 := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => h1.integrableOn)
    (fun s _ _ => h2.integrableOn) fun s hs _ => ?_
  have e : ∀ F : α → ℝ, ∫ z, F z * s.indicator (fun _ => (1 : ℝ)) z ∂μ = ∫ z in s, F z ∂μ := by
    intro F
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ s <;> simp [hz]
  rw [← e, ← e]
  exact h s hs

/-- **The lateral term** (E14): see the file header. -/
theorem lateral_limit [Fact (1 ≤ ENNReal.ofReal r)]
    (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hLH : LateralHolder a b T H uT q) (E : ℝ)
    {w : ℕ → C1Cyl a b T} (hw : ∀ m, w m ∈ termSet a b T uT)
    (hE : ∀ m, primalI f H m0 j (w m) ≤ E) (hjtop : MemLp j ⊤ (lateralMeasure a b T))
    {vb : SpaceTime (n + 1) → ℝ} {g : SpaceTime (n + 1) → Point (n + 1)}
    {τ : SignedMeasure (SpaceTime (n + 1))} {v0 vEnd : Point (n + 1) → ℝ}
    {vLat : SpaceTime (n + 1) → ℝ} (hbv : HasBoxBV a b T vb g τ v0 vEnd vLat)
    (hL1 : Tendsto (fun m => ∫ z, |(w m).val z - vb z| ∂(cylMeasure a b T)) atTop (𝓝 0))
    (hgw : ∀ (i : Fin (n + 1)) (ψ : SpaceTime (n + 1) → ℝ),
        MemLp ψ (ENNReal.conjExponent (ENNReal.ofReal r)) (cylMeasure a b T) →
        Tendsto (fun m => ∫ z, (w m).grad z i * ψ z ∂(cylMeasure a b T)) atTop
          (𝓝 (∫ z, g z i * ψ z ∂(cylMeasure a b T)))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun m => ∫ z, j z * (w (ψ m)).val z ∂(lateralMeasure a b T)) atTop
        (𝓝 (∫ z, j z * vLat z ∂(lateralMeasure a b T))) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  obtain ⟨B, hB⟩ := smooth_cylW1p_bound hp hpos hLH E
  set s := lateralExp n r with hs
  have hs1 := one_lt_lateralExp n hp.r_gt
  have : Fact (1 ≤ s) := ⟨hs1.le⟩
  have hstop : s ≠ ⊤ := lateralExp_ne_top n r
  set μ := AnalysisBase.Domains.boxCylinderMeasure a b T with hμ
  -- the smooth elements of `L^s(0,T; W^{1,s})`
  have hBVm : ∀ m, HasBoxBV a b T (w m).val (w m).grad
      ((cylMeasure a b T).withDensityᵥ (w m).dt) (fun x => (w m).val (0, x))
      (fun x => (w m).val (T, x)) (w m).val := fun m =>
    ((w m).isAnisoBV hab hT).toHasBoxBV
  have hmv : ∀ m, MemLp (w m).val s μ := fun m =>
    memLp_of_continuousOn_Icc (w m).continuousOn_val_Icc s
  have hmg : ∀ m i, MemLp (fun z => (w m).grad z i) s μ := fun m i =>
    memLp_of_continuousOn_Icc ((w m).continuousOn_grad_Icc i) s
  choose W hWv hWg hWl using fun m => (hBVm m).uLat_ae_eq_cylTrace hab hstop (hmv m) (hmg m)
  -- boundedness
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hbd : Bornology.IsBounded (Set.range W) := by
    refine (isBounded_iff_forall_norm_le).2 ⟨max B 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [norm_cylW1p_le_iff _ hB0]
    obtain ⟨h1, h2⟩ := hB (w m) (hw m) (hE m)
    refine ⟨?_, fun i => ?_⟩
    · rw [Lp.norm_def, eLpNorm_congr_ae (hWv m)]
      exact h1.trans (le_max_left _ _)
    · rw [Lp.norm_def, eLpNorm_congr_ae (hWg m i)]
      exact (h2 i).trans (le_max_left _ _)
  -- weak compactness
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BoxCylW1p a b T s)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
      (AnalysisBase.FunctionalAnalysis.reflexive_prod
        (X := Lp ℝ s (AnalysisBase.Domains.boxCylinderMeasure a b T))
        (Y := Fin (n + 1) → Lp ℝ s (AnalysisBase.Domains.boxCylinderMeasure a b T))
        (AnalysisBase.Lp.reflexive_lp hs1 hstop)
        (AnalysisBase.FunctionalAnalysis.reflexive_pi
          (E := fun _ : Fin (n + 1) =>
            Lp ℝ s (AnalysisBase.Domains.boxCylinderMeasure a b T)) fun _ =>
            AnalysisBase.Lp.reflexive_lp hs1 hstop))
      (cylSpatialGraph a b T s) (cylSpatialGraph_closed a b T s)
  obtain ⟨W', ψ, hψ, hWw⟩ :=
    AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive hrefl hbd
  -- identification of the weak limit
  have hwu : ∀ m, Integrable (w m).val μ := fun m => (hBVm m).integrable_u
  have hv : ⇑(cylValue W') =ᵐ[μ] vb := by
    refine ae_eq_of_indicator_integrals ((Lp.memLp _).integrable hs1.le) hbv.integrable_u
      fun A hA => ?_
    have hψA : MemLp (A.indicator (fun _ => (1 : ℝ))) ⊤ μ :=
      (memLp_top_const (1 : ℝ)).indicator hA.nullMeasurableSet
    have h1 : Tendsto (fun m => lpPairingTop μ hψA (cylValue (W (ψ m)))) atTop
        (𝓝 (lpPairingTop μ hψA (cylValue W'))) := hWw ((lpPairingTop μ hψA).comp cylValue)
    simp only [lpPairingTop_apply] at h1
    have h2 := (tendsto_integral_mul_of_L1 hwu hbv.integrable_u
      hψA.aestronglyMeasurable (M := 1) (Eventually.of_forall fun z => by
        by_cases hz : z ∈ A <;> simp [hz]) hL1).comp hψ.tendsto_atTop
    refine tendsto_nhds_unique (h1.congr fun m => integral_congr_ae ?_) h2
    filter_upwards [hWv (ψ m)] with z hz
    rw [hz]
  have hg : ∀ i, (fun z => (cylGradient i W') z) =ᵐ[μ] fun z => g z i := by
    intro i
    refine ae_eq_of_indicator_integrals ((Lp.memLp _).integrable hs1.le)
      (hbv.integrable_g i) fun A hA => ?_
    have hψA : MemLp (A.indicator (fun _ => (1 : ℝ))) ⊤ μ :=
      (memLp_top_const (1 : ℝ)).indicator hA.nullMeasurableSet
    have h1 : Tendsto (fun m => lpPairingTop μ hψA (cylGradient i (W (ψ m)))) atTop
        (𝓝 (lpPairingTop μ hψA (cylGradient i W'))) :=
      hWw ((lpPairingTop μ hψA).comp (cylGradient i))
    simp only [lpPairingTop_apply] at h1
    have hψB : MemLp (A.indicator (fun _ => (1 : ℝ))) (ENNReal.conjExponent (ENNReal.ofReal r)) μ :=
      (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
    have h2 := (hgw i _ hψB).comp hψ.tendsto_atTop
    refine tendsto_nhds_unique (h1.congr fun m => integral_congr_ae ?_) h2
    filter_upwards [hWg (ψ m) i] with z hz
    rw [hz]
  -- the lateral trace of the limit
  have hvmem : MemLp vb s μ := (Lp.memLp (cylValue W')).ae_eq hv
  have hgmem : ∀ i, MemLp (fun z => g z i) s μ := fun i =>
    (Lp.memLp (cylGradient i W')).ae_eq (hg i)
  obtain ⟨W'', hW''v, hW''g, hvLat⟩ := hbv.uLat_ae_eq_cylTrace hab hstop hvmem hgmem
  have hWeq : W'' = W' := by
    refine Subtype.ext (Prod.ext (Lp.ext ?_) (funext fun i => Lp.ext ?_))
    · exact hW''v.trans hv.symm
    · exact (hW''g i).trans (hg i).symm
  subst hWeq
  have hlim := tendsto_lateral_of_weak hab T hstop hjtop (u := fun m => W (ψ m)) hWw
  refine ⟨ψ, hψ, ?_⟩
  have e1 : ∀ m, ∫ z, j z * (w (ψ m)).val z ∂(lateralMeasure a b T) =
      ∫ z, cylTrace hab T hstop (W (ψ m)) z * j z
        ∂(AnalysisBase.Domains.boxLateralMeasure a b T) := fun m => by
    refine integral_congr_ae ?_
    filter_upwards [hWl (ψ m)] with z hz
    rw [mul_comm, ← hz]
  have e2 : ∫ z, j z * vLat z ∂(lateralMeasure a b T) =
      ∫ z, cylTrace hab T hstop W'' z * j z ∂(AnalysisBase.Domains.boxLateralMeasure a b T) := by
    refine integral_congr_ae ?_
    filter_upwards [hvLat] with z hz
    rw [mul_comm, ← hz]
  rw [e2]
  exact hlim.congr fun m => (e1 m).symm

end Lateral

end GomesRicciardiChallenge
end
