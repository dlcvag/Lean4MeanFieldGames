/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.BoundaryHolderSmooth
import Papers.GomesRicciardi2026.RecoveryLemmaLimit

/-!
# `BoundaryHolder`, step (b4): the `L^{q'}` norm of the mollified source on the enlarged slab

Record: `docs/proposals/GR-BOUNDARY-HOLDER.md`.

* `eLpNorm_foldFun_cyl`: `‖f ∘ (id × fold)‖_{L^p((0,T')×U)} = (3^N)^{1/p} ‖f‖_{L^p((0,T')×Ω)}`
  (the pushforward `map_prodMap_boxFold` of the library);
* `tendsto_scaled_set`: the bump-kernel mollifications (shifted by `(2ε_n, 0)`) of a function in
  `L^p(ℝ × ℝᴺ)` converge to it in `L^p` of *any* set (`tendsto_scaled` is for the cylinder only);
* `mollA_norm_bound`: for the scales `ε_n → 0`, eventually
  `‖ᾱ⋆ρ_{ε_n} + ω(ε_n)‖_{L^{q'}((0,T)×V)} ≤ (3^N)^{1/q'} ‖α‖_{L^{q'}(Q_T)} + 1`, uniformly in
the pair
  except through `‖α‖`: the index from which it holds depends on the pair.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026
open scoped ContDiff ENNReal
open AnalysisBase.Domains (boxFold boxFoldSign boxInterfaces expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ}

section Norm

variable {a b : Point N} {T T' ε : ℝ}

/-- **`L^p` norm under the fold**: `‖f ∘ (id × fold)‖_{L^p((0,T')×U)} =
(3^N)^{1/p} ‖f‖_{L^p((0,T')×Ω)}`, `p ≠ ∞`. -/
theorem eLpNorm_foldFun_cyl (hab : ∀ i, a i < b i) {f : SpaceTime N → ℝ} {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f (cylMeasure a b T')) :
    eLpNorm (foldFun a b f) p (cylMeasure (expLo a b) (expHi a b) T') =
      ((3 : ℝ≥0∞) ^ N) ^ (1 / p).toReal * eLpNorm f p (cylMeasure a b T') := by
  have hab' : a ≤ b := fun i => (hab i).le
  have hcyl : cylMeasure (expLo a b) (expHi a b) T' =
      (volume.restrict (Ioo 0 T')).prod (volume.restrict (expandedBox a b)) :=
    cylMeasure_eq_timeProd _ _ _
  have hcyl' : cylMeasure a b T' =
      (volume.restrict (Ioo 0 T')).prod (AnalysisBase.Domains.boxMeasure a b) :=
    cylMeasure_eq_timeProd _ _ _
  have hf' : AEStronglyMeasurable f ((volume.restrict (Ioo 0 T')).prod
      (AnalysisBase.Domains.boxMeasure a b)) := by rw [← hcyl']; exact hf
  rw [hcyl, hcyl']
  set μ : Measure ℝ := volume.restrict (Ioo 0 T') with hμ
  have hmap := AnalysisBase.Domains.map_prodMap_boxFold hab' μ
  have hmeas : Measurable (Prod.map (id : ℝ → ℝ) (boxFold a b)) :=
    measurable_id.prodMap (AnalysisBase.Domains.measurable_boxFold hab')
  have hg : AEStronglyMeasurable f ((μ.prod (volume.restrict (expandedBox a b))).map
      (Prod.map (id : ℝ → ℝ) (boxFold a b))) := by
    rw [hmap]; exact hf'.smul_measure _
  have h1 := eLpNorm_map_measure (p := p) hg hmeas.aemeasurable
  rw [hmap, eLpNorm_smul_measure_of_ne_top hp f _ hf'] at h1
  have h2 : foldFun a b f = f ∘ Prod.map (id : ℝ → ℝ) (boxFold a b) := rfl
  rw [h2, ← h1, smul_eq_mul]

/-- The bump-kernel mollifications of a fixed `L^p` function, shifted by `(2ε_n, 0)`, converge in
`L^p` of any set (the version of `tendsto_scaled` for an arbitrary set `S`). -/
theorem tendsto_scaled_set {p : ENNReal} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) {F : SpaceTime N → ℝ}
    (hF : MemLp F p volume) (S : Set (SpaceTime N)) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => moll
      (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (ε n) (hε n)) F
        (z + ((2 * ε n, 0) : SpaceTime N)) - F z) p (volume.restrict S)) atTop (𝓝 0) := by
  have hK := fun n => isKernel_bumpKernel (N := N) (ε n) (hε n)
  refine tendsto_moll_restrict hp1 hpt hF (S := S) (u := F)
    (Eventually.of_forall fun z => rfl)
    (fun n => (hK n).smooth) (fun n => ((hK n).tsupport_sub.trans
      (Metric.closedBall_subset_closedBall (hε1 n)))) (fun n => (hK n).integral_one)
    (fun n => (hK n).nonneg) (h := fun n => ((2 * ε n, 0) : SpaceTime N)) ?_ (w := fun n z => moll
      (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (ε n) (hε n)) F
        (z + ((2 * ε n, 0) : SpaceTime N))) (fun n => Eventually.of_forall fun z => rfl)
  have hc : Continuous (fun x : ℝ => ((2 * x, (0 : Point N)) : SpaceTime N)) :=
    (continuous_const.mul continuous_id).prodMk continuous_const
  have h2 : Tendsto (fun n => ((2 * ε n, (0 : Point N)) : SpaceTime N)) atTop
      (𝓝 ((2 * 0, (0 : Point N)) : SpaceTime N)) := (hc.tendsto 0).comp hε0
  rw [show ((2 * 0, (0 : Point N)) : SpaceTime N) = 0 by simp [Prod.ext_iff]] at h2
  exact h2

/-- The real number `((3^N)^{1/q'})`, the constant of the fold in `L^{q'}`. -/
def foldConst (N : ℕ) (q : ℝ) : ℝ := ((3 : ℝ) ^ N) ^ (1 / conjExp q)

theorem foldConst_nonneg (N : ℕ) (q : ℝ) : 0 ≤ foldConst N q :=
  Real.rpow_nonneg (by positivity) _

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

/-- `1/P.toReal = 1/q'` and the real value of the fold constant. -/
theorem toReal_foldConst (hq : 1 < q) :
    (((3 : ℝ≥0∞) ^ N) ^ (1 / ENNReal.ofReal (conjExp q)).toReal).toReal = foldConst N q := by
  have hP := conjExp_pos hq
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_pow]
  simp only [ENNReal.toReal_ofNat, foldConst]
  congr 2
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hP.le]
  simp

/-- **The norm of the mollified source on the enlarged slab.** For scales `ε_n → 0`,
eventually `‖mollA_n + ω(ε_n)‖_{L^{q'}((0,T)×V)} ≤ (3^N)^{1/q'} ‖α‖_{L^{q'}(Q_T)} + 1`. -/
theorem mollA_norm_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {CH θ ς : ℝ} (hθ : 0 < θ) (hς : 0 < ς) (hθς : θ * ((N : ℝ) + 1) < r * ς)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {ε : ℕ → ℝ} (hCH : 0 ≤ CH)
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1))
    (hε0 : Tendsto ε atTop (𝓝 0)) {m : ℝ} (hm : 0 < m) (hmab : ∀ i, m ≤ b i - a i) :
    ∀ᶠ n in atTop,
      (eLpNorm (fun z => mollA a b T (ε n) (hε n) d z +
          omegaBound a b T (ε n) lam uT d CH θ ς r) (ENNReal.ofReal (conjExp q))
        (volume.restrict (Ioo 0 T ×ˢ enlargedBox a b))).toReal ≤
      foldConst N q * (eLpNorm d.α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal + 1 := by
  have hab := hp.box_nondeg
  have hq := hp.q_gt
  have hr := hp.r_gt
  have hr0 : 0 < r := by linarith
  set P : ℝ≥0∞ := ENNReal.ofReal (conjExp q) with hPdef
  have hP1 : 1 ≤ P := ENNReal.one_le_ofReal.mpr (one_lt_conjExp hq).le
  have hPt : P ≠ ⊤ := ENNReal.ofReal_ne_top
  have hP0 : P ≠ 0 := (zero_lt_one.trans_le hP1).ne'
  set SV : Set (SpaceTime N) := Ioo 0 T ×ˢ enlargedBox a b with hSV
  have hSVm : MeasurableSet SV := measurableSet_Ioo.prod (isOpen_boxOpen _ _).measurableSet
  set μS := (volume : Measure (SpaceTime N)).restrict SV with hμS
  have hrec := recovery_step_one hp hHe hd (δ := 4) (by norm_num) hlam
  set F : SpaceTime N → ℝ := (cylinder (expLo a b) (expHi a b) (T + 4)).indicator (extA a b T d)
    with hFdef
  have hF : MemLp F P volume := by
    rw [hFdef, memLp_indicator_iff_restrict (measurableSet_cylinder _ _ _).nullMeasurableSet]
    exact hrec.alpha_mem
  have hSVfin : (volume : Measure (SpaceTime N)) SV < ⊤ := by
    have hK : IsCompact (Icc 0 T ×ˢ Icc (fun i => a i - (b i - a i) / 2)
        (fun i => b i + (b i - a i) / 2) : Set (SpaceTime N)) := isCompact_Icc.prod isCompact_Icc
    refine lt_of_le_of_lt (measure_mono ?_) hK.measure_lt_top
    exact prod_mono Ioo_subset_Icc_self (AnalysisBase.Domains.boxOpen_subset_Icc _ _)
  -- (1) the convergence of the mollifications of `F`
  have hconv := tendsto_scaled_set hP1 hPt hF SV hε hε1 hε0
  -- (2) the constant `ω(ε_n) → 0`
  have hγ : 0 < ς - θ * ((N : ℝ) + 1) / r := by
    have : θ * ((N : ℝ) + 1) / r < ς := by rw [div_lt_iff₀ hr0]; linarith
    linarith
  have hω0 : Tendsto (fun n => omegaBound a b T (ε n) lam uT d CH θ ς r) atTop (𝓝 0) := by
    set Kb : ℝ := CH * Real.sqrt N ^ ς *
      AnalysisBase.Lp.bumpConst (volume : Measure (SpaceTime N)) ^ (θ / r) *
      (∫ w, (1 + vnorm (extG a b T uT d w)) ^ r
        ∂(cylMeasure (expLo a b) (expHi a b) (T + 4))) ^ (θ / r) with hKb
    have hlim : Tendsto (fun n => Kb * ε n ^ (ς - θ * ((N : ℝ) + 1) / r)) atTop (𝓝 0) := by
      have := (hε0.rpow_const (Or.inr hγ.le)).const_mul Kb
      simpa [Real.zero_rpow hγ.ne'] using this
    refine squeeze_zero (fun n => (omegaBound_le hp hHe hd hlam hCH hθ (hε n)
      (scale_le_one (hε1 n))).1) (fun n => ?_) hlim
    refine (omegaBound_le hp hHe hd hlam hCH hθ (hε n) (scale_le_one (hε1 n))).2.trans
      (le_of_eq ?_)
    simp only [hKb]; ring
  have hcfin : (volume : Measure (SpaceTime N)) SV ^ (1 / P.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hSVfin.ne
  have hωn : Tendsto (fun n => eLpNorm (fun _ : SpaceTime N =>
      omegaBound a b T (ε n) lam uT d CH θ ς r) P μS) atTop (𝓝 0) := by
    have h1 : ∀ n, eLpNorm (fun _ : SpaceTime N => omegaBound a b T (ε n) lam uT d CH θ ς r) P μS =
        ENNReal.ofReal (omegaBound a b T (ε n) lam uT d CH θ ς r) *
          (volume SV) ^ (1 / P.toReal) :=
      fun n => by
        rw [eLpNorm_const' _ hP0 hPt, Real.enorm_of_nonneg
          (omegaBound_le hp hHe hd hlam hCH hθ (hε n) (scale_le_one (hε1 n))).1, hμS,
          Measure.restrict_apply_univ]
    simp_rw [h1]
    have h2 : Tendsto (fun n => ENNReal.ofReal (omegaBound a b T (ε n) lam uT d CH θ ς r)) atTop
        (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hω0
      simpa using this
    have := ENNReal.Tendsto.mul_const h2 (Or.inr hcfin)
    simpa using this
  -- (3) the sum is eventually below `1`
  have hsum := hconv.add hωn
  rw [add_zero] at hsum
  have hev := hsum.eventually (gt_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ n in atTop, ε n < m / 2 := hε0.eventually (gt_mem_nhds (by positivity))
  -- (5) the norm of `F` on the slab
  have hFn : eLpNorm F P μS ≤ ((3 : ℝ≥0∞) ^ N) ^ (1 / P).toReal *
      eLpNorm d.α P (cylMeasure a b T) := by
    have hae : F =ᵐ[μS] foldFun a b d.α := by
      refine (ae_restrict_iff' hSVm).2 (Eventually.of_forall fun z hz => ?_)
      have hzc : z ∈ cylinder (expLo a b) (expHi a b) (T + 4) :=
        ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, enlargedBox_subset_expanded hab hz.2⟩
      simp [hFdef, Set.indicator_of_mem hzc, extA, foldFun, glueAlpha, hz.1.2]
    rw [eLpNorm_congr_ae hae]
    have hsub : SV ⊆ cylinder (expLo a b) (expHi a b) T := fun z hz =>
      ⟨hz.1, enlargedBox_subset_expanded hab hz.2⟩
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (le_of_eq ?_)
    exact eLpNorm_foldFun_cyl hab hPt hd.alpha_mem.aestronglyMeasurable
  filter_upwards [hev, hev2] with n hn hn2
  have hε2 : ∀ i, 2 * ε n ≤ b i - a i := fun i => by linarith [hmab i]
  -- the mollification equals that of `F` on the slab
  have hmoll : ∀ z ∈ SV, mollA a b T (ε n) (hε n) d z = moll
      (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (ε n) (hε n)) F
      (z + ((2 * ε n, 0) : SpaceTime N)) := by
    intro z hz
    have hK := isKernel_bumpKernel (N := N) (ε n) (hε n)
    have hball := ball_subset_extension_V (hε n) hε2 hz.1 hz.2
    have hball' : Metric.closedBall (z + ((2 * ε n, 0) : SpaceTime N)) (ε n) ⊆
        cylinder (expLo a b) (expHi a b) (T + 4) := hball.trans (fun w hw =>
      ⟨⟨hw.1.1, by linarith [hw.1.2, scale_le_one (hε1 n)]⟩, hw.2⟩)
    exact moll_indicator_congr hK.tsupport_sub hball hball'
  have hA : eLpNorm (fun z => mollA a b T (ε n) (hε n) d z - F z) P μS =
      eLpNorm (fun z => moll
        (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (ε n) (hε n)) F
          (z + ((2 * ε n, 0) : SpaceTime N)) - F z) P μS := by
    refine eLpNorm_congr_ae ((ae_restrict_iff' hSVm).2 (Eventually.of_forall fun z hz => ?_))
    simp only [hmoll z hz]
  have hdecomp : (fun z => mollA a b T (ε n) (hε n) d z +
      omegaBound a b T (ε n) lam uT d CH θ ς r) =
      ((fun z => mollA a b T (ε n) (hε n) d z - F z) + F) +
        fun _ => omegaBound a b T (ε n) lam uT d CH θ ς r := by
    funext z; simp
  have hENN : eLpNorm (fun z => mollA a b T (ε n) (hε n) d z +
      omegaBound a b T (ε n) lam uT d CH θ ς r) P μS ≤
      ((3 : ℝ≥0∞) ^ N) ^ (1 / P).toReal * eLpNorm d.α P (cylMeasure a b T) + 1 := by
    rw [hdecomp]
    have h1 := eLpNorm_add_le (μ := μS) (f := fun z => mollA a b T (ε n) (hε n) d z - F z)
      (g := F) hP1
    have h2 := eLpNorm_add_le (μ := μS)
      (f := (fun z => mollA a b T (ε n) (hε n) d z - F z) + F)
      (g := fun _ : SpaceTime N => omegaBound a b T (ε n) lam uT d CH θ ς r) hP1
    have hn' : eLpNorm (fun z => mollA a b T (ε n) (hε n) d z - F z) P μS +
        eLpNorm (fun _ : SpaceTime N => omegaBound a b T (ε n) lam uT d CH θ ς r) P μS < 1 := by
      rw [hA]; exact hn
    calc _ ≤ eLpNorm ((fun z => mollA a b T (ε n) (hε n) d z - F z) + F) P μS +
          eLpNorm (fun _ : SpaceTime N => omegaBound a b T (ε n) lam uT d CH θ ς r) P μS := h2
      _ ≤ (eLpNorm (fun z => mollA a b T (ε n) (hε n) d z - F z) P μS + eLpNorm F P μS) +
          eLpNorm (fun _ : SpaceTime N => omegaBound a b T (ε n) lam uT d CH θ ς r) P μS :=
          add_le_add_left h1 _
      _ = (eLpNorm (fun z => mollA a b T (ε n) (hε n) d z - F z) P μS +
          eLpNorm (fun _ : SpaceTime N => omegaBound a b T (ε n) lam uT d CH θ ς r) P μS) +
          eLpNorm F P μS := by ring
      _ ≤ 1 + (((3 : ℝ≥0∞) ^ N) ^ (1 / P).toReal * eLpNorm d.α P (cylMeasure a b T)) :=
          add_le_add hn'.le hFn
      _ = _ := add_comm _ _
  have hE : eLpNorm d.α P (cylMeasure a b T) ≠ ⊤ := hd.alpha_mem.eLpNorm_lt_top.ne
  have hc3 : ((3 : ℝ≥0∞) ^ N) ^ (1 / P).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top (by simp))
  have hfin : ((3 : ℝ≥0∞) ^ N) ^ (1 / P).toReal * eLpNorm d.α P (cylMeasure a b T) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc3 hE, ENNReal.one_ne_top⟩
  have := ENNReal.toReal_mono hfin hENN
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hc3 hE) ENNReal.one_ne_top, ENNReal.toReal_mul,
    toReal_foldConst hq] at this
  simpa using this

end Norm

end GomesRicciardiChallenge

end
