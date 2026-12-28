/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxationMollTrace
import Papers.GomesRicciardi2026.RelaxationSequence

/-!
# The initial term of `thm:duality` (packet P8, paper 1758–1775, `liminf`)

Record: `docs/proposals/GR-RELAXATION.md`. The one new definition,
`BoundaryHolder`, was at that stage an open point. It is now proved
(`boundaryHolder`, `BoundaryHolderMain.lean`), and this file keeps it as a hypothesis.

## The open point (now proved)

The paper proves `limsup (-∫ v^ε(0) m₀) ≤ -∫ v(0) m₀` (`liminf`, 1775) from the one-sided Hölder
estimate in time, `lem:holder`, used at 1765–1774 at points `y' = R(y)` of `Ω̄` with `dist(y',∂Ω)`
arbitrarily small. The printed lemma is an interior estimate (`dist(V₀,∂V₁) ≥ δ`, with a constant
`C(δ)` that blows up as `δ → 0`); the repair is by even reflection (`BoundaryHolderMain.lean`).
`BoundaryHolder` states exactly the estimate this step needs, nothing
more, for the pairs of the class `𝒦`:

  there are `C` and `κ > 0` (depending on the data only) such that for every admissible pair
  `(v,α)` with trace `v(0,·) = u₀`: `u₀(y) ≤ v(s,y) + C s^κ (‖α‖_{L^{q'}(Q_T)} + 1)` for almost
  every `(s,y) ∈ Q_T`,

uniformly in `dist(y,∂Ω)`. This is `eq:holder` with `V₀ = V₁ = Ω`, `s = 0`, in its a.e. form (the
form that survives the passage to the limit in the smooth case). It is not proved or weakened in
this file; `boundaryHolder` proves it.

## What is proved here without it

* `initial_lower_bound`: at every `x ∈ Ω` and scale `ε` with `3ε < T`,
  `v_n(0,x) ≥ (ρ_ε ⋆ ū₀)(2ε,x) - |C|(3ε)^κ(‖α‖+1)` (the displayed estimate of 1767–1769), given
  the a.e. inequality for the pair; `v_n(0,x) = ṽ^ε(0,x)` is the formula of `recovery_sequence`;
* `tendsto_slice_mollified` (previous file): the mollified trace converges to `u₀` in `L¹(Ω)`
  (the "standard results on convolutions");
* `initial_liminf`: for the recovery sequence, `liminf ∫ v_n(0) m₀ ≥ ∫ u₀ m₀`, i.e. `liminf`
  of the paper.

`m₀` is bounded (`HypothesisPositive`, tacit in the paper: `m₀ ∈ L^∞` at 1965–1977).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open AnalysisBase.Domains (boxFold expandedBox)
open scoped ContDiff

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-- **`BoundaryHolder`** (`gap:boundary-holder`, paper 1765–1774, `lem:holder` at the boundary):
there are `C` and `κ > 0` such that every admissible pair `(v,α)` of the class `𝒦` satisfies
`v(0,y) ≤ v(s,y) + C s^κ (‖α‖_{L^{q'}} + 1)` for almost every `(s,y)` of the cylinder, `v(0,·) = u₀`
the initial trace, with `C` independent of the distance of `y` to `∂Ω`.

The printed `lem:holder` is an interior estimate; this is the form used at 1765–1774 of the
paper. It is proved by `boundaryHolder` (`BoundaryHolderMain.lean`). -/
def BoundaryHolder (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ) (uT : Point N → ℝ)
    (q r : ℝ) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧ ∀ d : RelaxedData N, d.IsAdmissible a b T H uT q r →
    ∀ᵐ z ∂(cylMeasure a b T), d.u0 z.2 ≤ d.v z + C * z.1 ^ κ *
      ((eLpNorm d.α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal + 1)

section Initial

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

/-- **The displayed estimate of 1767–1769**: `v_n(0,x) ≥ (ρ_ε ⋆ ū₀)(2ε,x) - |C|(3ε)^κ M`, from the
a.e. Hölder inequality for the pair. -/
theorem initial_lower_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {lam : ℝ} (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {Cb κ M : ℝ}
    (hκ : 0 < κ) (hM : 0 < M)
    (hHold : ∀ᵐ z ∂(cylMeasure a b T), d.u0 z.2 ≤ d.v z + Cb * z.1 ^ κ * M) {ε : ℝ}
    (hε : 0 < ε) (hεab : ∀ i, ε ≤ b i - a i) (hεT : 3 * ε < T) {x : Point N}
    (hx : x ∈ boxOpen a b) :
    moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
        (foldSlab a b T d.u0) (2 * ε, x) - |Cb| * (3 * ε) ^ κ * M ≤
      mollU a b T ε lam hε uT d (0, x) := by
  have hab := hp.box_nondeg
  set ρ := AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε with hρ
  have hK : IsKernel ρ ε := isKernel_bumpKernel ε hε
  set z : SpaceTime N := (2 * ε, x) with hz
  have hz' : ((0 : ℝ), x) + ((2 * ε, 0) : SpaceTime N) = z := by
    refine Prod.ext ?_ ?_ <;> simp [hz]
  have hrec := recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam
  have hFv : Integrable (extV a b T lam uT d)
      (cylMeasure (expLo a b) (expHi a b) (T + 4 * ε)) := hrec.integrable_v
  have hFloc := locallyIntegrable_cyl_indicator hFv
  have hSloc : LocallyIntegrable (foldSlab a b T d.u0) volume :=
    (integrable_foldSlab hab hd.bv.integrable_u0).locallyIntegrable
  have hkc : Continuous fun w => ρ (z - w) := (contDiff_shiftKernel hK.smooth z).continuous
  have hkcs : HasCompactSupport fun w => ρ (z - w) :=
    hasCompactSupport_shiftKernel hK.tsupport_sub z
  have hkint : Integrable (fun w => ρ (z - w)) volume := hkc.integrable_of_hasCompactSupport hkcs
  have I1 : Integrable (fun w => foldSlab a b T d.u0 w * ρ (z - w)) volume := by
    simpa [smul_eq_mul] using hSloc.integrable_smul_right_of_hasCompactSupport hkc hkcs
  have I2 : Integrable (fun w => (cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator
      (extV a b T lam uT d) w * ρ (z - w)) volume := by
    simpa [smul_eq_mul] using hFloc.integrable_smul_right_of_hasCompactSupport hkc hkcs
  have hk1 : ∫ w, ρ (z - w) = 1 := by
    rw [integral_sub_left_eq_self ρ volume z]; exact hK.integral_one
  set K : ℝ := |Cb| * (3 * ε) ^ κ * M with hKdef
  have hP : ∀ᵐ w ∂(cylMeasure (expLo a b) (expHi a b) T),
      d.u0 (boxFold a b w.2) ≤ d.v (w.1, boxFold a b w.2) + Cb * w.1 ^ κ * M :=
    ae_foldFun_of_ae hab (P := fun z => d.u0 z.2 ≤ d.v z + Cb * z.1 ^ κ * M) hHold
  have hP' := (ae_restrict_iff' (measurableSet_cylinder (expLo a b) (expHi a b) T)).1 hP
  have hpt : ∀ᵐ w, foldSlab a b T d.u0 w * ρ (z - w) - K * ρ (z - w) ≤
      (cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator (extV a b T lam uT d) w *
        ρ (z - w) := by
    filter_upwards [hP'] with w hw
    by_cases hρw : ρ (z - w) = 0
    · simp [hρw]
    · have hball : w ∈ Metric.closedBall z ε := by
        by_contra hnot
        exact hρw (kernel_vanishes_outside hK.tsupport_sub z w hnot)
      obtain ⟨hw1, hw2⟩ := abs_le_of_mem_closedBall hε.le hball
      have h1 := abs_le.1 hw1
      have hz1 : z.1 = 2 * ε := rfl
      have hwlo : ε ≤ w.1 := by rw [hz1] at h1; linarith [h1.1]
      have hwhi : w.1 ≤ 3 * ε := by rw [hz1] at h1; linarith [h1.2]
      have hwU := mem_boxOpen_exp hx hεab (fun i => by simpa [hz] using hw2 i)
      have hR : w ∈ cylinder (expLo a b) (expHi a b) T := ⟨⟨by linarith, by linarith⟩, hwU⟩
      have hR' : w ∈ cylinder (expLo a b) (expHi a b) (T + 4 * ε) :=
        ⟨⟨by linarith, by linarith⟩, hwU⟩
      have hext : extV a b T lam uT d w = d.v (w.1, boxFold a b w.2) := by
        simp [extV, foldFun, glueFun, show w.1 < T by linarith]
      have hineq := hw hR
      simp only [foldSlab, Set.indicator_of_mem hR, Set.indicator_of_mem hR', hext]
      have hρnn := hK.nonneg (z - w)
      have hpow : w.1 ^ κ ≤ (3 * ε) ^ κ := Real.rpow_le_rpow (by linarith) hwhi hκ.le
      have hpow0 : 0 ≤ w.1 ^ κ := Real.rpow_nonneg (by linarith) _
      have hCM : Cb * w.1 ^ κ * M ≤ K := by
        calc Cb * w.1 ^ κ * M ≤ |Cb| * w.1 ^ κ * M := by
              gcongr; exact le_abs_self _
          _ ≤ |Cb| * (3 * ε) ^ κ * M := by gcongr
      have h5 : d.u0 (boxFold a b w.2) - K ≤ d.v (w.1, boxFold a b w.2) := by linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hρnn
      linarith
  have hIm : Integrable (fun w => foldSlab a b T d.u0 w * ρ (z - w) - K * ρ (z - w)) volume :=
    I1.sub (hkint.const_mul K)
  have := integral_mono_ae hIm I2 hpt
  rw [integral_sub I1 (hkint.const_mul K), integral_const_mul, hk1] at this
  have e : mollU a b T ε lam hε uT d (0, x) = moll ρ
      ((cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator (extV a b T lam uT d)) z := by
    simp only [mollU, hz', hρ]
  rw [e, moll_apply, moll_apply]
  linarith

/-- **`liminf` (paper 1775)**: along the recovery sequence, `liminf ∫ v_n(0) m₀ ≥ ∫ v(0) m₀`, given
the a.e. Hölder inequality for the pair (`BoundaryHolder`). Stated as: for every `δ > 0`, eventually
`∫ u₀ m₀ - δ ≤ ∫ v_n(0,·) m₀`. -/
theorem initial_liminf (hp : Hypothesis a b T H Hp f m0 j uT q r C) {Cd : ℝ}
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) {Cb κ : ℝ} (hκ : 0 < κ)
    (hHold : ∀ᵐ z ∂(cylMeasure a b T), d.u0 z.2 ≤ d.v z + Cb * z.1 ^ κ *
      ((eLpNorm d.α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal + 1))
    {v : ℕ → C1Cyl a b T} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεab : ∀ n i, ε n ≤ b i - a i)
    (hε1 : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1)) (hε0 : Tendsto ε atTop (𝓝 0))
    (hinit : ∀ n, ε n < T → ∀ x ∈ boxClosed a b,
      (v n).val (0, x) = mollU a b T (ε n) lam (hε n) uT d (0, x)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) - δ ≤
      ∫ x, (v n).val (0, x) * m0 x ∂(boxMeasure a b) := by
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  set M : ℝ := (eLpNorm d.α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal + 1 with hMdef
  have hM : 0 < M := by have := ENNReal.toReal_nonneg (a := eLpNorm d.α
      (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)); linarith
  have hCd := hpos.C_pos
  have hu0 := hd.bv.integrable_u0
  set ρ : ∀ n, SpaceTime N → ℝ := fun n =>
    AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (ε n) (hε n) with hρ
  set g : ℕ → Point N → ℝ := fun n x => moll (ρ n) (foldSlab a b T d.u0) (2 * ε n, x) with hg
  set A : ℕ → ℝ := fun n => ∫ x, |g n x - d.u0 x| ∂(boxMeasure a b) with hA
  have hAlim : Tendsto A atTop (𝓝 0) := tendsto_slice_mollified hab hT hu0 hε hε1 hε0 hεab
  set Kn : ℕ → ℝ := fun n => |Cb| * (3 * ε n) ^ κ * M with hKn
  have hKn0 : ∀ n, 0 ≤ Kn n := fun n => by
    have := hε n
    positivity
  have hKlim : Tendsto Kn atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => 3 * ε n) atTop (𝓝 0) := by simpa using hε0.const_mul 3
    have := (ofReal_pow_tendsto_zero h3 hκ).const_mul |Cb|
    have := this.mul_const M
    simpa [hKn, mul_assoc] using this
  set μΩ : ℝ := (boxMeasure a b).real univ with hμΩ
  have hlim : Tendsto (fun n => Cd * A n + Kn n * (Cd * μΩ)) atTop (𝓝 0) := by
    have := (hAlim.const_mul Cd).add (hKlim.mul_const (Cd * μΩ))
    simpa using this
  -- the data `m₀`
  have hm0m : AEStronglyMeasurable m0 (boxMeasure a b) :=
    hp.m0_continuous.aestronglyMeasurable (measurableSet_boxOpen a b)
  have hm0b : ∀ᵐ x ∂(boxMeasure a b), 0 ≤ m0 x ∧ m0 x ≤ Cd := by
    filter_upwards [ae_boxOpen a b] with x hx
    obtain ⟨h1, h2⟩ := hpos.m0_bounds x hx
    exact ⟨le_trans (by positivity) h1, h2⟩
  have hm0n : ∀ᵐ x ∂(boxMeasure a b), ‖m0 x‖ ≤ Cd := by
    filter_upwards [hm0b] with x hx
    rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hm0int : Integrable m0 (boxMeasure a b) := Integrable.of_bound hm0m Cd hm0n
  have hgc : ∀ n, Continuous (g n) := fun n => by
    have hρK := isKernel_bumpKernel (N := N) (ε n) (hε n)
    have hfloc : LocallyIntegrable (foldSlab a b T d.u0) volume :=
      (integrable_foldSlab hab hu0).locallyIntegrable
    exact (moll_contDiff hρK.smooth hρK.compact hfloc).continuous.comp
      (Continuous.prodMk continuous_const continuous_id)
  have hgint : ∀ n, Integrable (g n) (boxMeasure a b) := fun n =>
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b (hgc n).continuousOn
  filter_upwards [hlim.eventually (gt_mem_nhds hδ),
    hε0.eventually (gt_mem_nhds (show (0 : ℝ) < T / 3 by positivity))] with n hn hεn
  have hεT : 3 * ε n < T := by linarith
  have hεnT : ε n < T := by linarith [hε n]
  -- the pointwise lower bound, times `m₀`
  have hmain : ∀ᵐ x ∂(boxMeasure a b), (g n x - Kn n) * m0 x ≤ (v n).val (0, x) * m0 x := by
    filter_upwards [ae_boxOpen a b, hm0b] with x hx hm
    have h1 := initial_lower_bound hp hHe hd hlam hκ hM hHold (hε n) (hεab n) hεT hx
    rw [← hinit n hεnT x (boxOpen_subset a b hx)] at h1
    exact mul_le_mul_of_nonneg_right h1 hm.1
  -- integrability
  have hφm : AEStronglyMeasurable (fun x => (v n).val (0, x)) (boxMeasure a b) := by
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_boxOpen a b)
    exact ((v n).continuousOn_val_Icc.comp (Continuous.prodMk_right 0).continuousOn
      (fun x hx => ⟨⟨le_rfl, hT.le⟩, hx⟩)).mono (AnalysisBase.Domains.boxOpen_subset_Icc a b)
  have J1 : Integrable (fun x => (v n).val (0, x) * m0 x) (boxMeasure a b) := by
    refine hm0int.bdd_mul (c := ‖v n‖) hφm ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [Real.norm_eq_abs]
    exact (v n).abs_val_le ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩
  have J2 : Integrable (fun x => (g n x - Kn n) * m0 x) (boxMeasure a b) :=
    ((hgint n).sub (integrable_const _)).mul_bdd hm0m hm0n
  have step1 := integral_mono_ae J2 J1 hmain
  -- `∫ (g - K) m₀ = ∫ g m₀ - K ∫ m₀`
  have Jg : Integrable (fun x => g n x * m0 x) (boxMeasure a b) := (hgint n).mul_bdd hm0m hm0n
  have Ju : Integrable (fun x => d.u0 x * m0 x) (boxMeasure a b) := hu0.mul_bdd hm0m hm0n
  have step2 : ∫ x, (g n x - Kn n) * m0 x ∂(boxMeasure a b) =
      (∫ x, g n x * m0 x ∂(boxMeasure a b)) - Kn n * ∫ x, m0 x ∂(boxMeasure a b) := by
    have : ∀ x, (g n x - Kn n) * m0 x = g n x * m0 x - Kn n * m0 x := fun x => by ring
    simp_rw [this]
    rw [integral_sub Jg (hm0int.const_mul _), integral_const_mul]
  -- `|∫ g m₀ - ∫ u₀ m₀| ≤ Cd A_n`
  have step3 : |(∫ x, g n x * m0 x ∂(boxMeasure a b)) - ∫ x, d.u0 x * m0 x ∂(boxMeasure a b)| ≤
      Cd * A n := by
    rw [← integral_sub Jg Ju, ← Real.norm_eq_abs]
    have hbound : Integrable (fun x => Cd * |g n x - d.u0 x|) (boxMeasure a b) :=
      (((hgint n).sub hu0).norm).const_mul Cd
    have hae : ∀ᵐ x ∂(boxMeasure a b),
        ‖g n x * m0 x - d.u0 x * m0 x‖ ≤ Cd * |g n x - d.u0 x| := by
      filter_upwards [hm0b] with x hx
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.1]
      calc |g n x - d.u0 x| * m0 x ≤ |g n x - d.u0 x| * Cd :=
            mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
        _ = Cd * |g n x - d.u0 x| := by ring
    have := norm_integral_le_of_norm_le hbound hae
    rw [integral_const_mul] at this
    exact this
  -- `∫ m₀ ≤ Cd μΩ`
  have step4 : ∫ x, m0 x ∂(boxMeasure a b) ≤ Cd * μΩ := by
    have := integral_mono_ae hm0int (integrable_const Cd) (by
      filter_upwards [hm0b] with x hx using hx.2)
    rw [integral_const, smul_eq_mul, mul_comm] at this
    exact this
  have h5 : Kn n * ∫ x, m0 x ∂(boxMeasure a b) ≤ Kn n * (Cd * μΩ) :=
    mul_le_mul_of_nonneg_left step4 (hKn0 n)
  have h6 := (abs_le.1 step3).1
  linarith

end Initial

end GomesRicciardiChallenge
end
