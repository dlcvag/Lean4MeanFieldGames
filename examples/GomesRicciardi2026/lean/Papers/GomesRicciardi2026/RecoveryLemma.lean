/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryPatch
import Papers.GomesRicciardi2026.DualityUnique

/-!
# The recovery lemma, steps 2-3 assembled (packet P7)

Record: `docs/proposals/GR-RECOVERY-2.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

* `C1Cyl.ofData`: an element of `C¹(Q̄_T)` from a function, a derivative field continuous on the
  closed cylinder, and the derivative identity in the open cylinder (the terminal datum, which is
  `C¹` only on the closed box, cannot go through `C1Cyl.ofContDiff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff
open AnalysisBase.FunctionalAnalysis (extendByZero extendByZero_of_mem extendDeriv)

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T ε : ℝ}

/-- An element of `C¹(Q̄_T)` from `g`, a derivative field `d` continuous on the closed cylinder, and
`HasFDerivAt g (d z) z` for `z` in the open cylinder. -/
def C1Cyl.ofData (a b : Point N) (T : ℝ) (g : SpaceTime N → ℝ)
    (d : SpaceTime N → (SpaceTime N →L[ℝ] ℝ)) (hg : ContinuousOn g (closedCylinder a b T))
    (hd : ContinuousOn d (closedCylinder a b T))
    (hder : ∀ z ∈ cylinder a b T, HasFDerivAt g (d z) z) : C1Cyl a b T :=
  let v : C(CylK a b T, ℝ) := ⟨fun z => g z.1, hg.comp_continuous continuous_subtype_val
    (fun z => z.2)⟩
  let dd : C(CylK a b T, SpaceTime N →L[ℝ] ℝ) :=
    ⟨fun z => d z.1, hd.comp_continuous continuous_subtype_val (fun z => z.2)⟩
  ⟨(v, dd), by
    intro y hy
    have hy' : y ∈ cylinder a b T := by rw [interior_closedCylinder] at hy; exact hy
    have hyK : y ∈ closedCylinder a b T := interior_subset hy
    have hKn : closedCylinder a b T ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have heq : extendByZero (closedCylinder a b T) v =ᶠ[𝓝 y] g := by
      filter_upwards [hKn] with z hz
      exact extendByZero_of_mem _ _ hz
    have hdd : extendDeriv (closedCylinder a b T) dd y = d y := by
      simp [extendDeriv, hyK, dd]
    change HasFDerivAt (extendByZero (closedCylinder a b T) v)
      (extendDeriv (closedCylinder a b T) dd y) y
    rw [hdd]
    exact (hder y hy').congr_of_eventuallyEq heq⟩

theorem C1Cyl.ofData_val {g : SpaceTime N → ℝ} {d : SpaceTime N → (SpaceTime N →L[ℝ] ℝ)}
    {hg : ContinuousOn g (closedCylinder a b T)} {hd : ContinuousOn d (closedCylinder a b T)}
    {hder : ∀ z ∈ cylinder a b T, HasFDerivAt g (d z) z} {z : SpaceTime N}
    (hz : z ∈ closedCylinder a b T) : (C1Cyl.ofData a b T g d hg hd hder).val z = g z := by
  rw [C1Cyl.val_of_mem _ hz]; rfl

theorem C1Cyl.ofData_der {g : SpaceTime N → ℝ} {d : SpaceTime N → (SpaceTime N →L[ℝ] ℝ)}
    {hg : ContinuousOn g (closedCylinder a b T)} {hd : ContinuousOn d (closedCylinder a b T)}
    {hder : ∀ z ∈ cylinder a b T, HasFDerivAt g (d z) z} {z : SpaceTime N}
    (hz : z ∈ closedCylinder a b T) : (C1Cyl.ofData a b T g d hg hd hder).der z = d z := by
  simp [C1Cyl.der, extendDeriv, hz, C1Cyl.ofData]


/-- `(1 + |ḡ|)^r` is integrable when the coordinates of `ḡ` are in `L^r` (finite measure). -/
theorem integrable_one_add_vnorm_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → Point N} {r : ℝ} (hr : 1 ≤ r)
    (hm : ∀ i, MemLp (fun w => g w i) (ENNReal.ofReal r) μ) :
    Integrable (fun w => (1 + vnorm (g w)) ^ r) μ := by
  have hg : MemLp g (ENNReal.ofReal r) μ := memLp_pi_iff.2 hm
  have h1 : Integrable (fun w => ‖g w‖ ^ r) μ := by
    have := hg.integrable_norm_rpow' (p := ENNReal.ofReal r)
    simpa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ r)] using this
  have hcont : Continuous fun p : Point N => (1 + vnorm p) ^ r :=
    (continuous_const.add continuous_vnorm).rpow_const (fun _ => Or.inr (by linarith))
  refine Integrable.mono' ((integrable_const (2 ^ r)).add
    (h1.const_mul (2 ^ r * Real.sqrt N ^ r)))
    (hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  have hv : vnorm (g w) ≤ Real.sqrt N * ‖g w‖ := by
    refine (vnorm_le_sqrt_of_abs_le (M := ‖g w‖) (fun i => ?_)).trans (le_of_eq ?_)
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (g w) i
    · rw [← sq, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  set y := Real.sqrt N * ‖g w‖ with hy
  have hy0 : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [vnorm_nonneg (g w)]) _)]
  have h2 : (1 + vnorm (g w)) ^ r ≤ (1 + y) ^ r :=
    Real.rpow_le_rpow (by linarith [vnorm_nonneg (g w)]) (by linarith) (by linarith)
  have h3 : (1 + y) ^ r ≤ 2 ^ r * (1 + y ^ r) := by
    rcases le_total y 1 with h | h
    · calc (1 + y) ^ r ≤ 2 ^ r := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ ≤ 2 ^ r * (1 + y ^ r) := by
          have : 0 ≤ y ^ r := Real.rpow_nonneg hy0 _
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
    · calc (1 + y) ^ r ≤ (2 * y) ^ r := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        _ = 2 ^ r * y ^ r := Real.mul_rpow (by norm_num) hy0
        _ ≤ 2 ^ r * (1 + y ^ r) := by
          have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r
          nlinarith [Real.rpow_nonneg hy0 r]
  have h4 : y ^ r = Real.sqrt N ^ r * ‖g w‖ ^ r :=
    Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)
  refine h2.trans (h3.trans (le_of_eq ?_))
  simp only [Pi.add_apply]
  rw [h4]; ring

/-- What the mollification uses of the extension of step 1. -/
theorem RecoveryExtended.toExtPair {δ lam : ℝ} {H : Point N → Point N → ℝ} {uT : Point N → ℝ}
    {q r : ℝ} {d : RelaxedData N} (hq : 1 < q) (hr : 1 < r)
    (h : RecoveryExtended a b T δ lam H uT q r d) :
    ExtPair (expLo a b) (expHi a b) (T + δ) (foldHam a b H)
      (foldFun a b (glueFun T lam uT d.v)) (foldFun a b (glueAlpha T d.α))
      (foldGrad a b (glueGrad T uT d.g)) (foldTerm a b (fun y => uT y - δ * lam)) where
  hj := h.hj
  integrable_v := h.integrable_v
  integrable_alpha := h.alpha_mem.integrable (ENNReal.one_le_ofReal.mpr (one_lt_conjExp hq).le)
  integrable_g := fun i => (h.grad_mem i).integrable (ENNReal.one_le_ofReal.mpr hr.le)
  weak_grad := h.weak_grad


/-! ### The ranges -/

/-- **The ranges**: for `z` in the open cylinder, `0 < ε ≤ b - a`, the closed `ε`-ball of the
shifted
point `z + (2ε, 0)` lies in the extension domain `(0, T+4ε) × U`. -/
theorem ball_subset_extension (hε : 0 < ε) (hεab : ∀ i, ε ≤ b i - a i) {z : SpaceTime N}
    (hz : z ∈ cylinder a b T) :
    Metric.closedBall (z + ((2 * ε, 0) : SpaceTime N)) ε ⊆
      cylinder (expLo a b) (expHi a b) (T + 4 * ε) := by
  intro w hw
  rw [Metric.mem_closedBall, Prod.dist_eq] at hw
  have h1 : |w.1 - (z.1 + 2 * ε)| ≤ ε := by
    have := (le_max_left _ _).trans hw
    rwa [Real.dist_eq] at this
  have h2 : ‖w.2 - z.2‖ ≤ ε := by
    have := (le_max_right _ _).trans hw
    simpa [dist_eq_norm] using this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_le.1 h1).1, hz.1.1]
  · linarith [(abs_le.1 h1).2, hz.1.2]
  · intro i _
    have h3 : |w.2 i - z.2 i| ≤ ε := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (w.2 - z.2) i).trans h2
    have h4 := hz.2 i (mem_univ i)
    have h5 := hεab i
    constructor
    · change 2 * a i - b i < w.2 i
      linarith [(abs_le.1 h3).1, h4.1]
    · change w.2 i < 2 * b i - a i
      linarith [(abs_le.1 h3).2, h4.2]


/-! ### The mollified extension at scale `ε`, in the paper's time -/

/-- The extension `v̄` of step 1: the folded glued function. -/
def extV (a b : Point N) (T lam : ℝ) (uT : Point N → ℝ) (d : RelaxedData N) : SpaceTime N → ℝ :=
  foldFun a b (glueFun T lam uT d.v)

/-- The extension `ᾱ`. -/
def extA (a b : Point N) (T : ℝ) (d : RelaxedData N) : SpaceTime N → ℝ :=
  foldFun a b (glueAlpha T d.α)

/-- The extension `ḡ`. -/
def extG (a b : Point N) (T : ℝ) (uT : Point N → ℝ) (d : RelaxedData N) :
    SpaceTime N → Point N :=
  foldGrad a b (glueGrad T uT d.g)

/-- **The mollified function `ṽ^ε`** in the paper's time `t = s - 2ε`:
`ṽ^ε(z) = (v̄ ⋆ ρ_ε)(z + (2ε, 0))`, the kernel being `bumpKernel ε`. -/
def mollU (a b : Point N) (T ε lam : ℝ) (hε : 0 < ε) (uT : Point N → ℝ) (d : RelaxedData N) :
    SpaceTime N → ℝ := fun z =>
  moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
    ((cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator (extV a b T lam uT d))
    (z + ((2 * ε, 0) : SpaceTime N))

/-- The mollified source `ᾱ ⋆ ρ_ε` (without the constant `ω(ε)`). -/
def mollA (a b : Point N) (T ε : ℝ) (hε : 0 < ε) (d : RelaxedData N) : SpaceTime N → ℝ :=
  fun z => moll (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
    ((cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator (extA a b T d))
    (z + ((2 * ε, 0) : SpaceTime N))

/-- The error constant `ω(ε)` of the paper (1613). -/
def omegaBound (a b : Point N) (T ε lam : ℝ) (uT : Point N → ℝ) (d : RelaxedData N)
    (CH θ ς r : ℝ) : ℝ :=
  CH * Real.sqrt N ^ ς * AnalysisBase.Lp.bumpConst (volume : Measure (SpaceTime N)) ^ (θ / r) *
    ε ^ (ς - θ * ((N : ℝ) + 1) / r) *
    (∫ w, (1 + vnorm (extG a b T uT d w)) ^ r ∂(cylMeasure (expLo a b) (expHi a b) (T + 4 * ε))) ^
      (θ / r)


section Step2

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

/-- The growth `item2` in the form `|H(x,p)| ≤ 3C (1+|p|)^r`. -/
theorem H_abs_le_growth (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N}
    (hx : x ∈ boxOpen a b) (p : Point N) : |H x p| ≤ 3 * C * (1 + vnorm p) ^ r := by
  obtain ⟨hlo, hup⟩ := hp.H_growth x hx p
  have hC := hp.C_pos
  have hv0 := vnorm_nonneg p
  have h0 : 0 ≤ vnorm p ^ r := Real.rpow_nonneg hv0 _
  have h1 : vnorm p ^ r ≤ (1 + vnorm p) ^ r :=
    Real.rpow_le_rpow hv0 (by linarith) (by linarith [hp.r_gt])
  have h2 : 1 ≤ (1 + vnorm p) ^ r := Real.one_le_rpow (by linarith) (by linarith [hp.r_gt])
  have h3 : 0 ≤ C⁻¹ * vnorm p ^ r := mul_nonneg (inv_nonneg.mpr hC.le) h0
  rw [abs_le]
  constructor <;> nlinarith

/-- **Step 2 in the paper's time** (`eq:tildeveps`, 1590-1622): at every point of the open
cylinder, for `0 < ε ≤ b - a`, the mollified extension satisfies
`-ũ_t + H(x,∇ũ) ≤ (ᾱ ⋆ ρ_ε) + ω(ε)`, with `ω(ε) = omegaBound`, which is
`C ε^{ς - θ(N+1)/r} (∫ (1+|ḡ|)^r)^{θ/r}`. -/
theorem mollU_inequality (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0)
    (hε : 0 < ε) (hεab : ∀ i, ε ≤ b i - a i) {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    -(fderiv ℝ (mollU a b T ε lam hε uT d) z (1, 0)) +
      H z.2 (fun i => fderiv ℝ (mollU a b T ε lam hε uT d) z (0, Pi.single i 1)) ≤
      mollA a b T ε hε d z + omegaBound a b T ε lam uT d CH θ ς r := by
  have hrec := recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam
  have hext := hrec.toExtPair hp.q_gt hp.r_gt
  have hab := hp.box_nondeg
  set zz : SpaceTime N := z + ((2 * ε, 0) : SpaceTime N) with hzz
  have e : zz.2 = z.2 := by simp [hzz]
  have hx : zz.2 ∈ boxOpen a b := by rw [e]; exact hz.2
  have hball : Metric.closedBall zz ε ⊆ cylinder (expLo a b) (expHi a b) (T + 4 * ε) :=
    ball_subset_extension hε hεab hz
  have hconv : ConvexOn ℝ univ (H zz.2) := (hp.H_strictConvex zz.2 hx).convexOn
  have hcont : Continuous (H zz.2) :=
    hp.H_continuous.comp_continuous (Continuous.prodMk_right zz.2) (fun p => ⟨hx, mem_univ _⟩)
  have hG : Integrable (fun w => (1 + vnorm (extG a b T uT d w)) ^ r)
      (cylMeasure (expLo a b) (expHi a b) (T + 4 * ε)) :=
    integrable_one_add_vnorm_rpow hp.r_gt.le hrec.grad_mem
  have hgm : AEStronglyMeasurable (extG a b T uT d)
      (cylMeasure (expLo a b) (expHi a b) (T + 4 * ε)) :=
    (aemeasurable_pi_iff.mpr fun i => (hext.integrable_g i).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable
  have hmain := mollified_inequality (H := H) (vb := extV a b T lam uT d)
    (αb := extA a b T d) (gb := extG a b T uT d) hext (isKernel_bumpKernel (N := N) ε hε) hball
    (Cg := 3 * C) (r := r) hconv hcont (fun p => H_abs_le_growth hp hx p) hG
  have herr := error_bound_bump hab hCH hθ hθr hς hH hgm hG hε hx hball
  have hdu : fderiv ℝ (mollU a b T ε lam hε uT d) z = fderiv ℝ (moll
      (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε)
      ((cylinder (expLo a b) (expHi a b) (T + 4 * ε)).indicator (extV a b T lam uT d))) zz := by
    unfold mollU; exact fderiv_comp_add_right _
  rw [hdu, ← e]
  have := (abs_le.1 herr).2
  unfold mollA omegaBound
  linarith


theorem locallyIntegrable_cyl_indicator {lo hi : Point N} {T' : ℝ} {g : SpaceTime N → ℝ}
    (hg : Integrable g (cylMeasure lo hi T')) :
    LocallyIntegrable ((cylinder lo hi T').indicator g) volume :=
  ((integrable_indicator_iff (measurableSet_cylinder lo hi T')).2 hg).locallyIntegrable

/-- `ṽ^ε` and `ᾱ ⋆ ρ_ε` are smooth on all of `ℝ × ℝᴺ`. -/
theorem mollU_contDiff (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollU a b T ε lam hε uT d) := by
  have hext := (recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam).toExtPair
    hp.q_gt hp.r_gt
  have hK := isKernel_bumpKernel (N := N) ε hε
  have := moll_contDiff hK.smooth hK.compact (locallyIntegrable_cyl_indicator hext.integrable_v)
  exact this.comp (contDiff_id.add contDiff_const)

theorem mollA_contDiff (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ}
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollA a b T ε hε d) := by
  have hext := (recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam).toExtPair
    hp.q_gt hp.r_gt
  have hK := isKernel_bumpKernel (N := N) ε hε
  have := moll_contDiff hK.smooth hK.compact (locallyIntegrable_cyl_indicator hext.integrable_alpha)
  exact this.comp (contDiff_id.add contDiff_const)

/-- **Step 3 at a point** (paper 1646-1662 with the repaired source): the patched function
`V = (1-ζ) ũ + ζ (u_T + λ(T-t))` has the derivative `patchDer` at every point of the open cylinder,
and `-V_t + H(x,∇V) ≤ (1-ζ)(ᾱ ⋆ ρ + ω) + ζ B + ζ' (3|λ| + L) ε`. -/
theorem patched_inequality (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    {CH θ ς : ℝ} (hCH : 0 ≤ CH) (hθ : 0 < θ) (hθr : θ ≤ r) (hς : 0 < ς)
    (hH : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ CH * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r) {lam : ℝ} (hlam0 : lam ≤ 0)
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0)
    (hε : 0 < ε) (hεab : ∀ i, ε ≤ b i - a i) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζ01 : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) (hζ0 : ∀ t, t ≤ T - ε → ζ t = 0)
    (hζd : ∀ t, 0 ≤ deriv ζ t) {L : NNReal} (hL : LipschitzOnWith L uT (Icc a b)) {B : ℝ}
    (hB : ∀ y ∈ boxOpen a b, H y (gradField uT y) ≤ B) {z : SpaceTime N} (hz : z ∈ cylinder a b T) :
    HasFDerivAt (patchFun ζ T lam uT (mollU a b T ε lam hε uT d))
      (patchDer ζ T lam (uT z.2) (fderiv ℝ uT z.2) (mollU a b T ε lam hε uT d z)
        (fderiv ℝ (mollU a b T ε lam hε uT d) z) z.1) z ∧
    -(patchDer ζ T lam (uT z.2) (fderiv ℝ uT z.2) (mollU a b T ε lam hε uT d z)
        (fderiv ℝ (mollU a b T ε lam hε uT d) z) z.1 (1, 0)) +
      H z.2 (fun i => patchDer ζ T lam (uT z.2) (fderiv ℝ uT z.2) (mollU a b T ε lam hε uT d z)
        (fderiv ℝ (mollU a b T ε lam hε uT d) z) z.1 (0, Pi.single i 1)) ≤
      (1 - ζ z.1) * (mollA a b T ε hε d z + omegaBound a b T ε lam uT d CH θ ς r) + ζ z.1 * B +
        deriv ζ z.1 * ((3 * |lam| + L) * ε) := by
  have hab := hp.box_nondeg
  have hx : z.2 ∈ boxOpen a b := hz.2
  have hrec := recovery_step_one hp hHe hd (δ := 4 * ε) (by positivity) hlam
  have hext := hrec.toExtPair hp.q_gt hp.r_gt
  have hsm := mollU_contDiff hp hHe hd hlam hε
  have hdiffU : HasFDerivAt (mollU a b T ε lam hε uT d)
      (fderiv ℝ (mollU a b T ε lam hε uT d) z) z :=
    ((hsm.differentiable (by simp)) z).hasFDerivAt
  have hnhB : boxClosed a b ∈ 𝓝 z.2 :=
    mem_of_superset ((isOpen_boxOpen a b).mem_nhds hx) (boxOpen_subset a b)
  have hdiffT : DifferentiableAt ℝ uT z.2 :=
    ((hp.uT_c1.differentiableOn (by norm_num)) z.2 (boxOpen_subset a b hx)).differentiableAt hnhB
  have hT := hdiffT.hasFDerivAt
  refine ⟨hasFDerivAt_patchFun hζ hdiffU hT, ?_⟩
  have hu := mollU_inequality hp hHe hCH hθ hθr hς hH hd hlam hε hεab hz
  have hconv : ConvexOn ℝ univ (H z.2) := (hp.H_strictConvex z.2 hx).convexOn
  have hq : H z.2 (fun i => fderiv ℝ uT z.2 (Pi.single i 1)) ≤ B := hB z.2 hx
  have hmin : ∀ t, t ≤ T - ε → deriv ζ t = 0 := fun t ht => by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [hζ0 t ht]; exact (hζ01 y).1
  have hE : deriv ζ z.1 * |mollU a b T ε lam hε uT d z - (uT z.2 + lam * (T - z.1))| ≤
      deriv ζ z.1 * ((3 * |lam| + L) * ε) := by
    rcases le_or_gt z.1 (T - ε) with ht | ht
    · rw [hmin _ ht]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (hζd _)
      set zz : SpaceTime N := z + ((2 * ε, 0) : SpaceTime N) with hzz
      have hball := ball_subset_extension hε hεab hz
      have hK := isKernel_bumpKernel (N := N) ε hε
      have := terminal_average_estimate hab (T := T) (lam := lam) hL hext.integrable_v
        (fun w hw => by simp [foldFun, glueFun, not_lt.2 hw]) hK hball
        (by simp; linarith)
        (by simpa using AnalysisBase.Domains.boxOpen_subset_Icc a b hx)
      simpa [mollU, hzz, extV] using this
  have := patched_inequality_at hconv hu hq hlam0 (hζ01 z.1).1 (hζ01 z.1).2 (hζd z.1) hE
  exact this

end Step2

end GomesRicciardiChallenge

end
