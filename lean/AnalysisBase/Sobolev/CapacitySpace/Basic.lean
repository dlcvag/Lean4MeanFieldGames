/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.SobolevLines
import AnalysisBase.Sobolev.SobolevInequalitiesC1
import AnalysisBase.Lp.Mollification
import AnalysisBase.Lp.MollifierSequence
import AnalysisBase.Lp.DualitySigmaFinite

/-!
# Definitions and the Gagliardo–Nirenberg–Sobolev inequality

First part of `AnalysisBase.Sobolev.CapacitySpace`: the definitions of `HasWeakGradient` and
`InCapacitySpace`, basic helpers, and the Gagliardo–Nirenberg–Sobolev inequality on $K^p$
(Theorem 4.12(ii)). The helpers used by the later parts are public.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology Convolution

namespace AnalysisBase.Sobolev

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Definitions and basic helpers -/

/-- A function `f : ℝⁿ → ℝ` has weak gradient `g : ℝⁿ → ℝⁿ` if every coordinate `g · i` is the
weak `i`-th partial derivative of `f` against compactly supported `C¹` test functions. -/
def HasWeakGradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
    ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) =
        -∫ x, g x i * φ x

/-- **Definition 4.9 (The space $K^p$)** (Evans–Gariepy, `evansgariepy2015`, Section 4.7.1,
printed p. 171). For $1 \le p < n$ and Sobolev conjugate $p^* = np / (n - p)$, `InCapacitySpace p f
g`
asserts that $f \ge 0$ everywhere, $f \in L^{p^*}(\mathbb{R}^n)$, $g \in L^p(\mathbb{R}^n;
\mathbb{R}^n)$,
and $g$ is the weak gradient of $f$.

Where Lean differs from the source: the weak gradient `g` is carried explicitly as a parameter
rather than selected via a global choice function; since weak gradients in $L^p$ are unique a.e.,
this represents the same space $K^p$. -/
def InCapacitySpace {n : ℕ} (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  MemLp f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ∧
  MemLp g (ENNReal.ofReal p) volume ∧
  HasWeakGradient f g

private lemma pStar_gt_p {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    p < (n : ℝ) * p / ((n : ℝ) - p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsub : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  rw [lt_div_iff₀ hsub]
  nlinarith

private lemma one_le_pStar {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (hp.trans (pStar_gt_p hp hpn).le)

private lemma p_le_pStar_ennreal {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ENNReal.ofReal p ≤ ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) :=
  ENNReal.ofReal_le_ofReal (pStar_gt_p hp hpn).le

private lemma p_ennreal_lt_n {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ENNReal.ofReal p < (n : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hpn

private lemma pStar_ennreal_eq {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    (n : ℝ≥0∞) * ENNReal.ofReal p / ((n : ℝ≥0∞) - ENNReal.ofReal p) =
      ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hsub : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_sub _ hp0, ← ENNReal.ofReal_div_of_pos hsub]

/-- A function in `L^{p*}` lies in `L^p` on every compact set. -/
lemma memLp_restrict_of_memLp_pStar {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {f : Euc n → ℝ} (hf : MemLp f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume)
    {K : Set (Euc n)} (hK : IsCompact K) :
    MemLp f (ENNReal.ofReal p) (volume.restrict K) := by
  have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  exact (hf.restrict K).mono_exponent (p_le_pStar_ennreal hp hpn)

/-- A function in `L^p` with `1 ≤ p` is locally integrable. -/
lemma locallyIntegrable_of_memLp_p {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {E' : Type*} [NormedAddCommGroup E'] {f : Euc n → E'}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  exact (hf.restrict K).integrable hp1

/-- A function in `L^{p*}` with `1 ≤ p < n` is locally integrable. -/
lemma locallyIntegrable_of_memLp_pStar {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {f : Euc n → ℝ} (hf : MemLp f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume) :
    LocallyIntegrable f volume :=
  locallyIntegrable_of_memLp_p (hp.trans (pStar_gt_p hp hpn).le) hf

/-- The coordinates of an `L^p` vector-valued function are in `L^p`. -/
lemma memLp_coord {n : ℕ} {p : ℝ≥0∞} {g : Euc n → Euc n}
    (hg : MemLp g p volume) (i : Fin n) :
    MemLp (fun x => g x i) p volume :=
  hg.norm.mono' ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => PiLp.norm_apply_le (g x) i)

/-- The directional derivative of a compactly supported function has compact support. -/
lemma hasCompactSupport_fderiv_apply {n : ℕ} {φ : Euc n → ℝ}
    (hφ : HasCompactSupport φ) (v : Euc n) :
    HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  (hφ.fderiv ℝ).comp_left (g := fun L : Euc n →L[ℝ] ℝ => L v) rfl

/-- A locally integrable function times the directional derivative of a compactly supported `C^1`
function is integrable. -/
lemma integrable_mul_fderiv_apply {n : ℕ} {f φ : Euc n → ℝ}
    (hf : LocallyIntegrable f volume) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (v : Euc n) :
    Integrable (fun x => f x * fderiv ℝ φ x v) volume :=
  hf.integrable_smul_right_of_hasCompactSupport
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (hasCompactSupport_fderiv_apply hφs v)

/-- Canonical smooth bump mollifier sequence on `ℝⁿ` with outer radius `1 / (m + 1)`. -/
abbrev capStdBump (n : ℕ) (m : ℕ) : ContDiffBump (0 : Euc n) :=
  AnalysisBase.Lp.mollifierBump (Euc n) m

/-- The standard mollifier sequence is smooth, supported in the ball of radius `1 / (m + 1)`, of
integral one and nonnegative. -/
lemma capStdMollifier_props (n : ℕ) :
    let ρ : ℕ → Euc n → ℝ := fun m => (capStdBump n m).normed volume
    (∀ m, ContDiff ℝ (⊤ : ℕ∞) (ρ m)) ∧
    (∀ m, tsupport (ρ m) ⊆ Metric.closedBall (0 : Euc n) (1 / ((m : ℝ) + 1))) ∧
    (∀ m, ∫ x, ρ m x ∂(volume : Measure (Euc n)) = 1) ∧
    (∀ m x, 0 ≤ ρ m x) :=
  AnalysisBase.Lp.mollifier_props (Euc n) volume

private lemma opNorm_le_norm_coord {n : ℕ} (L : Euc n →L[ℝ] ℝ) :
    ‖L‖ ≤ ‖WithLp.toLp 2 (fun i : Fin n => L (EuclideanSpace.single i 1))‖ := by
  set w : Euc n := WithLp.toLp 2 (fun i : Fin n => L (EuclideanSpace.single i 1))
  refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg w) fun v => ?_
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hLv : L v = inner ℝ v w := by
    conv_lhs => rw [hv, _root_.map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, map_smul, smul_eq_mul, mul_comm]
  rw [hLv, Real.norm_eq_abs]
  calc |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
    _ = ‖w‖ * ‖v‖ := mul_comm _ _

private lemma norm_coord_le_opNorm {n : ℕ} (L : Euc n →L[ℝ] ℝ) :
    ‖WithLp.toLp 2 (fun i : Fin n => L (EuclideanSpace.single i 1))‖ ≤ ‖L‖ := by
  set w : Euc n := WithLp.toLp 2 (fun i : Fin n => L (EuclideanSpace.single i 1))
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact norm_nonneg L
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
  have hv : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hsq : ‖w‖ ^ 2 = L w := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    conv_rhs => rw [hv, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, sq]
  have hle : ‖w‖ * ‖w‖ ≤ ‖L‖ * ‖w‖ := by
    calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq ‖w‖).symm
      _ = L w := hsq
      _ ≤ ‖L w‖ := le_abs_self (L w)
      _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
  exact le_of_mul_le_mul_right hle hw_pos

private lemma fderiv_mollified_single {n : ℕ} {u : Euc n → ℝ} {g : Euc n → Euc n}
    (hu : LocallyIntegrable u volume) (hweak : HasWeakGradient u g)
    (b : ContDiffBump (0 : Euc n)) (x₀ : Euc n) (i : Fin n) :
    fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ, volume] u) x₀ (EuclideanSpace.single i 1) =
      ∫ y, g y i * b.normed volume (x₀ - y) := by
  have hconv : (b.normed volume ⋆[lsmul ℝ ℝ, volume] u) =
      (u ⋆[(lsmul ℝ ℝ).flip, volume] b.normed volume) := by
    rw [convolution_flip]
  have hfderiv : HasFDerivAt (b.normed volume ⋆[lsmul ℝ ℝ, volume] u)
      ((u ⋆[((lsmul ℝ ℝ).flip).precompR (Euc n), volume]
        fderiv ℝ (b.normed volume)) x₀) x₀ := by
    rw [hconv]
    exact b.hasCompactSupport_normed.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip
      hu b.contDiff_normed x₀
  rw [hfderiv.fderiv, convolution_precompR_apply (lsmul ℝ ℝ).flip hu
    (b.hasCompactSupport_normed.fderiv ℝ) (b.contDiff_normed.continuous_fderiv one_ne_zero)
    x₀ (EuclideanSpace.single i 1)]
  simp only [convolution_def, flip_apply, lsmul_apply, smul_eq_mul]
  have hφ_cd : ContDiff ℝ 1 (fun z => b.normed volume (x₀ - z)) :=
    b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport (fun z => b.normed volume (x₀ - z)) := by
    refine (isCompact_closedBall x₀ b.rOut).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    have hz' : x₀ - z ∈ Function.support (b.normed volume) := hz
    rw [b.support_normed_eq, mem_ball_zero_iff] at hz'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hz'.le
  have hderiv_sub : ∀ y, fderiv ℝ (fun z => b.normed volume (x₀ - z)) y
      (EuclideanSpace.single i 1) =
      -fderiv ℝ (b.normed volume) (x₀ - y) (EuclideanSpace.single i 1) := by
    intro y
    have h1 : HasFDerivAt (b.normed volume) (fderiv ℝ (b.normed volume) (x₀ - y)) (x₀ - y) :=
      ((b.contDiff_normed (n := 1)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun z => x₀ - z) (0 - ContinuousLinearMap.id ℝ (Euc n)) y :=
      (hasFDerivAt_const x₀ y).sub (hasFDerivAt_id y)
    have h3 : HasFDerivAt (fun z => b.normed volume (x₀ - z))
        ((fderiv ℝ (b.normed volume) (x₀ - y)).comp (0 - ContinuousLinearMap.id ℝ (Euc n))) y :=
      h1.comp y h2
    rw [h3.fderiv]
    simp
  have hw := hweak i (fun z => b.normed volume (x₀ - z)) hφ_cd hφ_supp
  simp_rw [hderiv_sub, mul_neg, integral_neg, neg_inj] at hw
  simpa [mul_comm] using hw

/-! ### Section 2: Gagliardo–Nirenberg–Sobolev inequality on $K^p$ (Theorem 4.12(ii)) -/

private lemma hasWeakGradient_mul_smooth {n : ℕ} {f : Euc n → ℝ} {g : Euc n → Euc n}
    (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hweak : HasWeakGradient f g) {ζ : Euc n → ℝ} (hζ : ContDiff ℝ 1 ζ) :
    HasWeakGradient (fun x => f x * ζ x)
      (fun x => ζ x • g x + f x •
        WithLp.toLp 2 (fun i : Fin n => fderiv ℝ ζ x (EuclideanSpace.single i 1))) := by
  intro i φ hφ hφ_supp
  have hζφ_cd : ContDiff ℝ 1 (fun x => ζ x * φ x) := hζ.mul hφ
  have hζφ_supp : HasCompactSupport (fun x => ζ x * φ x) := hφ_supp.mul_left
  have hw := hweak i (fun x => ζ x * φ x) hζφ_cd hζφ_supp
  have hprod : ∀ x, fderiv ℝ (fun y => ζ y * φ y) x (EuclideanSpace.single i 1) =
      ζ x * fderiv ℝ φ x (EuclideanSpace.single i 1) +
      fderiv ℝ ζ x (EuclideanSpace.single i 1) * φ x := by
    intro x
    have h1 := ((hζ.differentiable one_ne_zero) x).hasFDerivAt
    have h2 := ((hφ.differentiable one_ne_zero) x).hasFDerivAt
    have h3 : HasFDerivAt (fun y => ζ y * φ y)
        (ζ x • fderiv ℝ φ x + φ x • fderiv ℝ ζ x) x := h1.mul h2
    rw [h3.fderiv]
    simp [smul_eq_mul, mul_comm]
  have hint1 : Integrable (fun x => f x * (ζ x * fderiv ℝ φ x (EuclideanSpace.single i 1)))
      volume := by
    have hcont : Continuous (fun x => ζ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      hζ.continuous.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hsupp : HasCompactSupport (fun x => ζ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hasCompactSupport_fderiv_apply hφ_supp (EuclideanSpace.single i 1)).mul_left
    exact hf_loc.integrable_smul_right_of_hasCompactSupport hcont hsupp
  have hint2 : Integrable (fun x => f x * (fderiv ℝ ζ x (EuclideanSpace.single i 1) * φ x))
      volume := by
    have hcont : Continuous (fun x => fderiv ℝ ζ x (EuclideanSpace.single i 1) * φ x) :=
      ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hφ.continuous
    have hsupp : HasCompactSupport (fun x => fderiv ℝ ζ x (EuclideanSpace.single i 1) * φ x) :=
      hφ_supp.mul_left
    exact hf_loc.integrable_smul_right_of_hasCompactSupport hcont hsupp
  have hint3 : Integrable (fun x => ζ x * g x i * φ x) volume := by
    have hgi : LocallyIntegrable (fun x => g x i) volume := by
      intro x
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrableAtFilter_comp (hg_loc x)
    have h1 := hgi.integrable_smul_right_of_hasCompactSupport (hζ.continuous.mul hφ.continuous)
      hζφ_supp
    refine h1.congr (Eventually.of_forall fun x => ?_)
    simp [smul_eq_mul]; ring
  have hsplit : (∫ x, f x * fderiv ℝ (fun y => ζ y * φ y) x (EuclideanSpace.single i 1)) =
      (∫ x, f x * ζ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
      ∫ x, f x * fderiv ℝ ζ x (EuclideanSpace.single i 1) * φ x := by
    simp_rw [hprod, mul_add]
    rw [integral_add hint1 hint2]
    congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hrhs : (∫ x, (ζ x • g x + f x •
        WithLp.toLp 2 (fun j : Fin n => fderiv ℝ ζ x (EuclideanSpace.single j 1))) i * φ x) =
      (∫ x, g x i * (ζ x * φ x)) +
      ∫ x, f x * fderiv ℝ ζ x (EuclideanSpace.single i 1) * φ x := by
    have hadd : ∀ x, (ζ x • g x + f x •
        WithLp.toLp 2 (fun j : Fin n => fderiv ℝ ζ x (EuclideanSpace.single j 1))) i * φ x =
        ζ x * g x i * φ x + f x * fderiv ℝ ζ x (EuclideanSpace.single i 1) * φ x := by
      intro x; simp [add_mul, mul_assoc]
    simp_rw [hadd]
    rw [integral_add hint3 (hint2.congr (Eventually.of_forall fun x => by ring))]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hrhs]
  linarith

private lemma gns_compactSupport {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {C : ℝ}
    (hC : ∀ {u : Euc n → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
        ENNReal.ofReal C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume)
    {f : Euc n → ℝ} {g : Euc n → Euc n}
    (hf : MemLp f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume)
    (hweak : HasWeakGradient f g) (hsupp : HasCompactSupport f) :
    eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
      ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpStar1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) :=
    one_le_pStar hp hpn
  have hpStar_top : ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨hρ_sm, hρ_supp, hρ_int, hρ_nn⟩ := capStdMollifier_props n
  let ρ : ℕ → Euc n → ℝ := fun m => (capStdBump n m).normed volume
  obtain ⟨h_sm, _, _, h_tend_f⟩ :=
    AnalysisBase.Lp.mollifier_tendsto_lp hpStar1 hpStar_top hρ_sm hρ_supp hρ_int hρ_nn hf
  obtain ⟨_, _, h_norm_g, _⟩ :=
    AnalysisBase.Lp.mollifier_tendsto_lp hp1 hp_top hρ_sm hρ_supp hρ_int hρ_nn hg.norm
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_of_memLp_pStar hp hpn hf
  have hg_loc : LocallyIntegrable g volume := locallyIntegrable_of_memLp_p hp hg
  have hstep : ∀ m : ℕ,
      eLpNorm (ρ m ⋆[lsmul ℝ ℝ, volume] f)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
    intro m
    have hu_cd : ContDiff ℝ 1 (ρ m ⋆[lsmul ℝ ℝ, volume] f) := (h_sm m).of_le (by simp)
    have hu_supp : HasCompactSupport (ρ m ⋆[lsmul ℝ ℝ, volume] f) :=
      ((capStdBump n m).hasCompactSupport_normed).convolution (lsmul ℝ ℝ) hsupp
    have hgrad_le : ∀ x, ‖fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤
        (ρ m ⋆[lsmul ℝ ℝ, volume] (fun y => ‖g y‖)) x := by
      intro x
      have hcoord : ∀ i : Fin n,
          fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f) x (EuclideanSpace.single i 1) =
            ∫ y, g y i * ρ m (x - y) :=
        fderiv_mollified_single hf_loc hweak (capStdBump n m) x
      have hint_g : Integrable (fun y => ρ m (x - y) • g y) volume := by
        have hcont : Continuous (fun y => ρ m (x - y)) :=
          ((hρ_sm m).continuous).comp (continuous_const.sub continuous_id)
        have hcs : HasCompactSupport (fun y => ρ m (x - y)) := by
          refine (isCompact_closedBall x (capStdBump n m).rOut).of_isClosed_subset
            (isClosed_tsupport _) ?_
          refine closure_minimal ?_ isClosed_closedBall
          intro z hz
          have hz' : x - z ∈ Function.support (ρ m) := hz
          rw [(capStdBump n m).support_normed_eq, mem_ball_zero_iff] at hz'
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
          exact hz'.le
        exact hg_loc.integrable_smul_left_of_hasCompactSupport hcont hcs
      have hvec : WithLp.toLp 2 (fun i : Fin n =>
          fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f) x (EuclideanSpace.single i 1)) =
          ∫ y, ρ m (x - y) • g y := by
        ext i
        rw [WithLp.ofLp_toLp, hcoord i]
        have hproj := (EuclideanSpace.proj i).integral_comp_comm hint_g
        have h1 : (∫ y, ρ m (x - y) • g y) i = ∫ y, ρ m (x - y) * g y i := by
          simpa [EuclideanSpace.proj] using hproj.symm
        rw [h1]
        exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
      calc ‖fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f) x‖
          ≤ ‖WithLp.toLp 2 (fun i : Fin n =>
              fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f) x (EuclideanSpace.single i 1))‖ :=
            opNorm_le_norm_coord _
        _ = ‖∫ y, ρ m (x - y) • g y‖ := by rw [hvec]
        _ ≤ ∫ y, ‖ρ m (x - y) • g y‖ := norm_integral_le_integral_norm _
        _ = ∫ y, ρ m (x - y) * ‖g y‖ := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [norm_smul, Real.norm_of_nonneg (hρ_nn m (x - y))]
        _ = (ρ m ⋆[lsmul ℝ ℝ, volume] (fun y => ‖g y‖)) x := by
            rw [convolution_def]
            have hchg := integral_sub_left_eq_self
              (fun t => ρ m t * ‖g (x - t)‖) (volume : Measure (Euc n)) x
            simpa [lsmul_apply, smul_eq_mul, sub_sub_cancel] using hchg
    have hgrad_eLp : eLpNorm (fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f)) (ENNReal.ofReal p) volume ≤
        eLpNorm g (ENNReal.ofReal p) volume := by
      have h1 : eLpNorm (fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f)) (ENNReal.ofReal p) volume ≤
          eLpNorm (ρ m ⋆[lsmul ℝ ℝ, volume] (fun y => ‖g y‖)) (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono_ae
          (hu_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        exact (hgrad_le x).trans (le_abs_self _)
      calc eLpNorm (fderiv ℝ (ρ m ⋆[lsmul ℝ ℝ, volume] f)) (ENNReal.ofReal p) volume
          ≤ eLpNorm (ρ m ⋆[lsmul ℝ ℝ, volume] (fun y => ‖g y‖)) (ENNReal.ofReal p) volume := h1
        _ ≤ eLpNorm (fun y => ‖g y‖) (ENNReal.ofReal p) volume := h_norm_g m
        _ = eLpNorm g (ENNReal.ofReal p) volume := eLpNorm_norm g hg.aestronglyMeasurable
    exact (hC hu_cd hu_supp).trans (mul_le_mul' le_rfl hgrad_eLp)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_atTop_zero.mp h_tend_f) (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)
  have htri : eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
      eLpNorm (ρ m ⋆[lsmul ℝ ℝ, volume] f)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume +
      eLpNorm (fun x => (ρ m ⋆[lsmul ℝ ℝ, volume] f) x - f x)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    have h1 := eLpNorm_add_le
      (f := ρ m ⋆[lsmul ℝ ℝ, volume] f)
      (g := -(fun x => (ρ m ⋆[lsmul ℝ ℝ, volume] f) x - f x))
      (μ := volume) hpStar1
    have h2 : (ρ m ⋆[lsmul ℝ ℝ, volume] f) +
        -(fun x => (ρ m ⋆[lsmul ℝ ℝ, volume] f) x - f x) = f := by ext x; simp
    rw [h2, eLpNorm_neg] at h1
    exact h1
  exact htri.trans (add_le_add (hstep m) (hm m le_rfl))

private def cutoffBump (n : ℕ) : ContDiffBump (0 : Euc n) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- **Gagliardo–Nirenberg–Sobolev inequality for signed weak-gradient pairs**
(Evans–Gariepy, `evansgariepy2015`, Section 4.7.1, proof of Theorem 4.12(ii), printed p. 172).
For $1 \le p < n$ and $p^* = np / (n - p)$, there is a constant $C > 0$ depending only on $n$ and
$p$ such that every $f \in L^{p^*}(\mathbb{R}^n)$ with weak gradient $g \in L^p(\mathbb{R}^n;
\mathbb{R}^n)$ satisfies $\|f\|_{L^{p^*}} \le C \|g\|_{L^p}$. No sign condition on $f$ is
needed: the membership of `f` in $L^{p^*}$ and of `g` in $L^p$ is assumed explicitly, and the
weak gradient is the integral identity `HasWeakGradient`. -/
theorem gagliardo_nirenberg_of_hasWeakGradient {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}
        {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        MemLp f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume →
        MemLp g (ENNReal.ofReal p) volume → HasWeakGradient f g →
          eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
            ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hpn_e : ENNReal.ofReal p < (n : ℝ≥0∞) := p_ennreal_lt_n hp hpn
  have hpStar_eq := pStar_ennreal_eq hp hpn
  obtain ⟨C, hC_pos, hC⟩ := gagliardo_nirenberg_sobolev_c1 (n := n) hp1 hpn_e
  rw [hpStar_eq] at hC
  refine ⟨C, hC_pos, fun {f} {g} hf_mem hg_mem hweak => ?_⟩
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_of_memLp_pStar hp hpn hf_mem
  have hg_loc : LocallyIntegrable g volume := locallyIntegrable_of_memLp_p hp hg_mem
  set b := cutoffBump n
  obtain ⟨M, hM_nn, hM_bound⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ b x‖ ≤ M := by
    have hcont : Continuous (fun x => ‖fderiv ℝ b x‖) :=
      (b.contDiff.continuous_fderiv one_ne_zero).norm
    have hsupp : HasCompactSupport (fun x => ‖fderiv ℝ b x‖) :=
      (b.hasCompactSupport.fderiv ℝ).norm
    obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp
    exact ⟨‖fderiv ℝ b x₀‖, norm_nonneg _, hx₀⟩
  have hpStar_pos : 0 < (n : ℝ) * p / ((n : ℝ) - p) :=
    div_pos (mul_pos (by linarith) hp_pos) (sub_pos.mpr hpn)
  have hpS_ne0 : ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
  have hpS_ne_top : ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)) ≠ ⊤ := ENNReal.ofReal_ne_top
  set cM : ℝ≥0∞ := ENNReal.ofReal
    (M * (2 * (volume (Metric.ball (0 : Euc n) 1)).toReal ^ ((1 : ℝ) / n)))
  have hstep_k : ∀ k : ℕ,
      let R : ℝ := (k : ℝ) + 1
      let ζ : Euc n → ℝ := fun x => b (R⁻¹ • x)
      eLpNorm (fun x => f x * ζ x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
        ENNReal.ofReal C * (eLpNorm g (ENNReal.ofReal p) volume +
          cM * eLpNorm ((Metric.ball (0 : Euc n) R)ᶜ.indicator f)
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume) := by
    intro k
    set R : ℝ := (k : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    set ζ : Euc n → ℝ := fun x => b (R⁻¹ • x)
    have hζ_cd : ContDiff ℝ 1 ζ := (b.contDiff (n := 1)).comp (contDiff_id.const_smul R⁻¹)
    have hζ_le1 : ∀ x, |ζ x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (b.nonneg' _)]; exact b.le_one
    have hζ_supp_sub : tsupport ζ ⊆ Metric.closedBall 0 (2 * R) := by
      refine closure_minimal ?_ isClosed_closedBall
      intro x hx
      have h1 : R⁻¹ • x ∈ Function.support b := hx
      rw [b.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
          hR_pos.le)]
        at h1
      rw [mem_closedBall_zero_iff]
      have h2 : ‖x‖ < b.rOut * R := by
        have := (inv_mul_lt_iff₀ hR_pos).mp h1; linarith
      simpa [b, cutoffBump, mul_comm] using h2.le
    have hζ_cs : HasCompactSupport ζ :=
      (isCompact_closedBall 0 (2 * R)).of_isClosed_subset (isClosed_tsupport _) hζ_supp_sub
    have hfζ_cs : HasCompactSupport (fun x => f x * ζ x) := hζ_cs.mul_left
    have hfζ_mem : MemLp (fun x => f x * ζ x)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
      refine hf_mem.norm.mono' (hf_mem.aestronglyMeasurable.mul
          hζ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hζ_le1 x)
    set dζ : Euc n → Euc n := fun x =>
      WithLp.toLp 2 (fun i : Fin n => fderiv ℝ ζ x (EuclideanSpace.single i 1))
    have hdζ_norm : ∀ x, ‖dζ x‖ ≤ M / R := by
      intro x
      have hfd : fderiv ℝ ζ x = R⁻¹ • fderiv ℝ b (R⁻¹ • x) := by
        have h1 := ((b.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Euc n => R⁻¹ • y)
            (R⁻¹ • ContinuousLinearMap.id ℝ (Euc n)) x :=
          (hasFDerivAt_id x).const_smul R⁻¹
        have h3 : HasFDerivAt ζ ((fderiv ℝ b (R⁻¹ • x)).comp
            (R⁻¹ • ContinuousLinearMap.id ℝ (Euc n))) x := h1.comp x h2
        rw [h3.fderiv]
        ext v; simp
      calc ‖dζ x‖ ≤ ‖fderiv ℝ ζ x‖ := norm_coord_le_opNorm _
        _ = ‖R⁻¹ • fderiv ℝ b (R⁻¹ • x)‖ := by rw [hfd]
        _ = R⁻¹ * ‖fderiv ℝ b (R⁻¹ • x)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        _ ≤ R⁻¹ * M := mul_le_mul_of_nonneg_left (hM_bound _) (inv_nonneg.mpr hR_pos.le)
        _ = M / R := by rw [div_eq_inv_mul]
    have hdζ_zero_ball : ∀ x ∈ Metric.ball (0 : Euc n) R, dζ x = 0 := by
      intro x hx
      have heq : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        apply b.one_of_mem_closedBall
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        have hy' : ‖y‖ < R := by simpa [mem_ball_zero_iff] using hy
        have hle : R⁻¹ * ‖y‖ ≤ 1 := by
          rw [inv_mul_le_iff₀ hR_pos, mul_one]; exact hy'.le
        simpa [b, cutoffBump] using hle
      have hfd0 : fderiv ℝ ζ x = 0 := by rw [heq.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
      ext i; simp [dζ, hfd0]
    have hdζ_zero_out : ∀ x, x ∉ Metric.closedBall (0 : Euc n) (2 * R) → dζ x = 0 := by
      intro x hx
      have hfd0 : fderiv ℝ ζ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (hζ_supp_sub (tsupport_fderiv_subset ℝ h))
      ext i; simp [dζ, hfd0]
    set A : Set (Euc n) := Metric.closedBall (0 : Euc n) (2 * R) \ Metric.ball (0 : Euc n) R
    have hA_meas : MeasurableSet A := isClosed_closedBall.measurableSet.diff
        isOpen_ball.measurableSet
    have hfdζ_bound : ∀ x, ‖f x • dζ x‖ ≤ (M / R) * ‖A.indicator f x‖ := by
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, norm_smul]
        calc ‖f x‖ * ‖dζ x‖ ≤ ‖f x‖ * (M / R) :=
              mul_le_mul_of_nonneg_left (hdζ_norm x) (norm_nonneg _)
          _ = (M / R) * ‖f x‖ := mul_comm _ _
      · have h0 : dζ x = 0 := by
          by_cases h1 : x ∈ Metric.closedBall (0 : Euc n) (2 * R)
          · have h2 : x ∈ Metric.ball (0 : Euc n) R := by by_contra hc; exact hx ⟨h1, hc⟩
            exact hdζ_zero_ball x h2
          · exact hdζ_zero_out x h1
        rw [h0, smul_zero, norm_zero]
        exact mul_nonneg (div_nonneg hM_nn hR_pos.le) (norm_nonneg _)
    have hholder_A :
        eLpNorm (A.indicator f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (2 * (volume (Metric.ball (0 : Euc n) 1)).toReal ^ ((1 : ℝ) / n) * R) *
            eLpNorm ((Metric.ball (0 : Euc n) R)ᶜ.indicator f)
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
      have hn_pos : (0 : ℝ) < n := by linarith
      have hsub_pos : 0 < (n : ℝ) - p := sub_pos.mpr hpn
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
      have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      have hconj : Real.HolderConjugate ((n : ℝ) / ((n : ℝ) - p)) ((n : ℝ) / p) := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hsub_pos]; linarith
        · field_simp; ring
      have h_lint :
          ∫⁻ x, ‖A.indicator f x‖ₑ ^ p ≤
            (∫⁻ x, (‖A.indicator f x‖ₑ ^ p) ^ ((n : ℝ) / ((n : ℝ) - p))) ^ (((n : ℝ) - p) / n) *
            (∫⁻ x, (A.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ ((n : ℝ) / p)) ^ (p / n) := by
        have h_eq : ∀ x, ‖A.indicator f x‖ₑ ^ p =
            (‖A.indicator f x‖ₑ ^ p) * (A.indicator (fun _ => (1 : ℝ≥0∞)) x) := by
          intro x
          by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx, ENNReal.zero_rpow_of_pos hp_pos]
        have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
          ((hf_mem.aestronglyMeasurable.indicator hA_meas).enorm.pow_const p)
          ((aemeasurable_const (b := (1 : ℝ≥0∞))).indicator hA_meas)
        calc ∫⁻ x, ‖A.indicator f x‖ₑ ^ p
            = ∫⁻ x, (‖A.indicator f x‖ₑ ^ p) * (A.indicator (fun _ => (1 : ℝ≥0∞)) x) :=
              lintegral_congr h_eq
          _ ≤ _ := by simpa [one_div_div] using h1
      have h_pow1 : ∀ x, (‖A.indicator f x‖ₑ ^ p) ^ ((n : ℝ) / ((n : ℝ) - p)) =
          ‖A.indicator f x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p)) := fun x => by
        rw [← ENNReal.rpow_mul]; congr 1; ring
      have h_pow2 : ∀ x, (A.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ ((n : ℝ) / p) =
          A.indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx, ENNReal.zero_rpow_of_pos (div_pos hn_pos hp_pos)]
      simp_rw [h_pow1, h_pow2] at h_lint
      rw [show (∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x) = volume A from
        lintegral_indicator_one hA_meas] at h_lint
      have hn_nat_pos : 0 < n := by exact_mod_cast hn_pos
      have : Nonempty (Fin n) := ⟨⟨0, hn_nat_pos⟩⟩
      have hvolA : volume A ≤ ENNReal.ofReal ((2 * R) ^ n) * volume (Metric.ball (0 : Euc n) 1) :=
          by
        calc volume A ≤ volume (Metric.closedBall (0 : Euc n) (2 * R)) := measure_mono diff_subset
          _ = ENNReal.ofReal ((2 * R) ^ Module.finrank ℝ (Euc n)) *
                volume (Metric.ball (0 : Euc n) 1) := by
              rw [InnerProductSpace.volume_closedBall, InnerProductSpace.volume_ball,
                ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow (by positivity)]
          _ = ENNReal.ofReal ((2 * R) ^ n) * volume (Metric.ball (0 : Euc n) 1) := by
              rw [finrank_euclideanSpace_fin]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 hp_ne_top
          (hf_mem.aestronglyMeasurable.indicator hA_meas),
        eLpNorm_eq_lintegral_rpow_enorm_toReal hpS_ne0 hpS_ne_top
          (hf_mem.aestronglyMeasurable.indicator isOpen_ball.measurableSet.compl),
        ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hpStar_pos.le]
      have hA_sub : A ⊆ (Metric.ball (0 : Euc n) R)ᶜ := fun x hx => hx.2
      have h_ind_le : ∫⁻ x, ‖A.indicator f x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p)) ≤
          ∫⁻ x, ‖(Metric.ball (0 : Euc n) R)ᶜ.indicator f x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p)) := by
        refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hpStar_pos.le
        by_cases hx : x ∈ A
        · simp [hx, hA_sub hx]
        · simp [hx]
      have h_vol_fin : volume (Metric.ball (0 : Euc n) 1) ≠ ⊤ := measure_ball_lt_top.ne
      calc (∫⁻ x, ‖A.indicator f x‖ₑ ^ p) ^ (1 / p)
          ≤ ((∫⁻ x, ‖A.indicator f x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p))) ^ (((n : ℝ) - p) / n) *
              (volume A) ^ (p / n)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow h_lint (by positivity)
        _ = (∫⁻ x, ‖A.indicator f x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p))) ^
              (1 / ((n : ℝ) * p / ((n : ℝ) - p))) * (volume A) ^ ((1 : ℝ) / n) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            congr 2 <;> field_simp
        _ = (volume A) ^ ((1 : ℝ) / n) *
              (∫⁻ x, ‖A.indicator f x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p))) ^
                (1 / ((n : ℝ) * p / ((n : ℝ) - p))) := mul_comm _ _
        _ ≤ (ENNReal.ofReal ((2 * R) ^ n) * volume (Metric.ball (0 : Euc n) 1)) ^ ((1 : ℝ) / n) *
              (∫⁻ x, ‖(Metric.ball (0 : Euc n) R)ᶜ.indicator f x‖ₑ ^
                ((n : ℝ) * p / ((n : ℝ) - p))) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hvolA (by positivity))
              (ENNReal.rpow_le_rpow h_ind_le (by positivity))
        _ = ENNReal.ofReal (2 * (volume (Metric.ball (0 : Euc n) 1)).toReal ^ ((1 : ℝ) / n) * R) *
              (∫⁻ x, ‖(Metric.ball (0 : Euc n) R)ᶜ.indicator f x‖ₑ ^
                ((n : ℝ) * p / ((n : ℝ) - p))) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) := by
            congr 1
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * R) ^ n) (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hn_pos.ne', Real.rpow_one,
              ← ENNReal.ofReal_toReal h_vol_fin,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
            ring
    have hcont_dζ : Continuous dζ := by
      refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
      exact continuous_pi fun i =>
        (hζ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hfdζ_eLp : eLpNorm (fun x => f x • dζ x) (ENNReal.ofReal p) volume ≤
        cM * eLpNorm ((Metric.ball (0 : Euc n) R)ᶜ.indicator f)
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
      have h1 : eLpNorm (fun x => f x • dζ x) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (M / R) * eLpNorm (A.indicator f) (ENNReal.ofReal p) volume := by
        calc eLpNorm (fun x => f x • dζ x) (ENNReal.ofReal p) volume
            ≤ eLpNorm ((M / R) • A.indicator f) (ENNReal.ofReal p) volume := by
              refine eLpNorm_mono_ae
                (hf_mem.aestronglyMeasurable.smul hcont_dζ.aestronglyMeasurable)
                (Eventually.of_forall fun x => ?_)
              simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (div_nonneg hM_nn hR_pos.le)]
              have := hfdζ_bound x
              rwa [norm_smul] at this
          _ = ENNReal.ofReal (M / R) * eLpNorm (A.indicator f) (ENNReal.ofReal p) volume := by
              rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (div_nonneg hM_nn hR_pos.le)]
      calc eLpNorm (fun x => f x • dζ x) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (M / R) *
              (ENNReal.ofReal (2 * (volume (Metric.ball (0 : Euc n) 1)).toReal ^ ((1 : ℝ) / n) * R)
                  *
                eLpNorm ((Metric.ball (0 : Euc n) R)ᶜ.indicator f)
                  (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume) :=
            h1.trans (mul_le_mul' le_rfl hholder_A)
        _ = cM * eLpNorm ((Metric.ball (0 : Euc n) R)ᶜ.indicator f)
                (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hM_nn hR_pos.le)]
            congr 2; field_simp
    have hfdζ_mem : MemLp (fun x => f x • dζ x) (ENNReal.ofReal p) volume := by
      refine hfdζ_eLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact (hf_mem.indicator isOpen_ball.measurableSet.compl.nullMeasurableSet).eLpNorm_lt_top
    have hζg_mem : MemLp (fun x => ζ x • g x) (ENNReal.ofReal p) volume := by
      refine hg_mem.norm.mono'
        (hζ_cd.continuous.aestronglyMeasurable.smul hg_mem.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hζ_le1 x)
    have hg_tot_mem : MemLp (fun x => ζ x • g x + f x • dζ x) (ENNReal.ofReal p) volume :=
      hζg_mem.add hfdζ_mem
    have hweak_k := hasWeakGradient_mul_smooth hf_loc hg_loc hweak hζ_cd
    have hgns_k := gns_compactSupport hp hpn hC hfζ_mem hg_tot_mem hweak_k hfζ_cs
    have hg_tot_le : eLpNorm (fun x => ζ x • g x + f x • dζ x) (ENNReal.ofReal p) volume ≤
        eLpNorm g (ENNReal.ofReal p) volume +
        cM * eLpNorm ((Metric.ball (0 : Euc n) R)ᶜ.indicator f)
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
      have htri := eLpNorm_add_le (f := fun x => ζ x • g x) (g := fun x => f x • dζ x)
        (μ := volume) hp1
      have hζg_le : eLpNorm (fun x => ζ x • g x) (ENNReal.ofReal p) volume ≤
          eLpNorm g (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono_ae hζg_mem.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζ_le1 x)
      exact htri.trans (add_le_add hζg_le hfdζ_eLp)
    exact hgns_k.trans (mul_le_mul' le_rfl hg_tot_le)
  -- Tail tends to 0 by dominated convergence on the measurable representative `f'`
  let f' := hf_mem.aestronglyMeasurable.mk f
  have hf'_ae : f =ᵐ[volume] f' := hf_mem.aestronglyMeasurable.ae_eq_mk
  have hf'_m : Measurable f' := hf_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have htail_zero : Tendsto
      (fun k : ℕ => eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume)
      atTop (𝓝 0) := by
    have h_lint_zero : Tendsto
        (fun k : ℕ => ∫⁻ x, ‖(Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f' x‖ₑ ^
          ((n : ℝ) * p / ((n : ℝ) - p)))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∫⁻ _ : Euc n, (0 : ℝ≥0∞) by simp]
      refine tendsto_lintegral_of_dominated_convergence
        (fun x => ‖f' x‖ₑ ^ ((n : ℝ) * p / ((n : ℝ) - p))) ?_ ?_ ?_ ?_
      · intro k
        exact ((hf'_m.indicator isOpen_ball.measurableSet.compl).enorm.pow_const _)
      · intro k
        filter_upwards with x
        refine ENNReal.rpow_le_rpow ?_ hpStar_pos.le
        by_cases hx : x ∈ (Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ <;> simp [hx]
      · have hfin : eLpNorm f' (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume < ⊤ := by
          rw [← eLpNorm_congr_ae hf'_ae]; exact hf_mem
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpS_ne0 hpS_ne_top hf'_m.aestronglyMeasurable,
          ENNReal.toReal_ofReal hpStar_pos.le] at hfin
        by_contra htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpStar_pos)] at hfin
        exact lt_irrefl ⊤ hfin
      · filter_upwards with x
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hmem : x ∈ Metric.ball (0 : Euc n) ((k : ℝ) + 1) := by
          rw [mem_ball_zero_iff]
          have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        simp [hmem, ENNReal.zero_rpow_of_pos hpStar_pos]
    have hrhs_eq : ∀ k : ℕ,
        eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume =
          (∫⁻ x, ‖(Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f' x‖ₑ ^
            ((n : ℝ) * p / ((n : ℝ) - p))) ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p))) := fun k => by
      have hind_ae : (Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f =ᵐ[volume]
          (Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f' :=
        hf'_ae.mono fun x hx => by
          by_cases hmem : x ∈ (Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ <;> simp [hmem, hx]
      rw [eLpNorm_congr_ae hind_ae,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hpS_ne0 hpS_ne_top
          (hf'_m.indicator isOpen_ball.measurableSet.compl).aestronglyMeasurable,
        ENNReal.toReal_ofReal hpStar_pos.le]
    simp_rw [hrhs_eq]
    have hcont_pow : Tendsto
        (fun x : ℝ≥0∞ => x ^ (1 / ((n : ℝ) * p / ((n : ℝ) - p)))) (𝓝 0) (𝓝 0) := by
      have h0 := (ENNReal.continuous_rpow_const
        (y := 1 / ((n : ℝ) * p / ((n : ℝ) - p)))).continuousAt (x := (0 : ℝ≥0∞)) |>.tendsto
      rwa [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpStar_pos)] at h0
    exact hcont_pow.comp h_lint_zero
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h_ball_eq : ∀ k : ℕ,
      eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1)).indicator f)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
      eLpNorm (fun x => f x * b ((((k : ℝ) + 1)⁻¹) • x))
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    intro k
    refine eLpNorm_mono_ae (hf_mem.aestronglyMeasurable.indicator isOpen_ball.measurableSet)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Euc n) ((k : ℝ) + 1)
    · rw [Set.indicator_of_mem hx]
      have h1 : b ((((k : ℝ) + 1)⁻¹) • x) = 1 := by
        apply b.one_of_mem_closedBall
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hx' : ‖x‖ < (k : ℝ) + 1 := by simpa [mem_ball_zero_iff] using hx
        have hle : ((k : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hx'.le
        simpa [b, cutoffBump] using hle
      rw [h1, mul_one]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have htri_f : ∀ k : ℕ,
      eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume +
        (ENNReal.ofReal C * cM + 1) *
          eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
    intro k
    have hsplit : f = (Metric.ball (0 : Euc n) ((k : ℝ) + 1)).indicator f +
        (Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f := by
      ext x; simp only [Pi.add_apply]
      by_cases hx : x ∈ Metric.ball (0 : Euc n) ((k : ℝ) + 1) <;> simp [hx]
    have h1 := eLpNorm_add_le
      (f := (Metric.ball (0 : Euc n) ((k : ℝ) + 1)).indicator f)
      (g := (Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
      (μ := volume) (one_le_pStar hp hpn)
    rw [← hsplit] at h1
    have h2 := h1.trans (add_le_add ((h_ball_eq k).trans (hstep_k k)) le_rfl)
    calc eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume
        ≤ ENNReal.ofReal C * (eLpNorm g (ENNReal.ofReal p) volume +
            cM * eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume) +
          eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := h2
      _ = ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume +
          (ENNReal.ofReal C * cM + 1) *
            eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := by
          rw [mul_add, add_assoc, add_mul, one_mul, mul_assoc]
  have hcoef_ne_top : ENNReal.ofReal C * cM + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.one_ne_top⟩
  have hcoef_pos : 0 < ENNReal.ofReal C * cM + 1 := lt_of_lt_of_le zero_lt_one le_add_self
  have hδ_pos : 0 < (ε : ℝ≥0∞) / (ENNReal.ofReal C * cM + 1) :=
    ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') hcoef_ne_top
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.mp htail_zero) _ hδ_pos
  calc eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume
      ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume +
          (ENNReal.ofReal C * cM + 1) *
            eLpNorm ((Metric.ball (0 : Euc n) ((k : ℝ) + 1))ᶜ.indicator f)
              (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume := htri_f k
    _ ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume +
          (ENNReal.ofReal C * cM + 1) * ((ε : ℝ≥0∞) / (ENNReal.ofReal C * cM + 1)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (hk k le_rfl))
    _ = ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume + (ε : ℝ≥0∞) := by
        rw [ENNReal.mul_div_cancel hcoef_pos.ne' hcoef_ne_top]


/-- **Theorem 4.12(ii) (Gagliardo–Nirenberg–Sobolev inequality on $K^p$)**
(Evans–Gariepy, `evansgariepy2015`, Section 4.7.1, printed p. 172). For $1 \le p < n$ and
$p^* = np / (n - p)$, there is a constant $C > 0$ depending only on $n$ and $p$ such that every
$(f, g)$ in $K^p(\mathbb{R}^n)$ satisfies
$\|f\|_{L^{p^*}(\mathbb{R}^n)} \le C \|g\|_{L^p(\mathbb{R}^n)}$. -/
theorem inCapacitySpace_gagliardo_nirenberg {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}
        {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        InCapacitySpace p f g →
          eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) volume ≤
            ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC_pos, hC⟩ := gagliardo_nirenberg_of_hasWeakGradient (n := n) hp hpn
  exact ⟨C, hC_pos, fun {_} {_} hfg => hC hfg.2.1 hfg.2.2.1 hfg.2.2.2⟩

end
end AnalysisBase.Sobolev
