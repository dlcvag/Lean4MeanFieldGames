/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Torus
import AnalysisBase.FunctionalAnalysis.SeparableDualPi
import AnalysisBase.Sobolev.TorusDensity

/-!
# Second-order Sobolev space `W^{2,p}` on the normalized torus

We build `AnalysisBase.Sobolev.TorusW2p.W2p d p` for every dimension `d : ℕ` and every exponent
`1 ≤ p ≤ ∞` as the closed consistency graph inside `Torus.W1p d p × (Fin d → Torus.W1p d p)`,
consisting of pairs `(u, g)` such that `Torus.value (g j) = Torus.gradient j u` for every
`j : Fin d`.

This reuses the weak-derivative graph, uniqueness, reflexivity, dual separability, and norm
infrastructure of `AnalysisBase.Sobolev.Torus`, corresponding to L. C. Evans,
*Partial Differential Equations*, 2nd ed., Section 5.2, and D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Section 7.5.

## Main declarations

* `HasWeakHessian` and `HasWeakLaplacian`: integrable weak Hessian and distributional Laplacian
  relations on `UnitAddTorus (Fin d)`.
* `W2p d p`: second-order Sobolev space with continuous projections `toW1p`, `gradW1p`, `value`,
  `gradient`, `hessian`, and `laplacian`.
* `hasWeakHessian_unique`, `hessian_comm`: uniqueness and Schwarz symmetry `∂ᵢ∂ⱼu = ∂ⱼ∂ᵢu`.
* `norm_eq`, `weakHessianGraph_closed`, `CompleteSpace (W2p d p)`: norm characterization and
  completeness.
* `hasWeakHessian_of_strong_limit`, `hasWeakHessian_of_weak_limit`, `reflexive`,
  `exists_subseq_weakly_tendsto`, `exists_w2p_of_bounded_weak_limit`: closure under strong and weak
  limits and weak compactness of bounded sequences for `1 < p < ∞`.
* `monoExponentLp`, `monoExponentW1p`, `monoExponent`: continuous inclusions from `L^q`, `W^{1,q}`,
  and `W^{2,q}` into `L^p`, `W^{1,p}`, and `W^{2,p}` for `1 ≤ p ≤ q ≤ ∞`.
* `ofSmooth`, `integral_value_mul_laplacian_eq`, `hasWeakLaplacian`: embedding of `SmoothPeriodic`
  and identification of the weak Laplacian with `∑ i, ∂ᵢ∂ᵢ u`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev

namespace AnalysisBase.Sobolev.TorusW2p

noncomputable section

/-! ### Classical second-order smooth periodic tests -/

/-- The `i`-th classical partial derivative of a smooth periodic test, as a `SmoothPeriodic`. -/
def smoothPartialDeriv {d : ℕ} (i : Fin d) (φ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun := partialDeriv i φ
  smooth := (φ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  periodic := φ.periodic.partialDeriv i

/-- Pointwise torus evaluation of the `(i, j)`-th classical partial derivative `∂ᵢ ∂ⱼ φ`. -/
def smoothSecondDerivToTorus {d : ℕ} (i j : Fin d) (φ : SmoothPeriodic d) :
    UnitAddTorus (Fin d) → ℝ :=
  (smoothPartialDeriv j φ).derivToTorus i

/-- The classical Euclidean Laplacian of a smooth periodic test, as a `SmoothPeriodic`. -/
def smoothLaplacian {d : ℕ} (φ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := ∑ i : Fin d, partialDeriv i (smoothPartialDeriv i φ) x
  smooth := ContDiff.sum fun i _ =>
    ((smoothPartialDeriv i φ).smooth.fderiv_right (by simp)).clm_apply contDiff_const
  periodic k x := by
    dsimp only
    exact Finset.sum_congr rfl fun i _ => (smoothPartialDeriv i φ).periodic.partialDeriv i k x

/-- Pointwise torus evaluation of the classical Laplacian `Δφ = ∑ᵢ ∂ᵢ∂ᵢφ`. -/
def smoothLaplacianToTorus {d : ℕ} (φ : SmoothPeriodic d) : UnitAddTorus (Fin d) → ℝ :=
  (smoothLaplacian φ).toTorus

/-- Classical Schwarz symmetry for smooth periodic functions: `∂ⱼ ∂ᵢ φ = ∂ᵢ ∂ⱼ φ`. -/
theorem partialDeriv_smoothPartialDeriv_comm {d : ℕ} (i j : Fin d) (φ : SmoothPeriodic d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv j (smoothPartialDeriv i φ) x = partialDeriv i (smoothPartialDeriv j φ) x := by
  have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((φ.smooth.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
  have heq (a b : Fin d) :
      partialDeriv a (smoothPartialDeriv b φ) x =
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt).comp x hfd
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))) ∘
      fderiv ℝ φ) x (EuclideanSpace.single a 1) = _
    rw [hcomp.fderiv]
    rfl
  rw [heq j i, heq i j]
  exact (φ.smooth.contDiffAt.isSymmSndFDerivAt
    (by simp : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞))).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Torus descent of second partial derivatives commutes in the derivative indices. -/
theorem smoothSecondDerivToTorus_comm {d : ℕ} (i j : Fin d) (φ : SmoothPeriodic d) :
    smoothSecondDerivToTorus i j φ = smoothSecondDerivToTorus j i φ := by
  ext x
  exact partialDeriv_smoothPartialDeriv_comm j i φ (torusSection d x)

/-! ### Uniqueness from smooth periodic tests and weak second-order relations -/

/-- Integrable torus functions agreeing against all `SmoothPeriodic` tests are a.e. equal. -/
theorem ae_eq_of_forall_integral_smoothPeriodic_eq {d : ℕ}
    {g g' : UnitAddTorus (Fin d) → ℝ}
    (hg : Integrable g (torusMeasure d)) (hg' : Integrable g' (torusMeasure d))
    (h : ∀ φ : SmoothPeriodic d,
      (∫ x, g x * φ.toTorus x ∂torusMeasure d) =
        ∫ x, g' x * φ.toTorus x ∂torusMeasure d) :
    g =ᵐ[torusMeasure d] g' := by
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun x => torusQuotient d (WithLp.toLp 2 x)
  have hmp : MeasurePreserving q (volume.restrict (piCell d)) (torusMeasure d) :=
    (torusQuotient_measurePreserving d).comp (toLp_cell_measurePreserving d)
  have hae : (g ∘ q) =ᵐ[volume.restrict (piCell d)] (g' ∘ q) := by
    apply TorusBump.ae_eq_of_integral_smoothPeriodic_eq
      (hmp.integrable_comp_of_integrable hg)
      (hmp.integrable_comp_of_integrable hg')
    intro φ
    have ht (G : UnitAddTorus (Fin d) → ℝ) :
        (∫ x in piCell d, G (q x) * φ (WithLp.toLp 2 x)) =
          ∫ x, G x * φ.toTorus x ∂torusMeasure d := by
      have h1 := (toLp_cell_measurePreserving d).integral_comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
        (fun x => G (torusQuotient d x) * φ x)
      have h2 := integral_lift d (fun x => G x * φ.toTorus x)
      simp only [φ.toTorus_lift] at h1 h2
      exact h1.trans h2.symm
    exact (ht g).trans ((h φ).trans (ht g').symm)
  have hz : eLpNorm (fun x => g x - g' x) 1 (torusMeasure d) = 0 := by
    rw [← quotient_eLpNorm d, ← euclideanCell_eLpNorm d]
    exact eLpNorm_eq_zero_of_ae_zero (hae.mono fun x hx => sub_eq_zero.mpr hx)
  have hzero := (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp hz
  exact hzero.mono fun x hx => sub_eq_zero.mp hx

/-- Weak second-order derivatives on `UnitAddTorus (Fin d)`: `g i = ∂ᵢ f` and `h i j = ∂ᵢ g j`. -/
def HasWeakHessian {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ)
    (g : Fin d → UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ i, HasWeakDeriv i f (g i)) ∧ ∀ i j, HasWeakDeriv i (g j) (h i j)

/-- Weak (distributional) Laplacian on `UnitAddTorus (Fin d)`: `∫ u Δφ = ∫ g φ` for all
smooth periodic tests `φ`. -/
def HasWeakLaplacian {d : ℕ} (u g : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable u (torusMeasure d) ∧ Integrable g (torusMeasure d) ∧
    ∀ φ : SmoothPeriodic d,
      (∫ x, u x * smoothLaplacianToTorus φ x ∂torusMeasure d) =
        ∫ x, g x * φ.toTorus x ∂torusMeasure d

/-- Almost-everywhere congruence preserves `HasWeakHessian`. -/
theorem hasWeakHessian_congr {d : ℕ}
    {f f' : UnitAddTorus (Fin d) → ℝ}
    {g g' : Fin d → UnitAddTorus (Fin d) → ℝ}
    {h h' : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ}
    (hf : f =ᵐ[torusMeasure d] f')
    (hg : ∀ i, g i =ᵐ[torusMeasure d] g' i)
    (hh : ∀ i j, h i j =ᵐ[torusMeasure d] h' i j) :
    HasWeakHessian f g h ↔ HasWeakHessian f' g' h' := by
  refine ⟨fun hw => ⟨fun i => (hasWeakDeriv_congr hf (hg i)).mp (hw.1 i),
      fun i j => (hasWeakDeriv_congr (hg j) (hh i j)).mp (hw.2 i j)⟩,
    fun hw => ⟨fun i => (hasWeakDeriv_congr hf (hg i)).mpr (hw.1 i),
      fun i j => (hasWeakDeriv_congr (hg j) (hh i j)).mpr (hw.2 i j)⟩⟩

/-- Almost-everywhere congruence preserves `HasWeakLaplacian`. -/
theorem hasWeakLaplacian_congr {d : ℕ}
    {u u' g g' : UnitAddTorus (Fin d) → ℝ}
    (hu : u =ᵐ[torusMeasure d] u') (hg : g =ᵐ[torusMeasure d] g') :
    HasWeakLaplacian u g ↔ HasWeakLaplacian u' g' := by
  have oneWay {a a' b b' : UnitAddTorus (Fin d) → ℝ}
      (ha : a =ᵐ[torusMeasure d] a') (hb : b =ᵐ[torusMeasure d] b')
      (hab : HasWeakLaplacian a b) : HasWeakLaplacian a' b' := by
    refine ⟨hab.1.congr ha, hab.2.1.congr hb, fun φ => ?_⟩
    have h1 := integral_congr_ae (ha.mul (ae_eq_refl (smoothLaplacianToTorus φ)))
    have h2 := integral_congr_ae (hb.mul (ae_eq_refl φ.toTorus))
    exact h1.symm.trans ((hab.2.2 φ).trans h2)
  exact ⟨oneWay hu hg, oneWay hu.symm hg.symm⟩

/-- Uniqueness of weak gradients and weak Hessians up to Haar a.e. equality. -/
theorem hasWeakHessian_unique {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    {g g' : Fin d → UnitAddTorus (Fin d) → ℝ}
    {h h' : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ}
    (hw : HasWeakHessian f g h) (hw' : HasWeakHessian f g' h') :
    (∀ i, g i =ᵐ[torusMeasure d] g' i) ∧ ∀ i j, h i j =ᵐ[torusMeasure d] h' i j := by
  have hg : ∀ i, g i =ᵐ[torusMeasure d] g' i := fun i => (hw.1 i).unique (hw'.1 i)
  refine ⟨hg, fun i j => ?_⟩
  have hij : HasWeakDeriv i (g j) (h' i j) :=
    (hasWeakDeriv_congr (hg j) (ae_eq_refl (h' i j))).mpr (hw'.2 i j)
  exact (hw.2 i j).unique hij

/-- Symmetry of mixed weak second derivatives: `h i j =ᵐ h j i`. -/
theorem hasWeakHessian_symm {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    {g : Fin d → UnitAddTorus (Fin d) → ℝ}
    {h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ}
    (hw : HasWeakHessian f g h) (i j : Fin d) :
    h i j =ᵐ[torusMeasure d] h j i := by
  apply ae_eq_of_forall_integral_smoothPeriodic_eq (hw.2 i j).2.1 (hw.2 j i).2.1
  intro φ
  have hstep (a b : Fin d) :
      (∫ x, h a b x * φ.toTorus x ∂torusMeasure d) =
        ∫ x, f x * smoothSecondDerivToTorus b a φ x ∂torusMeasure d := by
    have h1 := (hw.2 a b).integral_eq φ
    have h2 := (hw.1 b).integral_eq (smoothPartialDeriv a φ)
    have hto : (smoothPartialDeriv a φ).toTorus = φ.derivToTorus a := rfl
    rw [hto] at h2
    rw [h1, h2, neg_neg]
    rfl
  rw [hstep i j, hstep j i, smoothSecondDerivToTorus_comm]

/-- Uniqueness of the weak Laplacian up to Haar a.e. equality. -/
theorem hasWeakLaplacian_unique {d : ℕ} {u g g' : UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakLaplacian u g) (h' : HasWeakLaplacian u g') :
    g =ᵐ[torusMeasure d] g' := by
  apply ae_eq_of_forall_integral_smoothPeriodic_eq h.2.1 h'.2.1
  intro φ
  exact (h.2.2 φ).symm.trans (h'.2.2 φ)

/-! ### The second-order Sobolev space `W2p` built from `Torus.W1p` -/

/-- Function in `W^{1,p}` paired with its `d` first-order derivatives in `W^{1,p}`. -/
abbrev Ambient (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Torus.W1p d p × (Fin d → Torus.W1p d p)

private def consistencyMap (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin d) :
    Ambient d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  (Torus.gradient j).comp
      (ContinuousLinearMap.fst ℝ (Torus.W1p d p) (Fin d → Torus.W1p d p)) -
    (Torus.value (d := d) (p := p)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Torus.W1p d p) j).comp
        (ContinuousLinearMap.snd ℝ (Torus.W1p d p) (Fin d → Torus.W1p d p)))

/-- Graph subspace enforcing consistency `Torus.value (u.2 j) = Torus.gradient j u.1`. -/
def weakHessianGraph (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (Ambient d p) :=
  ⨅ j : Fin d, (consistencyMap d p j).ker

/-- Second-order Sobolev space `W^{2,p}(𝕋ᵈ)` for `1 ≤ p ≤ ∞`. -/
abbrev W2p (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := weakHessianGraph d p

/-- Membership in `weakHessianGraph` holds iff the `j`-th auxiliary `W^{1,p}` component agrees with
the `j`-th weak derivative of the base `W^{1,p}` element. -/
theorem mem_weakHessianGraph_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Ambient d p) :
    u ∈ weakHessianGraph d p ↔ ∀ j : Fin d, Torus.value (u.2 j) = Torus.gradient j u.1 := by
  simp only [weakHessianGraph, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, consistencyMap, sub_apply, ContinuousLinearMap.comp_apply]
  exact forall_congr' fun j => by
    change Torus.gradient j u.1 - Torus.value (u.2 j) = 0 ↔
      Torus.value (u.2 j) = Torus.gradient j u.1
    exact sub_eq_zero.trans eq_comm

/-- Forget the second derivatives, projecting into `Torus.W1p d p`. -/
def toW1p {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] : W2p d p →L[ℝ] Torus.W1p d p :=
  (ContinuousLinearMap.fst ℝ (Torus.W1p d p) (Fin d → Torus.W1p d p)).comp
    (weakHessianGraph d p).subtypeL

/-- Extract the `j`-th partial derivative as a `Torus.W1p d p` element. -/
def gradW1p {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : Fin d) : W2p d p →L[ℝ] Torus.W1p d p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Torus.W1p d p) j).comp
    ((ContinuousLinearMap.snd ℝ (Torus.W1p d p) (Fin d → Torus.W1p d p)).comp
      (weakHessianGraph d p).subtypeL)

/-- Function class in `Lp ℝ p (torusMeasure d)`. -/
def value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] : W2p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  Torus.value.comp toW1p

/-- Extract the `i`-th first-order weak derivative in `Lp ℝ p (torusMeasure d)`. -/
def gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    W2p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  (Torus.gradient i).comp toW1p

/-- Extract the `(i, j)`-th second-order weak derivative `∂ᵢ ∂ⱼ u` in `Lp ℝ p (torusMeasure d)`. -/
def hessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i j : Fin d) :
    W2p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  (Torus.gradient i).comp (gradW1p j)

/-- Weak Laplacian `Δu = ∑ i, ∂ᵢ ∂ᵢ u` in `Lp ℝ p (torusMeasure d)`. -/
def laplacian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] : W2p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  ∑ i : Fin d, hessian i i

/-- Consistency identity: `Torus.value (gradW1p j u) = gradient j u`. -/
theorem gradW1p_value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (j : Fin d) :
    Torus.value (gradW1p j u) = gradient j u :=
  (mem_weakHessianGraph_iff u.val).mp u.property j

/-- First-order weak derivative relation for `u : W2p d p`. -/
theorem hasWeakDeriv_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (i : Fin d) :
    HasWeakDeriv i (value u) (gradient i u) :=
  Torus.hasWeakDeriv (toW1p u) i

/-- Second-order weak derivative relation for `u : W2p d p`. -/
theorem hasWeakDeriv_hessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (i j : Fin d) :
    HasWeakDeriv i (gradient j u) (hessian i j u) := by
  have h := Torus.hasWeakDeriv (gradW1p j u) i
  rwa [gradW1p_value] at h

/-- Every `W2p d p` element satisfies the weak Hessian relation. -/
theorem hasWeakHessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    HasWeakHessian (value u) (fun i => gradient i u) (fun i j => hessian i j u) :=
  ⟨hasWeakDeriv_gradient u, hasWeakDeriv_hessian u⟩

/-- Schwarz symmetry of weak second derivatives in `W2p d p`: `hessian i j u = hessian j i u`. -/
theorem hessian_comm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (i j : Fin d) :
    hessian i j u = hessian j i u :=
  Lp.ext (hasWeakHessian_symm (hasWeakHessian u) i j)

/-! ### Norm, completeness, and injectivity -/

/-- The `W^{2,p}` norm controls the `W^{1,p}` norm. -/
theorem norm_toW1p_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    ‖toW1p u‖ ≤ ‖u‖ :=
  le_max_left _ _

/-- The `W^{2,p}` norm controls each `W^{1,p}` derivative component. -/
theorem norm_gradW1p_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (j : Fin d) :
    ‖gradW1p j u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.val.2 j).trans (le_max_right _ _)

/-- The `W^{2,p}` norm controls the `Lp` function norm. -/
theorem norm_value_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    ‖value u‖ ≤ ‖u‖ :=
  (Torus.norm_value_le (toW1p u)).trans (norm_toW1p_le u)

/-- The `W^{2,p}` norm controls each first-order derivative `Lp` norm. -/
theorem norm_gradient_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (i : Fin d) :
    ‖gradient i u‖ ≤ ‖u‖ :=
  (Torus.norm_gradient_le (toW1p u) i).trans (norm_toW1p_le u)

/-- The `W^{2,p}` norm controls each second-order derivative `Lp` norm. -/
theorem norm_hessian_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (i j : Fin d) :
    ‖hessian i j u‖ ≤ ‖u‖ :=
  (Torus.norm_gradient_le (gradW1p j u) i).trans (norm_gradW1p_le u j)

private theorem value_val {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    Torus.value u.val.1 = value u := rfl

private theorem gradient_val {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (i : Fin d) :
    Torus.gradient i u.val.1 = gradient i u := rfl

private theorem hessian_val {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) (i j : Fin d) :
    Torus.gradient i (u.val.2 j) = hessian i j u := rfl

private theorem norm_val1_le_max {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    ‖u.val.1‖ ≤ max (max ‖value u‖ ‖fun i => gradient i u‖) ‖fun j i => hessian i j u‖ := by
  rw [Torus.norm_eq u.val.1]
  simp only [value_val, gradient_val]
  exact le_max_left _ _

private theorem norm_val2_le_max {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    ‖u.val.2‖ ≤ max (max ‖value u‖ ‖fun i => gradient i u‖) ‖fun j i => hessian i j u‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left
    (le_max_of_le_left (norm_nonneg _)))).mpr fun j => ?_
  have hv : Torus.value (u.val.2 j) = gradient j u := by
    rw [(mem_weakHessianGraph_iff u.val).mp u.property j, gradient_val]
  have hh : (fun i => Torus.gradient i (u.val.2 j)) = fun i => hessian i j u :=
    funext fun i => hessian_val u i j
  have hnorm : ‖u.val.2 j‖ = max ‖gradient j u‖ ‖fun i => hessian i j u‖ :=
    (Torus.norm_eq (u.val.2 j)).trans
      (congrArg₂ max (congrArg norm hv) (congrArg norm hh))
  rw [hnorm]
  exact max_le
    ((norm_le_pi_norm (fun i => gradient i u) j).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((norm_le_pi_norm (fun j i => hessian i j u) j).trans (le_max_right _ _))

/-- Exact characterization of the inherited maximum graph norm on `W2p d p` (including `d = 0`). -/
theorem norm_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    ‖u‖ = max (max ‖value u‖ ‖fun i => gradient i u‖) ‖fun j i => hessian i j u‖ := by
  have hu_norm : ‖u‖ = max ‖u.val.1‖ ‖u.val.2‖ :=
    (Submodule.norm_coe u).symm.trans (Prod.norm_def u.val)
  refine le_antisymm ?_ ?_
  · rw [hu_norm]
    exact max_le (norm_val1_le_max u) (norm_val2_le_max u)
  · refine max_le (max_le (norm_value_le u) ?_) ?_
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr (norm_gradient_le u)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => norm_hessian_le u i j

/-- The weak-Hessian consistency graph is norm closed in `Ambient d p`. -/
theorem weakHessianGraph_closed (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakHessianGraph d p : Set (Ambient d p)) := by
  simp only [weakHessianGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun j => (consistencyMap d p j).isClosed_ker

instance (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (W2p d p) :=
  (weakHessianGraph_closed d p).completeSpace_coe

/-- The `W^{1,p}` projection of `W2p` is injective. -/
theorem toW1p_injective {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (toW1p : W2p d p → Torus.W1p d p) := by
  intro u v huv
  apply Subtype.ext
  apply Prod.ext huv
  funext j
  apply Torus.value_injective
  change Torus.value (gradW1p j u) = Torus.value (gradW1p j v)
  rw [gradW1p_value, gradW1p_value]
  exact congrArg (Torus.gradient j) huv

/-- The `Lp` function projection of `W2p` is injective. -/
theorem value_injective {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : W2p d p → Lp ℝ p (torusMeasure d)) :=
  Torus.value_injective.comp toW1p_injective

/-! ### Constructors and smooth periodic embedding -/

/-- Assemble an element of `W2p d p` from `Lp` representatives satisfying `HasWeakHessian`. -/
def ofWeakHessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : UnitAddTorus (Fin d) → ℝ) (g : Fin d → UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (torusMeasure d)) (hg : ∀ i, MemLp (g i) p (torusMeasure d))
    (hh : ∀ i j, MemLp (h i j) p (torusMeasure d))
    (hw : HasWeakHessian f g h) : W2p d p :=
  let u₁ : Torus.W1p d p := Torus.ofWeakGradient f g hf hg hw.1
  let u₂ : Fin d → Torus.W1p d p := fun j =>
    Torus.ofWeakGradient (g j) (fun i => h i j) (hg j) (fun i => hh i j) (fun i => hw.2 i j)
  ⟨(u₁, u₂), (mem_weakHessianGraph_iff (u₁, u₂)).mpr fun j => by
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hg j)).trans (MemLp.coeFn_toLp (hg j)).symm⟩

/-- The `ofWeakHessian` constructor preserves the function representative a.e. -/
theorem value_ofWeakHessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : UnitAddTorus (Fin d) → ℝ) (g : Fin d → UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (torusMeasure d)) (hg : ∀ i, MemLp (g i) p (torusMeasure d))
    (hh : ∀ i j, MemLp (h i j) p (torusMeasure d))
    (hw : HasWeakHessian f g h) :
    (value (ofWeakHessian f g h hf hg hh hw) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] f :=
  MemLp.coeFn_toLp hf

/-- The `ofWeakHessian` constructor preserves the gradient representatives a.e. -/
theorem gradient_ofWeakHessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : UnitAddTorus (Fin d) → ℝ) (g : Fin d → UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (torusMeasure d)) (hg : ∀ i, MemLp (g i) p (torusMeasure d))
    (hh : ∀ i j, MemLp (h i j) p (torusMeasure d))
    (hw : HasWeakHessian f g h) (i : Fin d) :
    (gradient i (ofWeakHessian f g h hf hg hh hw) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      g i :=
  MemLp.coeFn_toLp (hg i)

/-- The `ofWeakHessian` constructor preserves the Hessian representatives a.e. -/
theorem hessian_ofWeakHessian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : UnitAddTorus (Fin d) → ℝ) (g : Fin d → UnitAddTorus (Fin d) → ℝ)
    (h : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (torusMeasure d)) (hg : ∀ i, MemLp (g i) p (torusMeasure d))
    (hh : ∀ i j, MemLp (h i j) p (torusMeasure d))
    (hw : HasWeakHessian f g h) (i j : Fin d) :
    (hessian i j (ofWeakHessian f g h hf hg hh hw) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      h i j :=
  MemLp.coeFn_toLp (hh i j)

/-- Embed every smooth periodic Euclidean function into `W2p d p` for any `1 ≤ p ≤ ∞`. -/
def ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d) : W2p d p :=
  ofWeakHessian φ.toTorus (fun i => φ.derivToTorus i)
    (fun i j => smoothSecondDerivToTorus i j φ)
    (φ.toTorus_memLp_top.mono_exponent le_top)
    (fun i => (φ.derivToTorus_memLp_top i).mono_exponent le_top)
    (fun i j => ((smoothPartialDeriv j φ).derivToTorus_memLp_top i).mono_exponent le_top)
    ⟨φ.hasWeakDeriv, fun i j => (smoothPartialDeriv j φ).hasWeakDeriv i⟩

/-- Smooth periodic embedding preserves the function representative a.e. -/
theorem value_ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d) :
    (value (ofSmooth p φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] φ.toTorus :=
  value_ofWeakHessian (p := p) _ _ _ _ _ _ _

/-- Smooth periodic embedding preserves first partial derivatives a.e. -/
theorem gradient_ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d)
    (i : Fin d) :
    (gradient i (ofSmooth p φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      φ.derivToTorus i :=
  gradient_ofWeakHessian (p := p) _ _ _ _ _ _ _ i

/-- Smooth periodic embedding has the classical Euclidean Hessian representative a.e. -/
theorem hessian_ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d)
    (i j : Fin d) :
    (hessian i j (ofSmooth p φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      smoothSecondDerivToTorus i j φ :=
  hessian_ofWeakHessian (p := p) _ _ _ _ _ _ _ i j

/-- Smooth periodic embedding has the classical Euclidean Laplacian representative a.e. -/
theorem laplacian_ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d) :
    (laplacian (ofSmooth p φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      smoothLaplacianToTorus φ := by
  have hsum : (laplacian (ofSmooth p φ) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      ∑ i : Fin d, (hessian i i (ofSmooth p φ) : UnitAddTorus (Fin d) → ℝ) := by
    rw [show laplacian (ofSmooth p φ) = ∑ i : Fin d, hessian i i (ofSmooth p φ) from
      sum_apply _ _ _]
    exact Lp.coeFn_finsetSum Finset.univ (fun i => hessian i i (ofSmooth p φ))
  refine hsum.trans ?_
  have hp : ∀ᵐ x ∂torusMeasure d, ∀ i : Fin d,
      hessian i i (ofSmooth p φ) x = smoothSecondDerivToTorus i i φ x :=
    ae_all_iff.mpr fun i => hessian_ofSmooth p φ i i
  filter_upwards [hp] with x hx
  simp only [Finset.sum_apply, smoothLaplacianToTorus, SmoothPeriodic.toTorus, smoothLaplacian,
    smoothSecondDerivToTorus, SmoothPeriodic.derivToTorus, smoothPartialDeriv] at *
  exact Finset.sum_congr rfl fun i _ => hx i

/-! ### Strong-limit and weak-limit closure, reflexivity, and bounded weak compactness -/

/-- Weak limits of `Lp` function, gradient, and Hessian classes preserve `HasWeakHessian`, over any
nontrivial filter and any `1 ≤ p ≤ ∞`. -/
theorem hasWeakHessian_of_weak_limit {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → Lp ℝ p (torusMeasure d)}
    {g : ι → Fin d → Lp ℝ p (torusMeasure d)}
    {h : ι → Fin d → Fin d → Lp ℝ p (torusMeasure d)}
    {v : Lp ℝ p (torusMeasure d)}
    {gv : Fin d → Lp ℝ p (torusMeasure d)}
    {hv : Fin d → Fin d → Lp ℝ p (torusMeasure d)}
    (hw : ∀ n, HasWeakHessian (u n) (fun i => g n i) (fun i j => h n i j))
    (hu_lim : ∀ F : StrongDual ℝ (Lp ℝ p (torusMeasure d)),
      Tendsto (fun n => F (u n)) l (𝓝 (F v)))
    (hg_lim : ∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
      Tendsto (fun n => F (g n i)) l (𝓝 (F (gv i))))
    (hh_lim : ∀ i j (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
      Tendsto (fun n => F (h n i j)) l (𝓝 (F (hv i j)))) :
    HasWeakHessian v (fun i => gv i) (fun i j => hv i j) := by
  refine ⟨?_, ?_⟩
  · exact Torus.hasWeakDeriv_of_weak_limit (d := d) (p := p)
      (u := fun n => (u n, g n)) (v := (v, gv)) (fun n => (hw n).1) hu_lim hg_lim
  · intro i j
    have h2 := Torus.hasWeakDeriv_of_weak_limit (d := d) (p := p)
      (u := fun n => (g n j, fun k => h n k j)) (v := (gv j, fun k => hv k j))
      (fun n k => (hw n).2 k j) (hg_lim j) (fun k F => hh_lim k j F)
    exact h2 i

/-- Strong limits of `Lp` function, gradient, and Hessian classes preserve `HasWeakHessian`. -/
theorem hasWeakHessian_of_strong_limit {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → Lp ℝ p (torusMeasure d)}
    {g : ι → Fin d → Lp ℝ p (torusMeasure d)}
    {h : ι → Fin d → Fin d → Lp ℝ p (torusMeasure d)}
    {v : Lp ℝ p (torusMeasure d)}
    {gv : Fin d → Lp ℝ p (torusMeasure d)}
    {hv : Fin d → Fin d → Lp ℝ p (torusMeasure d)}
    (hw : ∀ n, HasWeakHessian (u n) (fun i => g n i) (fun i j => h n i j))
    (hu_lim : Tendsto u l (𝓝 v))
    (hg_lim : ∀ i, Tendsto (fun n => g n i) l (𝓝 (gv i)))
    (hh_lim : ∀ i j, Tendsto (fun n => h n i j) l (𝓝 (hv i j))) :
    HasWeakHessian v (fun i => gv i) (fun i j => hv i j) :=
  hasWeakHessian_of_weak_limit hw
    (fun F => (F.continuous.tendsto v).comp hu_lim)
    (fun i F => (F.continuous.tendsto (gv i)).comp (hg_lim i))
    (fun i j F => (F.continuous.tendsto (hv i j)).comp (hh_lim i j))

/-- `W2p d p` is reflexive for `1 < p < ∞`. -/
theorem reflexive {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W2p d p)) := by
  have hPi : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Fin d → Torus.W1p d p)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_pi (fun _ => Torus.reflexive hp hp_top)
  have hAmb : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Ambient d p)) :=
    AnalysisBase.FunctionalAnalysis.reflexive_prod (Torus.reflexive hp hp_top) hPi
  exact AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed hAmb
    (weakHessianGraph d p) (weakHessianGraph_closed d p)

/-- `W2p d p` is separable for every finite exponent `1 ≤ p < ∞`. -/
theorem separableSpace {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (W2p d p) := by
  have : TopologicalSpace.SeparableSpace (Torus.W1p d p) := Torus.separableSpace hp_top
  infer_instance

/-- The strong dual of `W2p d p` is separable for `1 < p < ∞`. -/
theorem separableSpace_dual {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (W2p d p)) := by
  have hW1 : TopologicalSpace.SeparableSpace (StrongDual ℝ (Torus.W1p d p)) :=
    Torus.separableSpace_dual hp hp_top
  have hPi : TopologicalSpace.SeparableSpace (StrongDual ℝ (Fin d → Torus.W1p d p)) :=
    AnalysisBase.FunctionalAnalysis.separable_dual_pi
      (E := fun _ : Fin d => Torus.W1p d p)
  let e : (StrongDual ℝ (Torus.W1p d p) × StrongDual ℝ (Fin d → Torus.W1p d p)) ≃L[ℝ]
      StrongDual ℝ (Ambient d p) := ContinuousLinearMap.coprodEquivL ℝ
  have hAmb : TopologicalSpace.SeparableSpace (StrongDual ℝ (Ambient d p)) :=
    e.surjective.denseRange.separableSpace e.continuous
  let T : StrongDual ℝ (Ambient d p) →L[ℝ] StrongDual ℝ (W2p d p) :=
    (weakHessianGraph d p).subtypeL.precomp ℝ
  have hT : Function.Surjective T := by
    intro g
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq (weakHessianGraph d p) g
    exact ⟨f, ContinuousLinearMap.ext hf⟩
  exact hT.denseRange.separableSpace T.continuous

/-- Every bounded sequence in `W2p d p` (`1 < p < ∞`) has a weakly convergent subsequence. -/
theorem exists_subseq_weakly_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → W2p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : W2p d p) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ F : StrongDual ℝ (W2p d p),
        Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (W2p d p)) :=
    separableSpace_dual hp hp_top
  exact AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto
    (X := W2p d p) (reflexive hp hp_top) hu

/-- If a bounded sequence in `W2p d p` (`1 < p < ∞`) converges weakly in `L^p`, the limit lies in
`W2p d p`. -/
theorem exists_w2p_of_bounded_weak_limit {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → W2p d p}
    (hu : Bornology.IsBounded (Set.range u)) {v : Lp ℝ p (torusMeasure d)}
    (hv : ∀ F : StrongDual ℝ (Lp ℝ p (torusMeasure d)),
      Tendsto (fun n => F (value (u n))) atTop (𝓝 (F v))) :
    ∃ w : W2p d p, value w = v := by
  obtain ⟨w, φ, hφ, hw⟩ := exists_subseq_weakly_tendsto hp hp_top hu
  have hFeq : ∀ F : StrongDual ℝ (Lp ℝ p (torusMeasure d)), F (value w) = F v := fun F =>
    tendsto_nhds_unique (hw (F.comp value)) ((hv F).comp hφ.tendsto_atTop)
  obtain ⟨F, -, hF⟩ := exists_dual_vector'' (𝕜 := ℝ) (value w - v)
  rw [map_sub, hFeq F, sub_self] at hF
  exact ⟨w, sub_eq_zero.mp (norm_eq_zero.mp hF.symm)⟩

/-! ### Exponent inclusion `W^{2,q} ⊂ W^{2,p}` for `1 ≤ p ≤ q ≤ ∞` -/

/-- Continuous probability-space inclusion `L^q(𝕋ᵈ) →L[ℝ] L^p(𝕋ᵈ)` for `1 ≤ p ≤ q ≤ ∞`. -/
def monoExponentLp {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Lp ℝ q (torusMeasure d) →L[ℝ] Lp ℝ p (torusMeasure d) :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_exponent hpq).toLp f
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent hpq),
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent hpq).toLp f)
            (((Lp.memLp g).mono_exponent hpq).toLp g),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hpq)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h3
        rw [h1, h2, h3, h4, h5]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent hpq),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hpq).toLp f),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
        rw [h1, RingHom.id_apply, h2, h3, h4] }
    1 fun f => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      change (eLpNorm (((Lp.memLp f).mono_exponent hpq).toLp f) p (torusMeasure d)).toReal ≤ _
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq))]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- `monoExponentLp` preserves the almost-everywhere representative. -/
theorem monoExponentLp_ae {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : Lp ℝ q (torusMeasure d)) :
    (monoExponentLp hpq f : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq)

/-- `monoExponentLp` is a norm contraction. -/
theorem norm_monoExponentLp_le {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f : Lp ℝ q (torusMeasure d)) : ‖monoExponentLp hpq f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, monoExponentLp]
  change (eLpNorm (((Lp.memLp f).mono_exponent hpq).toLp f) p (torusMeasure d)).toReal ≤ _
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq))]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- `monoExponentLp` is injective. -/
theorem monoExponentLp_injective {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) :
    Function.Injective (monoExponentLp (d := d) hpq) := by
  intro f g hfg
  apply Lp.ext
  have heq : (monoExponentLp hpq f : UnitAddTorus (Fin d) → ℝ) =
      monoExponentLp hpq g := congrArg (fun u : Lp ℝ p (torusMeasure d) => (u : _ → ℝ)) hfg
  have hae : (monoExponentLp hpq f : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      monoExponentLp hpq g := Eventually.of_forall fun x => congrFun heq x
  exact (monoExponentLp_ae hpq f).symm.trans (hae.trans (monoExponentLp_ae hpq g))

/-- Continuous embedding `W^{1,q}(𝕋ᵈ) →L[ℝ] W^{1,p}(𝕋ᵈ)` for `1 ≤ p ≤ q ≤ ∞`. -/
def monoExponentW1p {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Torus.W1p d q →L[ℝ] Torus.W1p d p :=
  ContinuousLinearMap.codRestrict
    (ContinuousLinearMap.prod
      ((monoExponentLp hpq).comp Torus.value)
      (ContinuousLinearMap.pi fun i => (monoExponentLp hpq).comp (Torus.gradient i)))
    (Torus.weakGradientGraph d p) fun u => by
      refine (Torus.mem_weakGradientGraph_iff _).mpr fun i => ?_
      exact (hasWeakDeriv_congr (monoExponentLp_ae hpq (Torus.value u))
        (monoExponentLp_ae hpq (Torus.gradient i u))).mpr (Torus.hasWeakDeriv u i)

/-- Continuous embedding `W^{2,q}(𝕋ᵈ) →L[ℝ] W^{2,p}(𝕋ᵈ)` for `1 ≤ p ≤ q ≤ ∞`. -/
def monoExponent {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    W2p d q →L[ℝ] W2p d p :=
  ContinuousLinearMap.codRestrict
    (ContinuousLinearMap.prod
      ((monoExponentW1p hpq).comp toW1p)
      (ContinuousLinearMap.pi fun j => (monoExponentW1p hpq).comp (gradW1p j)))
    (weakHessianGraph d p) fun u => by
      refine (mem_weakHessianGraph_iff _).mpr fun j => ?_
      apply Lp.ext
      have h1 : (Torus.value (monoExponentW1p hpq (gradW1p j u)) :
          UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value (gradW1p j u) :=
        monoExponentLp_ae hpq _
      have h2 : (Torus.gradient j (monoExponentW1p hpq (toW1p u)) :
          UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.gradient j (toW1p u) :=
        monoExponentLp_ae hpq _
      rw [gradW1p_value] at h1
      exact h1.trans h2.symm

/-- `monoExponent` is injective. -/
theorem monoExponent_injective {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Function.Injective (monoExponent (d := d) hpq) := by
  intro u v huv
  apply value_injective
  apply monoExponentLp_injective hpq
  exact congrArg value huv

/-- `monoExponent` preserves the function representative a.e. -/
theorem value_monoExponent_ae {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (u : W2p d q) :
    (value (monoExponent hpq u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] value u :=
  monoExponentLp_ae hpq (value u)

/-- `monoExponent` preserves gradient representatives a.e. -/
theorem gradient_monoExponent_ae {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (u : W2p d q) (i : Fin d) :
    (gradient i (monoExponent hpq u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      gradient i u :=
  monoExponentLp_ae hpq (gradient i u)

/-- `monoExponent` preserves Hessian representatives a.e. -/
theorem hessian_monoExponent_ae {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (u : W2p d q) (i j : Fin d) :
    (hessian i j (monoExponent hpq u) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      hessian i j u :=
  monoExponentLp_ae hpq (hessian i j u)

private theorem norm_monoExponentW1p_le {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (w : Torus.W1p d q) : ‖monoExponentW1p hpq w‖ ≤ ‖w‖ := by
  have hL : ‖monoExponentW1p hpq w‖ =
      max ‖monoExponentLp hpq (Torus.value w)‖
        ‖fun i => monoExponentLp hpq (Torus.gradient i w)‖ :=
    (Submodule.norm_coe (monoExponentW1p hpq w)).symm.trans (Prod.norm_def _)
  refine hL.le.trans (max_le ((norm_monoExponentLp_le hpq (Torus.value w)).trans
    (Torus.norm_value_le w)) ?_)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i =>
    (norm_monoExponentLp_le hpq (Torus.gradient i w)).trans (Torus.norm_gradient_le w i)

/-- `monoExponent` is a norm contraction. -/
theorem norm_monoExponent_le {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (u : W2p d q) : ‖monoExponent hpq u‖ ≤ ‖u‖ := by
  have hL : ‖monoExponent hpq u‖ =
      max ‖monoExponentW1p hpq (toW1p u)‖
        ‖fun j => monoExponentW1p hpq (gradW1p j u)‖ :=
    (Submodule.norm_coe (monoExponent hpq u)).symm.trans (Prod.norm_def _)
  refine hL.le.trans (max_le ((norm_monoExponentW1p_le hpq (toW1p u)).trans
    (norm_toW1p_le u)) ?_)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j =>
    (norm_monoExponentW1p_le hpq (gradW1p j u)).trans (norm_gradW1p_le u j)

/-! ### Weak Laplacian as trace of weak Hessian -/

private theorem integral_value_mul_secondDeriv_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W2p d p) (φ : SmoothPeriodic d) (i : Fin d) :
    (∫ x, value u x * (smoothPartialDeriv i φ).derivToTorus i x ∂torusMeasure d) =
      ∫ x, hessian i i u x * φ.toTorus x ∂torusMeasure d := by
  have h1 := (hasWeakDeriv_hessian u i i).integral_eq φ
  have h2 := (hasWeakDeriv_gradient u i).integral_eq (smoothPartialDeriv i φ)
  have h2' : (∫ x, gradient i u x * φ.derivToTorus i x ∂torusMeasure d) =
      -∫ x, value u x * (smoothPartialDeriv i φ).derivToTorus i x ∂torusMeasure d :=
    (integral_congr_ae (Eventually.of_forall fun _ => rfl)).trans h2
  exact (neg_neg _).symm.trans ((congrArg Neg.neg h2'.symm).trans h1.symm)

/-- Integration by parts on the torus identifying `laplacian u = ∑ᵢ ∂ᵢ∂ᵢ u` with the
distributional Laplacian: `∫ u Δφ = ∫ (∑ᵢ ∂ᵢ∂ᵢ u) φ` for every smooth periodic test `φ`. -/
theorem integral_value_mul_laplacian_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p)
    (φ : SmoothPeriodic d) :
    (∫ x, value u x * smoothLaplacianToTorus φ x ∂torusMeasure d) =
      ∫ x, laplacian u x * φ.toTorus x ∂torusMeasure d := by
  have hrhs : (∫ x, laplacian u x * φ.toTorus x ∂torusMeasure d) =
      ∑ i : Fin d, ∫ x, hessian i i u x * φ.toTorus x ∂torusMeasure d := by
    have hlap_eq : laplacian u = ∑ i : Fin d, hessian i i u := sum_apply _ _ _
    have hsum : Torus.testPairing φ.toTorus_memLp_top (laplacian u) =
        ∑ i : Fin d, Torus.testPairing φ.toTorus_memLp_top (hessian i i u) :=
      (congrArg (Torus.testPairing φ.toTorus_memLp_top) hlap_eq).trans (map_sum _ _ _)
    exact (Torus.testPairing_apply φ.toTorus_memLp_top (laplacian u)).symm.trans
      (hsum.trans (Finset.sum_congr rfl fun i _ =>
        Torus.testPairing_apply φ.toTorus_memLp_top (hessian i i u)))
  have heq : (fun x => value u x * smoothLaplacianToTorus φ x) =
      fun x => ∑ i : Fin d, value u x * (smoothPartialDeriv i φ).derivToTorus i x := by
    funext x
    change value u x * ∑ i : Fin d, (smoothPartialDeriv i φ).derivToTorus i x = _
    exact Finset.mul_sum Finset.univ (fun i => (smoothPartialDeriv i φ).derivToTorus i x)
      (value u x)
  have hint (i : Fin d) :
      Integrable (fun x => value u x * (smoothPartialDeriv i φ).derivToTorus i x)
        (torusMeasure d) :=
    (((Lp.memLp (value u)).integrable (Fact.out : 1 ≤ p)).mul_of_top_right
      ((smoothPartialDeriv i φ).derivToTorus_memLp_top i)).congr
      (Eventually.of_forall fun x => mul_comm _ _)
  have hlhs : (∫ x, value u x * smoothLaplacianToTorus φ x ∂torusMeasure d) =
      ∑ i : Fin d,
        ∫ x, value u x * (smoothPartialDeriv i φ).derivToTorus i x ∂torusMeasure d :=
    (congrArg (fun f => ∫ x, f x ∂torusMeasure d) heq).trans
      (integral_finsetSum Finset.univ fun i _ => hint i)
  exact hlhs.trans ((Finset.sum_congr rfl fun i _ =>
    integral_value_mul_secondDeriv_eq u φ i).trans hrhs.symm)

/-- Every element of `W2p d p` satisfies `HasWeakLaplacian (value u) (laplacian u)`. -/
theorem hasWeakLaplacian {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p) :
    HasWeakLaplacian (value u) (laplacian u) :=
  ⟨(Lp.memLp (value u)).integrable (Fact.out : 1 ≤ p),
    (Lp.memLp (laplacian u)).integrable (Fact.out : 1 ≤ p),
    integral_value_mul_laplacian_eq u⟩

/-- Euclidean cell form of the distributional Laplacian identity for `u : W2p d p`:
`∫_{cell} u Δφ = ∫_{cell} (∑ᵢ ∂ᵢ∂ᵢ u) φ`. -/
theorem integral_cell_value_mul_laplacian_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W2p d p)
    (φ : SmoothPeriodic d) :
    (∫ x in euclideanCell d, value u (torusQuotient d x) * smoothLaplacian φ x) =
      ∫ x in euclideanCell d, laplacian u (torusQuotient d x) * φ x := by
  have h := integral_value_mul_laplacian_eq u φ
  rw [integral_lift d, integral_lift d] at h
  simpa only [smoothLaplacianToTorus, (smoothLaplacian φ).toTorus_lift, φ.toTorus_lift] using h

end

end AnalysisBase.Sobolev.TorusW2p
