/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus
import AnalysisBase.Spec.Sobolev.TorusGradientField
import AnalysisBase.FunctionalAnalysis.SeparableDualPi
import AnalysisBase.Domains.TorusSmoothing
import AnalysisBase.FunctionalAnalysis.Reflexive
import AnalysisBase.Lp.Reflexive

/-!
# Sobolev spaces on the hybrid torus

The weak-gradient graph is a closed submodule of native Haar `Lp` classes.
Its inherited norm is the maximum of the function norm and the coordinate derivative norms.
The graph is equivalent to the existing Euclidean-test weak derivative relation; no additional
regularity is built into the definition. The definitions are imported from `Spec/Sobolev/Torus`.
The graph construction repairs the unconstrained product in the sibling's `Sobolev.lean`;
the weak-limit argument there is refactored using native continuous test pairings.
The finite-product dual separability argument refactors
`StationaryMFG/Periodic/Separability.lean` (Apache 2.0, Diogo Gomes).

Source: `StationaryMFG/Periodic/Separability.lean` and `Sobolev.lean` (Diogo Gomes, Apache 2.0).
This file is modified from it (the dual-separability and weak-limit arguments, refactored). Source
commit: `StationaryMFG` commit `e191c98` (2026-05-10) for `Separability.lean` and `0244138`
(2026-06-05) for `Sobolev.lean`. See `NOTICE.md`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.Torus

noncomputable section

/-- Integration against an essentially bounded test is a continuous linear functional on Lp. -/
def testPairing {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ψ : UnitAddTorus (Fin d) → ℝ} (hψ : MemLp ψ ⊤ (torusMeasure d)) :
    Lp ℝ p (torusMeasure d) →L[ℝ] ℝ :=
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (torusMeasure d) p q).flip
    ((hψ.mono_exponent le_top).toLp ψ)

/-- The pairing uses the actual integrable product of the two representatives. -/
theorem testPairing_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ψ : UnitAddTorus (Fin d) → ℝ} (hψ : MemLp ψ ⊤ (torusMeasure d))
    (u : Lp ℝ p (torusMeasure d)) :
    testPairing hψ u = ∫ x, u x * ψ x ∂torusMeasure d := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  unfold testPairing
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl u).mul (MemLp.coeFn_toLp _))

/-- The weak equation for a direction and a smooth periodic test, as a continuous functional. -/
def weakTest {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d)
    (φ : SmoothPeriodic d) : Ambient d p →L[ℝ] ℝ :=
  (testPairing φ.toTorus_memLp_top).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (testPairing (φ.derivToTorus_memLp_top i)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Membership in the graph is exactly the original, integrable weak-gradient relation. -/
theorem mem_weakGradientGraph_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Ambient d p) :
    u ∈ weakGradientGraph d p ↔ ∀ i, HasWeakDeriv i u.1 (u.2 i) := by
  simp only [weakGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ i φ, testPairing φ.toTorus_memLp_top (u.2 i) +
    testPairing (φ.derivToTorus_memLp_top i) u.1 = 0) ↔ _
  simp only [testPairing_apply]
  constructor
  · intro h i
    refine ⟨(Lp.memLp u.1).integrable (Fact.out : 1 ≤ p),
      (Lp.memLp (u.2 i)).integrable (Fact.out : 1 ≤ p), fun φ => ?_⟩
    have heq := eq_neg_of_add_eq_zero_left (h i φ)
    rw [integral_lift d, integral_lift d] at heq
    simpa only [φ.toTorus_lift, φ.derivToTorus_lift] using heq
  · intro h i φ
    exact eq_neg_iff_add_eq_zero.mp ((h i).integral_eq φ)

/-- The weak-gradient graph is norm closed. -/
theorem weakGradientGraph_closed (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakGradientGraph d p : Set (Ambient d p)) := by
  simp only [weakGradientGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => (weakTest i φ).isClosed_ker

instance (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (W1p d p) :=
  (weakGradientGraph_closed d p).completeSpace_coe

/-- Sobolev elements satisfy the original test relation. -/
theorem hasWeakDeriv {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) (i : Fin d) :
    HasWeakDeriv i (value u) (gradient i u) :=
  (mem_weakGradientGraph_iff u.val).mp u.property i

/-- The function class uniquely determines its Sobolev element. -/
theorem value_injective {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : W1p d p → Lp ℝ p (torusMeasure d)) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext h
  funext i
  apply Lp.ext
  exact (hasWeakDeriv u i).unique (h.symm ▸ hasWeakDeriv v i)

/-- Assemble a Sobolev element from a function and all of its Lp weak derivatives. -/
def ofWeakGradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : UnitAddTorus (Fin d) → ℝ) (g : Fin d → UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f p (torusMeasure d)) (hg : ∀ i, MemLp (g i) p (torusMeasure d))
    (h : ∀ i, HasWeakDeriv i f (g i)) : W1p d p :=
  ⟨(hf.toLp f, fun i => (hg i).toLp (g i)),
    (mem_weakGradientGraph_iff _).mpr fun i =>
      (hasWeakDeriv_congr (MemLp.coeFn_toLp hf) (MemLp.coeFn_toLp (hg i))).mpr (h i)⟩

/-- Every smooth periodic Euclidean function defines a Sobolev element. -/
def ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d) : W1p d p :=
  ofWeakGradient φ.toTorus φ.derivToTorus (φ.toTorus_memLp_top.mono_exponent le_top)
    (fun i => (φ.derivToTorus_memLp_top i).mono_exponent le_top) φ.hasWeakDeriv

/-- The smooth embedding preserves the function representative almost everywhere. -/
theorem value_ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d) :
    value (ofSmooth p φ) =ᵐ[torusMeasure d] φ.toTorus :=
  MemLp.coeFn_toLp (φ.toTorus_memLp_top.mono_exponent (show p ≤ ⊤ from le_top))

/-- The smooth embedding has the classical Euclidean derivatives. -/
theorem gradient_ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d)
    (i : Fin d) : gradient i (ofSmooth p φ) =ᵐ[torusMeasure d] φ.derivToTorus i :=
  MemLp.coeFn_toLp ((φ.derivToTorus_memLp_top i).mono_exponent
    (show p ≤ ⊤ from le_top))

/-- The graph norm controls the Lp norm of the function. -/
theorem norm_value_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    ‖value u‖ ≤ ‖u‖ := le_max_left _ _

/-- The graph norm controls every coordinate derivative. -/
theorem norm_gradient_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) (i : Fin d) :
    ‖gradient i u‖ ≤ ‖u‖ := (norm_le_pi_norm u.val.2 i).trans (le_max_right _ _)

/-- The graph norm is exactly the maximum product norm, including the zero-dimensional case. -/
theorem norm_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    ‖u‖ = max ‖value u‖ ‖fun i => gradient i u‖ := rfl

/-- The full Euclidean gradient belongs to native vector-valued Lp. -/
theorem memLp_gradientField {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    MemLp (gradientField u) p (torusMeasure d) :=
  MemLp.of_eval_piLp fun i => Lp.memLp (gradient i u)

/-- The full Euclidean gradient as a native Lp class. -/
def gradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    Lp (EuclideanSpace ℝ (Fin d)) p (torusMeasure d) :=
  (memLp_gradientField u).toLp (gradientField u)

/-- The Lp norm of each coordinate is bounded by the Lp norm of the Euclidean gradient. -/
theorem norm_gradient_le_gradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) : ‖gradient i u‖ ≤ ‖gradientLp u‖ := by
  rw [Lp.norm_def, gradientLp, Lp.norm_toLp]
  apply ENNReal.toReal_mono (memLp_gradientField u).eLpNorm_ne_top
  exact eLpNorm_mono (Lp.aestronglyMeasurable (gradient i u))
    (fun x => PiLp.norm_apply_le (gradientField u x) i)

/-- Constants are globally smooth periodic tests in every dimension. -/
def constantTest (d : ℕ) (c : ℝ) : SmoothPeriodic d where
  toFun := fun _ => c
  smooth := contDiff_const
  periodic := fun _ _ => rfl

/-- Every periodic weak derivative has zero mean; this constrains the graph nontrivially. -/
theorem integral_gradient_eq_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    (∫ x, gradient i u x ∂torusMeasure d) = 0 := by
  have h := (hasWeakDeriv u i).integral_eq (constantTest d 1)
  simpa [constantTest, SmoothPeriodic.toTorus, SmoothPeriodic.derivToTorus, partialDeriv]
    using h

/-- Constants belong to W¹,p with zero gradient. -/
def const (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) : W1p d p :=
  ofSmooth p (constantTest d c)

/-- The constant Sobolev element has the stated constant representative. -/
theorem value_const (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    value (const d p c) =ᵐ[torusMeasure d] fun _ => c := value_ofSmooth p _

/-- The constant Sobolev embedding agrees with Mathlib's native constant Lp class. -/
@[simp] theorem value_const_eq (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    value (const d p c) = Lp.const p (torusMeasure d) c := by
  apply Lp.ext
  exact (value_const d p c).trans (Lp.coeFn_const _ _ _).symm

/-- The derivative classes of a constant vanish. -/
@[simp] theorem gradient_const (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) (i : Fin d) :
    gradient i (const d p c) = 0 := by
  apply Lp.ext
  filter_upwards [gradient_ofSmooth p (constantTest d c) i,
    Lp.coeFn_zero ℝ p (torusMeasure d)] with x hx hzero
  simpa [const, SmoothPeriodic.derivToTorus, constantTest, partialDeriv, hzero] using hx

/-- Constants have their ordinary absolute-value norm, so the Sobolev space is nontrivial. -/
@[simp] theorem norm_const (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    ‖const d p c‖ = ‖c‖ := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [norm_eq, value_const_eq, Lp.norm_const p (torusMeasure d) c hp]
  simp only [gradient_const]
  change max _ ‖(0 : Fin d → Lp ℝ p (torusMeasure d))‖ = ‖c‖
  simp

/-- W¹,p on the torus is reflexive for `1 < p < ∞`. -/
theorem reflexive {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p d p)) :=
  AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
    (AnalysisBase.FunctionalAnalysis.reflexive_prod
      (X := Lp ℝ p (torusMeasure d)) (Y := Fin d → Lp ℝ p (torusMeasure d))
      (AnalysisBase.Lp.reflexive_lp hp hp_top)
      (AnalysisBase.FunctionalAnalysis.reflexive_pi
        (E := fun _ : Fin d => Lp ℝ p (torusMeasure d)) fun _ =>
          AnalysisBase.Lp.reflexive_lp hp hp_top))
    (weakGradientGraph d p) (weakGradientGraph_closed d p)

/-- Weak limits of function and gradient classes preserve the weak-gradient relation.
The filter can be any nontrivial filter; no boundedness or reflexivity is needed. -/
theorem hasWeakDeriv_of_weak_limit {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → Ambient d p} {v : Ambient d p}
    (hu : ∀ n i, HasWeakDeriv i (u n).1 ((u n).2 i))
    (hf : ∀ F : StrongDual ℝ (Lp ℝ p (torusMeasure d)),
      Tendsto (fun n => F (u n).1) l (𝓝 (F v.1)))
    (hg : ∀ i (F : StrongDual ℝ (Lp ℝ p (torusMeasure d))),
      Tendsto (fun n => F ((u n).2 i)) l (𝓝 (F (v.2 i)))) :
    ∀ i, HasWeakDeriv i v.1 (v.2 i) := by
  apply (mem_weakGradientGraph_iff v).mp
  simp only [weakGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i φ
  have hlim := (hg i (testPairing φ.toTorus_memLp_top)).add
    (hf (testPairing (φ.derivToTorus_memLp_top i)))
  have heq (n : ι) : weakTest i φ (u n) = 0 := by
    have hmem := (mem_weakGradientGraph_iff (u n)).mpr (hu n)
    simp only [weakGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
    exact hmem i φ
  exact tendsto_nhds_unique (hlim.congr fun n => heq n)
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))

private theorem torusMeasure_separable (d : ℕ) : IsSeparable (torusMeasure d) := by
  have : MeasurableSpace.CountablyGenerated (UnitAddTorus (Fin d)) := inferInstance
  exact isSeparable_of_sigmaFinite _

/-- W¹,p on the torus is separable for every finite exponent, including p = 1. -/
theorem separableSpace {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (W1p d p) := by
  have : IsSeparable (torusMeasure d) := torusMeasure_separable d
  have : Fact (p ≠ ⊤) := ⟨hp_top⟩
  have : SecondCountableTopology (Lp ℝ p (torusMeasure d)) := Lp.SecondCountableTopology
  infer_instance

/-- The strong dual of W¹,p on the torus is separable for 1 < p < ∞. -/
theorem separableSpace_dual {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (W1p d p)) := by
  have : IsSeparable (torusMeasure d) := torusMeasure_separable d
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Lp ℝ p (torusMeasure d))) :=
    AnalysisBase.Lp.separableSpace_dual_lp hp hp_top
  have : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (Fin d → Lp ℝ p (torusMeasure d))) :=
    AnalysisBase.FunctionalAnalysis.separable_dual_pi
      (E := fun _ : Fin d => Lp ℝ p (torusMeasure d))
  let e : (StrongDual ℝ (Lp ℝ p (torusMeasure d)) ×
      StrongDual ℝ (Fin d → Lp ℝ p (torusMeasure d))) ≃L[ℝ]
      StrongDual ℝ (Ambient d p) := ContinuousLinearMap.coprodEquivL ℝ
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Ambient d p)) :=
    e.surjective.denseRange.separableSpace e.continuous
  let T : StrongDual ℝ (Ambient d p) →L[ℝ] StrongDual ℝ (W1p d p) :=
    (weakGradientGraph d p).subtypeL.precomp ℝ
  have hT : Function.Surjective T := by
    intro g
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq (weakGradientGraph d p) g
    exact ⟨f, ContinuousLinearMap.ext hf⟩
  exact hT.denseRange.separableSpace T.continuous

/-- Bounded Sobolev sequences have weakly convergent subsequences for 1 < p < ∞. -/
theorem exists_subseq_weakly_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → W1p d p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : W1p d p) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ F : StrongDual ℝ (W1p d p),
        Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (W1p d p)) :=
    separableSpace_dual hp hp_top
  exact AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto
    (X := W1p d p) (reflexive (d := d) (p := p) hp hp_top) hu

private theorem quotient_section {d : ℕ} (a : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d a) = a := (cellEquiv d).symm_apply_apply a

/-- Translate a smooth periodic test by a Euclidean vector. -/
def shiftTest {d : ℕ} (φ : SmoothPeriodic d) (b : EuclideanSpace ℝ (Fin d)) :
    SmoothPeriodic d where
  toFun := fun x => φ (x + b)
  smooth := φ.smooth.comp (contDiff_id.add contDiff_const)
  periodic := by
    intro k x
    change φ (x + WithLp.toLp 2 (fun i => (k i : ℝ)) + b) = φ (x + b)
    rw [add_right_comm]
    exact φ.periodic k (x + b)

/-- The translated test descends to the corresponding torus translation. -/
theorem shiftTest_toTorus {d : ℕ} (φ : SmoothPeriodic d)
    (b : EuclideanSpace ℝ (Fin d)) (x : UnitAddTorus (Fin d)) :
    (shiftTest φ b).toTorus x = φ.toTorus (x + torusQuotient d b) := by
  change φ (torusSection d x + b) = _
  rw [← φ.toTorus_lift (torusSection d x + b)]
  change φ.toTorus (torusQuotient d (torusSection d x) + torusQuotient d b) = _
  rw [quotient_section]

/-- Classical derivatives commute with translation, including at seams. -/
theorem shiftTest_derivToTorus {d : ℕ} (φ : SmoothPeriodic d)
    (b : EuclideanSpace ℝ (Fin d)) (i : Fin d) (x : UnitAddTorus (Fin d)) :
    (shiftTest φ b).derivToTorus i x = φ.derivToTorus i (x + torusQuotient d b) := by
  change fderiv ℝ (fun y => φ (y + b)) (torusSection d x)
    (EuclideanSpace.single i 1) = _
  rw [fderiv_comp_add_right]
  change partialDeriv i φ (torusSection d x + b) = _
  rw [← φ.derivToTorus_lift i (torusSection d x + b)]
  change φ.derivToTorus i (torusQuotient d (torusSection d x) + torusQuotient d b) = _
  rw [quotient_section]

/-- An integrable native test equation implies the Euclidean-cell weak derivative relation. -/
theorem hasWeakDeriv_of_integral_eq {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d))
    (h : ∀ φ : SmoothPeriodic d,
      (∫ x, g x * φ.toTorus x ∂torusMeasure d) =
        -(∫ x, f x * φ.derivToTorus i x ∂torusMeasure d)) : HasWeakDeriv i f g := by
  refine ⟨hf, hg, fun φ => ?_⟩
  have heq := h φ
  rw [integral_lift d, integral_lift d] at heq
  simpa only [φ.toTorus_lift, φ.derivToTorus_lift] using heq

/-- Translation preserves weak derivatives of integrable torus representatives. -/
theorem hasWeakDeriv_translate {d : ℕ} {i : Fin d}
    {f g : UnitAddTorus (Fin d) → ℝ} (h : HasWeakDeriv i f g)
    (a : UnitAddTorus (Fin d)) :
    HasWeakDeriv i (fun x => f (x + a)) (fun x => g (x + a)) := by
  apply hasWeakDeriv_of_integral_eq
    ((measurePreserving_add_right (torusMeasure d) a).integrable_comp_of_integrable h.1)
    ((measurePreserving_add_right (torusMeasure d) a).integrable_comp_of_integrable h.2.1)
  intro φ
  have heq := h.integral_eq (shiftTest φ (torusSection d (-a)))
  simp only [shiftTest_toTorus, shiftTest_derivToTorus, quotient_section] at heq
  have ht (v ψ : UnitAddTorus (Fin d) → ℝ) :
      (∫ x, v (x + a) * ψ x ∂torusMeasure d) =
        ∫ x, v x * ψ (x + -a) ∂torusMeasure d := by
    simpa only [add_neg_cancel_right] using
      integral_add_right_eq_self (μ := torusMeasure d) (fun x => v x * ψ (x + -a)) a
  simp only [Function.comp_def]
  rw [ht g φ.toTorus, ht f (φ.derivToTorus i)]
  exact heq

/-- Native translations preserve the weak-gradient relation. -/
theorem hasWeakDeriv_torusTranslate {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {i : Fin d} {f g : Lp ℝ p (torusMeasure d)} (h : HasWeakDeriv i f g)
    (a : UnitAddTorus (Fin d)) : HasWeakDeriv i (torusTranslate a f) (torusTranslate a g) :=
  (hasWeakDeriv_congr
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right (torusMeasure d) a))
    (Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right (torusMeasure d) a))).mpr
      (hasWeakDeriv_translate h a)

/-- Bochner averaging commutes with the weak gradient for every finite exponent. -/
theorem hasWeakDeriv_torusAverage {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {κ : UnitAddTorus (Fin d) → ℝ} (hκ : Continuous κ)
    (u : W1p d p) (i : Fin d) :
    HasWeakDeriv i (torusAverage κ (value u)) (torusAverage κ (gradient i u)) := by
  apply hasWeakDeriv_of_integral_eq
    ((Lp.memLp _).integrable (Fact.out : 1 ≤ p))
    ((Lp.memLp _).integrable (Fact.out : 1 ≤ p))
  intro φ
  let Lg := testPairing (p := p) φ.toTorus_memLp_top
  let Lf := testPairing (p := p) (φ.derivToTorus_memLp_top i)
  rw [← testPairing_apply, ← testPairing_apply]
  change Lg (∫ a, κ a • torusTranslate (-a) (gradient i u) ∂torusMeasure d) =
    -Lf (∫ a, κ a • torusTranslate (-a) (value u) ∂torusMeasure d)
  rw [← Lg.integral_comp_comm (integrable_torusAverage hp hκ (gradient i u)),
    ← Lf.integral_comp_comm (integrable_torusAverage hp hκ (value u)), ← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  simp only [map_smul, smul_eq_mul]
  have heq := (hasWeakDeriv_torusTranslate (hasWeakDeriv u i) (-a)).integral_eq φ
  change κ a * testPairing φ.toTorus_memLp_top (torusTranslate (-a) (gradient i u)) =
    -(κ a * testPairing (φ.derivToTorus_memLp_top i) (torusTranslate (-a) (value u)))
  rw [testPairing_apply, testPairing_apply, heq, mul_neg]

end

end AnalysisBase.Sobolev.Torus
