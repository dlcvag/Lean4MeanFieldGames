/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxMeasure
import AnalysisBase.FunctionalAnalysis.SeparableDualPi
import AnalysisBase.Domains.BoxIntegrationByParts
import AnalysisBase.FunctionalAnalysis.Reflexive
import AnalysisBase.Lp.Reflexive

/-!
# The Sobolev space `W^{1,p}` on an open box

The weak partial derivative on the open box `Ω = boxOpen a b ⊆ Fin N → ℝ`, tested against smooth
functions with compact support in `Ω`, and `W^{1,p}(Ω)`, `1 ≤ p < ∞` (also `p = ∞` for the graph
norm), as the closed subspace of `L^p(Ω) × L^p(Ω)^N` of pairs `(u, g)` where `gᵢ` is the weak
`i`-th derivative of `u`. The construction follows `Sobolev/Torus.lean`: the weak-derivative
relation is the kernel of finitely many bounded linear functionals, one for each coordinate and
each test, so the graph is norm closed, hence complete, reflexive for `1 < p < ∞`, separable for
`p < ∞`, with weakly convergent subsequences of bounded sequences.

* `BoxTest a b` is the test class `C_c^∞(Ω)`.
* `HasBoxWeakDeriv a b i f g`: `g` is the weak `i`-th derivative of `f` on the open box, with
  `f`, `g` integrable. `HasBoxWeakDeriv.unique` is the fundamental lemma of the calculus of
  variations.
* `boxWeakGradientGraph a b p` is the graph and `BoxW1p a b p` the space.
* `BoxW1p.ofContDiffAt`: a function of class `C¹` near the closed box, with its classical gradient.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev.BoxSobolev

noncomputable section

variable {N : ℕ} (a b : Fin N → ℝ)

/-- The test functions `C_c^∞(Ω)` of the open box: smooth, with compact support inside `Ω`. -/
structure BoxTest where
  /-- the underlying function -/
  toFun : (Fin N → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compactSupport : HasCompactSupport toFun
  support_subset : tsupport toFun ⊆ boxOpen a b

variable {a b}

instance : CoeFun (BoxTest a b) fun _ => (Fin N → ℝ) → ℝ := ⟨BoxTest.toFun⟩

namespace BoxTest

/-- The `i`-th classical partial derivative of the test function. -/
def pderiv (φ : BoxTest a b) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  fderiv ℝ φ.toFun x (Pi.single i 1)

theorem continuous (φ : BoxTest a b) : Continuous φ.toFun := φ.smooth.continuous

theorem continuous_partial (φ : BoxTest a b) (i : Fin N) : Continuous (φ.pderiv i) :=
  (φ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_partial (φ : BoxTest a b) (i : Fin N) :
    HasCompactSupport (φ.pderiv i) :=
  φ.compactSupport.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)

theorem memLp_top (φ : BoxTest a b) : MemLp φ.toFun ⊤ (boxMeasure a b) :=
  φ.continuous.memLp_top_of_hasCompactSupport φ.compactSupport _

theorem memLp_top_partial (φ : BoxTest a b) (i : Fin N) : MemLp (φ.pderiv i) ⊤ (boxMeasure a b) :=
  (φ.continuous_partial i).memLp_top_of_hasCompactSupport (φ.hasCompactSupport_partial i) _

end BoxTest

/-- **The weak `i`-th partial derivative on the open box.** `g` is the weak derivative of `f`
when both are integrable and `∫_Ω g φ = -∫_Ω f ∂ᵢφ` for every `φ ∈ C_c^∞(Ω)`. -/
def HasBoxWeakDeriv (a b : Fin N → ℝ) (i : Fin N) (f g : (Fin N → ℝ) → ℝ) : Prop :=
  Integrable f (boxMeasure a b) ∧ Integrable g (boxMeasure a b) ∧
    ∀ φ : BoxTest a b,
      (∫ x, g x * φ x ∂boxMeasure a b) = -∫ x, f x * φ.pderiv i x ∂boxMeasure a b

theorem HasBoxWeakDeriv.congr {i : Fin N} {f f' g g' : (Fin N → ℝ) → ℝ}
    (hf : f =ᵐ[boxMeasure a b] f') (hg : g =ᵐ[boxMeasure a b] g')
    (h : HasBoxWeakDeriv a b i f g) : HasBoxWeakDeriv a b i f' g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ => ?_⟩
  have e1 : (∫ x, g' x * φ x ∂boxMeasure a b) = ∫ x, g x * φ x ∂boxMeasure a b :=
    integral_congr_ae (hg.symm.mono fun x hx => by simp [hx])
  have e2 : (∫ x, f' x * φ.pderiv i x ∂boxMeasure a b) =
      ∫ x, f x * φ.pderiv i x ∂boxMeasure a b :=
    integral_congr_ae (hf.symm.mono fun x hx => by simp [hx])
  rw [e1, e2]
  exact h.2.2 φ

theorem hasBoxWeakDeriv_congr {i : Fin N} {f f' g g' : (Fin N → ℝ) → ℝ}
    (hf : f =ᵐ[boxMeasure a b] f') (hg : g =ᵐ[boxMeasure a b] g') :
    HasBoxWeakDeriv a b i f g ↔ HasBoxWeakDeriv a b i f' g' :=
  ⟨HasBoxWeakDeriv.congr hf hg, HasBoxWeakDeriv.congr hf.symm hg.symm⟩

/-- An integrable function times a continuous function with compact support is integrable. -/
theorem integrable_mul_test {f φ : (Fin N → ℝ) → ℝ} (hf : Integrable f (boxMeasure a b))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) (boxMeasure a b) := by
  have hm : MemLp φ ⊤ (boxMeasure a b) := hφ.memLp_top_of_hasCompactSupport hc _
  exact (memLp_one_iff_integrable.2 hf).integrable_mul hm

/-- **Uniqueness of the weak derivative** (the fundamental lemma of the calculus of variations).
Two weak `i`-th derivatives of the same function agree almost everywhere on the box. -/
theorem HasBoxWeakDeriv.unique {i : Fin N} {f g₁ g₂ : (Fin N → ℝ) → ℝ}
    (h₁ : HasBoxWeakDeriv a b i f g₁) (h₂ : HasBoxWeakDeriv a b i f g₂) :
    g₁ =ᵐ[boxMeasure a b] g₂ := by
  have hloc : LocallyIntegrableOn (g₁ - g₂) (boxOpen a b) (boxMeasure a b) :=
    (h₁.2.1.sub h₂.2.1).locallyIntegrable.locallyIntegrableOn _
  have key := (isOpen_boxOpen a b).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro g hg hgc hgs
    let φ : BoxTest a b := ⟨g, hg, hgc, hgs⟩
    have e1 := h₁.2.2 φ
    have e2 := h₂.2.2 φ
    have hc : Continuous g := hg.continuous
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub, sub_eq_zero]
    · have e3 : (fun x => g x * g₁ x) = fun x => g₁ x * g x := funext fun x => mul_comm _ _
      have e4 : (fun x => g x * g₂ x) = fun x => g₂ x * g x := funext fun x => mul_comm _ _
      rw [e3, e4]
      exact e1.trans e2.symm
    · simpa [mul_comm] using integrable_mul_test h₁.2.1 hc hgc
    · simpa [mul_comm] using integrable_mul_test h₂.2.1 hc hgc)
  filter_upwards [key, ae_restrict_mem (measurableSet_boxOpen a b)] with x hx hxU
  simpa [sub_eq_zero] using hx hxU

/-! ### The weak-gradient graph -/

/-- Function and coordinate-gradient classes in native `Lp` over the open box, with the product
maximum norm. -/
abbrev Ambient (a b : Fin N → ℝ) (p : ℝ≥0∞) :=
  Lp ℝ p (boxMeasure a b) × (Fin N → Lp ℝ p (boxMeasure a b))

/-- Integration against an essentially bounded function is a continuous linear functional on `Lp`
over the (finite) box measure. -/
def testPairing {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : (Fin N → ℝ) → ℝ}
    (hψ : MemLp ψ ⊤ (boxMeasure a b)) : Lp ℝ p (boxMeasure a b) →L[ℝ] ℝ :=
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (boxMeasure a b) p q).flip
    ((hψ.mono_exponent le_top).toLp ψ)

theorem testPairing_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : (Fin N → ℝ) → ℝ}
    (hψ : MemLp ψ ⊤ (boxMeasure a b)) (u : Lp ℝ p (boxMeasure a b)) :
    testPairing hψ u = ∫ x, u x * ψ x ∂boxMeasure a b := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  unfold testPairing
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl u).mul (MemLp.coeFn_toLp _))

/-- The weak equation for a coordinate and a test, as a continuous linear functional on the
ambient space: `(u, g) ↦ ∫ gᵢ φ + ∫ u ∂ᵢφ`. -/
def weakTest {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin N) (φ : BoxTest a b) :
    Ambient a b p →L[ℝ] ℝ :=
  (testPairing φ.memLp_top).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (testPairing (φ.memLp_top_partial i)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- **The weak-gradient graph**: the intersection of the kernels of all the weak tests. -/
def boxWeakGradientGraph (a b : Fin N → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Ambient a b p) :=
  ⨅ (i : Fin N) (φ : BoxTest a b), (weakTest i φ).ker

/-- **`W^{1,p}(Ω)` on the open box**, the weak-gradient graph, with the maximum of the norms of
the function and of the coordinate derivatives. -/
abbrev BoxW1p (a b : Fin N → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := boxWeakGradientGraph a b p

/-- The function class of a Sobolev element. -/
def value {p : ℝ≥0∞} [Fact (1 ≤ p)] : BoxW1p a b p →L[ℝ] Lp ℝ p (boxMeasure a b) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (boxWeakGradientGraph a b p).subtypeL

/-- The `i`-th weak derivative class of a Sobolev element. -/
def gradient {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin N) :
    BoxW1p a b p →L[ℝ] Lp ℝ p (boxMeasure a b) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (boxWeakGradientGraph a b p).subtypeL)

/-- Membership in the graph is exactly the weak-derivative relation, with integrability. -/
theorem mem_boxWeakGradientGraph_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Ambient a b p) :
    u ∈ boxWeakGradientGraph a b p ↔ ∀ i, HasBoxWeakDeriv a b i u.1 (u.2 i) := by
  simp only [boxWeakGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ i φ, testPairing φ.memLp_top (u.2 i) +
    testPairing (φ.memLp_top_partial i) u.1 = 0) ↔ _
  simp only [testPairing_apply]
  constructor
  · intro h i
    refine ⟨(Lp.memLp u.1).integrable (Fact.out : 1 ≤ p),
      (Lp.memLp (u.2 i)).integrable (Fact.out : 1 ≤ p), fun φ => ?_⟩
    have heq := eq_neg_of_add_eq_zero_left (h i φ)
    simpa [mul_comm] using heq
  · intro h i φ
    have := (h i).2.2 φ
    simp only [mul_comm] at this ⊢
    linarith

/-- The weak-gradient graph is norm closed. -/
theorem boxWeakGradientGraph_closed (a b : Fin N → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (boxWeakGradientGraph a b p : Set (Ambient a b p)) := by
  simp only [boxWeakGradientGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => (weakTest i φ).isClosed_ker

/-- **Completeness.** `W^{1,p}(Ω)` is a Banach space. -/
instance completeSpace (a b : Fin N → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (BoxW1p a b p) :=
  (boxWeakGradientGraph_closed a b p).completeSpace_coe

/-- Sobolev elements satisfy the weak-derivative relation. -/
theorem hasWeakDeriv {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : BoxW1p a b p) (i : Fin N) :
    HasBoxWeakDeriv a b i (value u) (gradient i u) :=
  (mem_boxWeakGradientGraph_iff u.val).mp u.property i

/-- A function class determines its Sobolev element: the weak gradient is unique. -/
theorem value_injective {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective (value : BoxW1p a b p → Lp ℝ p (boxMeasure a b)) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext h
  funext i
  apply Lp.ext
  exact (hasWeakDeriv u i).unique (h.symm ▸ hasWeakDeriv v i)

/-- Assemble a Sobolev element from a function and its `Lp` weak derivatives. -/
def ofWeakGradient {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : (Fin N → ℝ) → ℝ) (g : Fin N → (Fin N → ℝ) → ℝ)
    (hf : MemLp f p (boxMeasure a b)) (hg : ∀ i, MemLp (g i) p (boxMeasure a b))
    (h : ∀ i, HasBoxWeakDeriv a b i f (g i)) : BoxW1p a b p :=
  ⟨(hf.toLp f, fun i => (hg i).toLp (g i)),
    (mem_boxWeakGradientGraph_iff _).mpr fun i =>
      (hasBoxWeakDeriv_congr (MemLp.coeFn_toLp hf) (MemLp.coeFn_toLp (hg i))).mpr (h i)⟩

theorem value_ofWeakGradient {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : (Fin N → ℝ) → ℝ}
    {g : Fin N → (Fin N → ℝ) → ℝ} (hf : MemLp f p (boxMeasure a b))
    (hg : ∀ i, MemLp (g i) p (boxMeasure a b)) (h : ∀ i, HasBoxWeakDeriv a b i f (g i)) :
    value (ofWeakGradient f g hf hg h) =ᵐ[boxMeasure a b] f :=
  MemLp.coeFn_toLp hf

theorem gradient_ofWeakGradient {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : (Fin N → ℝ) → ℝ}
    {g : Fin N → (Fin N → ℝ) → ℝ} (hf : MemLp f p (boxMeasure a b))
    (hg : ∀ i, MemLp (g i) p (boxMeasure a b)) (h : ∀ i, HasBoxWeakDeriv a b i f (g i))
    (i : Fin N) :
    gradient i (ofWeakGradient f g hf hg h) =ᵐ[boxMeasure a b] g i :=
  MemLp.coeFn_toLp (hg i)

/-- The graph norm controls the norm of the function. -/
theorem norm_value_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : BoxW1p a b p) : ‖value u‖ ≤ ‖u‖ :=
  le_max_left _ _

/-- The graph norm controls the norm of every coordinate derivative. -/
theorem norm_gradient_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : BoxW1p a b p) (i : Fin N) :
    ‖gradient i u‖ ≤ ‖u‖ := (norm_le_pi_norm u.val.2 i).trans (le_max_right _ _)

/-! ### Reflexivity, separability and weak compactness -/

/-- **Reflexivity.** `W^{1,p}(Ω)` is reflexive for `1 < p < ∞`. -/
theorem reflexive {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (BoxW1p a b p)) :=
  AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
    (AnalysisBase.FunctionalAnalysis.reflexive_prod
      (X := Lp ℝ p (boxMeasure a b)) (Y := Fin N → Lp ℝ p (boxMeasure a b))
      (AnalysisBase.Lp.reflexive_lp hp hp_top)
      (AnalysisBase.FunctionalAnalysis.reflexive_pi
        (E := fun _ : Fin N => Lp ℝ p (boxMeasure a b)) fun _ =>
          AnalysisBase.Lp.reflexive_lp hp hp_top))
    (boxWeakGradientGraph a b p) (boxWeakGradientGraph_closed a b p)

/-- Weak limits of function and gradient classes preserve the weak-derivative relation. -/
theorem hasBoxWeakDeriv_of_weak_limit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → Ambient a b p} {v : Ambient a b p}
    (hu : ∀ n i, HasBoxWeakDeriv a b i (u n).1 ((u n).2 i))
    (hf : ∀ F : StrongDual ℝ (Lp ℝ p (boxMeasure a b)),
      Tendsto (fun n => F (u n).1) l (𝓝 (F v.1)))
    (hg : ∀ i (F : StrongDual ℝ (Lp ℝ p (boxMeasure a b))),
      Tendsto (fun n => F ((u n).2 i)) l (𝓝 (F (v.2 i)))) :
    ∀ i, HasBoxWeakDeriv a b i v.1 (v.2 i) := by
  apply (mem_boxWeakGradientGraph_iff v).mp
  simp only [boxWeakGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i φ
  have hlim := (hg i (testPairing φ.memLp_top)).add
    (hf (testPairing (φ.memLp_top_partial i)))
  have heq (n : ι) : weakTest i φ (u n) = 0 := by
    have hmem := (mem_boxWeakGradientGraph_iff (u n)).mpr (hu n)
    simp only [boxWeakGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
    exact hmem i φ
  exact tendsto_nhds_unique (hlim.congr fun n => heq n)
    (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))

theorem isSeparable_boxMeasure (a b : Fin N → ℝ) : IsSeparable (boxMeasure a b) := by
  have : MeasurableSpace.CountablyGenerated (Fin N → ℝ) := inferInstance
  exact isSeparable_of_sigmaFinite _

/-- `W^{1,p}(Ω)` is separable for every finite exponent, including `p = 1`. -/
theorem separableSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (BoxW1p a b p) := by
  have : IsSeparable (boxMeasure a b) := isSeparable_boxMeasure a b
  have : Fact (p ≠ ⊤) := ⟨hp_top⟩
  have : SecondCountableTopology (Lp ℝ p (boxMeasure a b)) := Lp.SecondCountableTopology
  infer_instance

/-- The strong dual of `W^{1,p}(Ω)` is separable for `1 < p < ∞`. -/
theorem separableSpace_dual {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (BoxW1p a b p)) := by
  have : IsSeparable (boxMeasure a b) := isSeparable_boxMeasure a b
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Lp ℝ p (boxMeasure a b))) :=
    AnalysisBase.Lp.separableSpace_dual_lp hp hp_top
  have : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (Fin N → Lp ℝ p (boxMeasure a b))) :=
    AnalysisBase.FunctionalAnalysis.separable_dual_pi
      (E := fun _ : Fin N => Lp ℝ p (boxMeasure a b))
  let e : (StrongDual ℝ (Lp ℝ p (boxMeasure a b)) ×
      StrongDual ℝ (Fin N → Lp ℝ p (boxMeasure a b))) ≃L[ℝ]
      StrongDual ℝ (Ambient a b p) := ContinuousLinearMap.coprodEquivL ℝ
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Ambient a b p)) :=
    e.surjective.denseRange.separableSpace e.continuous
  let T : StrongDual ℝ (Ambient a b p) →L[ℝ] StrongDual ℝ (BoxW1p a b p) :=
    (boxWeakGradientGraph a b p).subtypeL.precomp ℝ
  have hT : Function.Surjective T := by
    intro g
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq (boxWeakGradientGraph a b p) g
    exact ⟨f, ContinuousLinearMap.ext hf⟩
  exact hT.denseRange.separableSpace T.continuous

/-- **Weak compactness.** A bounded sequence in `W^{1,p}(Ω)`, `1 < p < ∞`, has a weakly
convergent subsequence. -/
theorem exists_subseq_weakly_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → BoxW1p a b p}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (v : BoxW1p a b p) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ F : StrongDual ℝ (BoxW1p a b p), Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v)) := by
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (BoxW1p a b p)) :=
    separableSpace_dual hp hp_top
  exact AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto
    (X := BoxW1p a b p) (reflexive (a := a) (b := b) hp hp_top) hu

/-! ### Functions of class `C¹` up to the boundary -/

section C1

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

private theorem continuousOn_partial_of_contDiffAt {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1)) :
    ContinuousOn (fun x => fderiv ℝ u x (Pi.single i 1)) (Icc a b) := fun x hx =>
  (((hu x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt

private theorem continuousOn_of_contDiffAt' {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) : ContinuousOn u (Icc a b) := fun x hx =>
  (hu x hx).continuousAt.continuousWithinAt

/-- **A `C¹` function up to the boundary has its classical gradient as weak gradient.** If `u` is
of class `C¹` near every point of the closed box, `∂ᵢu` is its weak `i`-th derivative on the open
box. The boundary values of `u` play no role because the tests vanish near the boundary. -/
theorem hasBoxWeakDeriv_of_contDiffAt (hle : a ≤ b) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1)) :
    HasBoxWeakDeriv a b i u (fun x => fderiv ℝ u x (Pi.single i 1)) := by
  refine ⟨integrable_boxMeasure_of_continuousOn a b (continuousOn_of_contDiffAt' hu),
    integrable_boxMeasure_of_continuousOn a b (continuousOn_partial_of_contDiffAt hu i),
    fun φ => ?_⟩
  have hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 φ.toFun x :=
    fun x _ => φ.smooth.contDiffAt.of_le (by simp)
  have hbd : ∀ x ∈ frontier (Icc a b), φ.toFun x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hxo : x ∈ boxOpen a b := φ.support_subset hxs
    exact hx.2 ((isOpen_boxOpen a b).subset_interior_iff.2 (boxOpen_subset_Icc a b) hxo)
  have h := box_integration_by_parts_zero_boundary hle hφ hu hbd i
  rw [integral_boxMeasure_eq_Icc, integral_boxMeasure_eq_Icc]
  simpa [mul_comm, BoxTest.pderiv] using h

/-- The Sobolev element of a function of class `C¹` near the closed box. -/
def ofContDiffAt (hle : a ≤ b) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (p : ℝ≥0∞) [Fact (1 ≤ p)] : BoxW1p a b p :=
  ofWeakGradient (p := p) (f := u) (g := fun i x => fderiv ℝ u x (Pi.single i 1))
    ((memLp_top_boxMeasure_of_continuousOn a b (continuousOn_of_contDiffAt' hu)).mono_exponent
      le_top)
    (fun i => (memLp_top_boxMeasure_of_continuousOn a b
      (continuousOn_partial_of_contDiffAt hu i)).mono_exponent le_top)
    (hasBoxWeakDeriv_of_contDiffAt hle hu)

/-- The function class of `ofContDiffAt` is the function itself, almost everywhere. -/
theorem value_ofContDiffAt (hle : a ≤ b) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    value (ofContDiffAt hle hu p) =ᵐ[boxMeasure a b] u :=
  value_ofWeakGradient _ _ _

/-- The weak gradient of `ofContDiffAt` is the classical gradient, almost everywhere. -/
theorem gradient_ofContDiffAt (hle : a ≤ b) {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin (n + 1)) :
    gradient i (ofContDiffAt hle hu p) =ᵐ[boxMeasure a b]
      fun x => fderiv ℝ u x (Pi.single i 1) :=
  gradient_ofWeakGradient _ _ _ i

end C1

end

end AnalysisBase.Sobolev.BoxSobolev
