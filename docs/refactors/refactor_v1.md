# AnalysisBase refactor proposals · v1

Developer handoff for Lean4MFG, 27 November 2026. Source baseline `a92ebc60`. Paths below are relative to `lean/AnalysisBase/` unless they start with another repository directory. Declaration names are the stable search anchors. The snippets use their source modules’ namespaces, imports, and scoped notation. A `sorry` in this document marks a proof to transplant or supply. All production declarations require complete proofs. This proposal has been checked against the source text. The proposed modules and endpoint proofs have yet to be elaborated.

## Work order

| Order | Change | Completion criterion |
|---|---|---|
| 1 | Interval representatives | Four interval modules use one construction. The existing public uniqueness and calculus results still build. |
| 2 | Translation and mollification | One Haar-measure convergence proof serves both scalar Euclidean and box callers. The shared translation module imports no Sobolev module. |
| 3 | Rectangle BV traces | Both trace files share one cutoff implementation. The ranking-paper trace modules build through their original imports. |
| 4 | Convex conjugacy | Six local proofs use the existing public conjugacy theorem. This is an independent small patch and can be taken first. |
| 5 | BV divergence | General field lemmas serve the five unit-field consumers and the weak-approximation proof. |
| 6 | Classical box estimates at infinity | Three new endpoint theorems cover the geometry allowed by their finite-exponent counterparts. |

Treat each row as an independently reviewable change. Rows 1–5 consolidate implementation. Preserve existing public declaration names, argument order, conclusions, module import paths, and independent challenges. Add ordinary implementation modules where needed. Reserve changes to mathematical targets for row 6. Search the pinned dependencies and current tree for each proposed helper before introducing a name.

## 1. Interval weak derivatives and absolutely continuous representatives

**Owner.** Use `Sobolev/IntervalWeakDerivative.lean` as the foundational module. It imports Mathlib and already owns the public `interval_weak_derivative_zero_constant`. Import it from `IntervalCalculus`, `IntervalEmbedding`, and `IntervalExtension`. This direction lets the foundational proof serve all three without importing product rules, extension operators, or compactness results.

**Declarations.** Expose the test-primitive lemma already present in the foundational file. Replace its weaker private representative construction with the stronger proof from `IntervalCalculus`. These signatures use only the hypotheses already present there.

```lean
lemma exists_test_primitive_Ioo {a b : ℝ} (hab : a < b) {η : ℝ → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo a b) (hη_int : ∫ x in a..b, η x = 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧ HasCompactSupport H ∧
      tsupport H ⊆ Ioo a b ∧ deriv H = η := by
  sorry

lemma exists_ac_rep_of_weakDeriv_Ioo {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : Integrable u (volume.restrict (Ioo a b)))
    (hg : Integrable g (volume.restrict (Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) :
    ∃ U : ℝ → ℝ,
      AbsolutelyContinuousOnInterval U a b ∧
      ContinuousOn U (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] U ∧
      (∀ᵐ x ∂volume, x ∈ uIcc a b → HasDerivAt U (g x) x) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x - U y = ∫ s in y..x, g s) := by
  sorry
```

1. Keep the normalized bump and its implementation details local to the foundational proof. Use `interval_weak_derivative_zero_constant` with local integrability obtained from integrability on the interval. Its public hypothesis is already weaker than those of the private zero-derivative lemmas.
2. In `IntervalCalculus`, call the common representative theorem in the product, chain, and zero-boundary proofs. Keep the test-primitive lemma available for the separate zero-boundary argument. In `IntervalEmbedding` and `IntervalWeakDerivative`, use the following projection wherever the proof needs only continuity, a.e. agreement, and increments.

```lean
obtain ⟨U, _, hcont, hae, _, hinc⟩ :=
  exists_ac_rep_of_weakDeriv_Ioo hab (hu.integrable hp) (hg.integrable hp) hweak
```

3. Retain the second conjunct of `interval_sobolev_continuous_representative`. It applies to **every** continuous representative. Transfer the increment identity using the existing equality-on-the-closed-interval lemma and a.e. agreement on the open interval.
4. In `IntervalExtension.ibp_of_endpoint_zero_Ioo` (a private lemma), obtain the AC representative, replace the original function under the integral by a.e. equality, apply AC integration by parts with the given test, and use its two zero endpoint values. This removes the second construction of a primitive plus a constant. Preserve the integrability arguments for the products when invoking the integral identities.
5. Remove superseded private lemmas only after checking their remaining uses. In particular, compare `eqOn_Icc_of_continuousOn_of_ae_eq_Ioo` and the test-pairing integrability helpers across the modules. Expose those with multiple surviving callers. Keep the real interval and the existing test class.

**Check.** Build all four modules, then `AnalysisBase.Sobolev.IntervalDual`, `PDEBase.Elliptic.IntervalSturmLiouville`, and `PDEBase.Control.FirstVariation`. Search for the defining declarations of the representative and test primitive. Each should have a single proof.

## 2. Put translation and Haar mollification in Lp

**Import order.** Create `Lp/Translation.lean` for scalar translations. Put the generic convergence proof in `Lp/Mollification.lean`, importing Translation and the existing Minkowski machinery. `Sobolev/BoxSobolevMollifier` and `Lp/TranslationContinuity` can then import the Lp results. Keep the original namespaces and signatures of public wrappers used by callers. The existing module named TranslationContinuity contains a shifted **mollification** theorem, so using it as the foundation would create an import cycle.

Use the present finite-dimensional Haar setting. The following is a candidate shared definition and its core API. Lift the proofs from `TranslationContinuity` and the generic box file. Keep the current curried continuous translation map as a private implementation detail if it makes the continuity proof shorter.

```lean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

noncomputable def shiftLp {p : ℝ≥0∞} (h : E) (g : Lp ℝ p μ) : Lp ℝ p μ :=
  Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right μ h) g

lemma shiftLp_zero {p : ℝ≥0∞} (g : Lp ℝ p μ) : shiftLp 0 g = g := by
  sorry

lemma continuous_shiftLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (g : Lp ℝ p μ) :
    Continuous (fun h : E => shiftLp h g) := by
  sorry

theorem exists_translate_eLpNorm_lt {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞) {f : E → ℝ}
    (hf : MemLp f p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x => f (x + h) - f x) p μ < ENNReal.ofReal ε := by
  sorry
```

- Move `exists_translate_eLpNorm_lt` under its existing fully qualified name. Use Mathlib’s `Continuous.compMeasurePreservingLp` as in the current proof. Keep the finite-exponent hypothesis for strong continuity. In `KolmogorovRiesz`, reuse the shift definition and continuity while preserving the distance-isometry step and the finite-net argument that yields **uniformity over a family**.
- Move the proof of `BoxSobolev.mollifier_tendsto_lp_of_haar` to `AnalysisBase.Lp.mollifier_tendsto_lp_of_haar`, retaining all four conclusions and the shrinking support radius. Let the old box declaration forward to it. Leave the standard bump sequence and `mollifier_props` at their existing box import path unless another caller actually requires them.
- Replace the long Euclidean proof in `Lp/Mollification.mollifier_tendsto_lp` by the specialization below. Remove its obsolete proof helpers after checking the rest of the file. Keep the kernel on the left of convolution here.

```lean
exact AnalysisBase.Lp.mollifier_tendsto_lp_of_haar
  (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  hp_one hp_top hρ_smooth hρ_supp hρ_int hρ_nonneg hf
```

- `Lp/TranslationContinuity` also imports `Sobolev/LipschitzMollify` for `convolution_lsmul_comm`. Use the existing proof via Mathlib’s `convolution_eq_swap` in Lp and forward the old Sobolev name. This resolves the second import while preserving the public shifted theorem’s opposite convolution order.

**Check.** Build `Lp.KolmogorovRiesz`, `Lp.Mollification`, `Lp.TranslationContinuity`, `Sobolev.BoxSobolevMollifier`, and `Sobolev.BoxSobolevDensity` under the AnalysisBase prefix. Check the four old shift implementations, both convolution orders, and the original box-qualified theorem name.

## 3. Share rectangle cutoffs, then split the trace argument

Start with `BoundedVariation/RectangleTrace` and `RectangleTraceSlices`. The second already imports the first, yet defines `trap′`, `normTrap′`, and `stepTrap′` locally (ASCII apostrophes in the code). The shared statements supply a natural module boundary.

**First patch.** Extract the existing formulas to `BoundedVariation/RectangleCutoff.lean` in a dedicated namespace such as `AnalysisBase.BoundedVariation.RectangleCutoff`. The normalization matters for the boundary term. Use the existing definitions and lift their proofs.

```lean
noncomputable def trap (u v δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - u) / δ) ((v - t) / δ)))

noncomputable def normTrap (u v δ t : ℝ) : ℝ :=
  (v - u - δ)⁻¹ * trap u v δ t

noncomputable def stepTrap (a u v δ t : ℝ) : ℝ :=
  ∫ s in a..t, normTrap u v δ s

theorem integral_normTrap {u v δ : ℝ} (hδ : 0 < δ) (huv : u + 2 * δ < v) :
    (∫ t in u..v, normTrap u v δ t) = 1 := by
  sorry

theorem hasDerivAt_stepTrap (a u v δ t : ℝ) :
    HasDerivAt (stepTrap a u v δ) (normTrap u v δ t) t := by
  sorry
```

Move continuity, support-side identities, plateau, integral, bounds, and the pointwise limit used in dominated convergence. Compare the hypotheses of the two limit statements before replacing `normTrap'_tendsto`. Keep a short specialization where one proof excludes the two endpoints explicitly. Import the extracted module in both clients and retire the primed definitions.

**Second patch.** Compare the one-dimensional test-duality arguments (the sections starting at lines 306 and 95 respectively at the baseline). Extract the common estimates that have matching hypotheses. Group the left-strip estimate and its reflected right-side version below the four-face theorem. A practical split is a module for one-dimensional test estimates, followed by a module for directional Green identities. The existing `RectangleTrace` remains the entry point for four-face existence, uniqueness, and classical traces. `RectangleTraceSlices` uses those helpers for strip convergence and order. Keep track of the outward signs at the two time faces and of the coordinate swap for spatial faces. Do not identify a trace defined a.e. with a pointwise boundary value.

**Check.** Build `AnalysisBase.BoundedVariation.RectangleLimit` and `RectangleTraceSlices`, then both paper modules `Papers.AlmadehBakaryanGomesUcer2026.Existence.TraceTemporal` and `TraceLateral` in their Lake package. Confirm one cutoff family serves both trace files and the public four-face statements retain their hypotheses and signs.

## 4. Use the public convex conjugacy lemma

`Convex/Conjugate.lean` imports only Mathlib and the convex spec. It already provides the required theorem. Add an explicit import of `AnalysisBase.Convex.Conjugate` to each consumer as needed and replace the calls, accounting for its explicit first argument `f`.

```lean
have hbot : conjugate f p ≠ ⊥ :=
  AnalysisBase.Convex.conjugate_ne_bot f hf p
```

| Consumers | Private declaration to remove |
|---|---|
| `Biconjugation`, `Calculus`, `FenchelRockafellar`, `Lagrangian` | `conjugate_ne_bot` |
| `ApproximateExtremality` | `conjugate_ne_bot_of_proper` |
| `Optimality` | `opt_conjugate_ne_bot`. Its `opt_fenchel_young` can also use `AnalysisBase.Convex.fenchel_young f hf x p`. |

**Check.** Build all six consumers. Confirm the replacements require only properness, including in the applications that lift a conjugate value to a real number. Keep the separate upper-finiteness hypothesis at each such lift.

## 5. Divergence of a test field

Create `BoundedVariation/TestFieldCalculus.lean` over `AnalysisBase.Spec.BoundedVariation.Basic`. Move the general field proofs from `WeakApproximation` into the BV namespace. The two statements intentionally use different assumptions. Vanishing outside topological support holds even for an arbitrary field because it is locally zero there.

```lean
theorem continuous_div_of_contDiff {d : ℕ} {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (div ψ) := by
  sorry

theorem div_eq_zero_of_notMem_tsupport_field {d : ℕ} {ψ : E d → E d}
    {x : E d} (hx : x ∉ tsupport ψ) : div ψ x = 0 := by
  sorry
```

In `VariationAlgebra`, `VariationDensity`, `Coarea`, `BoxCompactness`, and `SobolevInequalities`, use `continuous_div_of_contDiff φ.regular` and specialize the support lemma to `ψ := φ.val`. If convenient, expose one unit-field corollary for frequent dot-notation use. For an actual support inclusion, derive `tsupport (div ψ) ⊆ tsupport ψ` by taking the closure of the ordinary support inclusion into the closed set `tsupport ψ`. Keep this corollary only if a consumer uses it. Import the common module back into `WeakApproximation`.

**Check.** Build the six BV clients and confirm the five private coordinatewise proofs have disappeared. The public variation inequalities and weak convergence conclusions should have identical types.

## 6. Add the classical box endpoints

Implement explicit `_top` theorems first in `Sobolev/BoxTrace` and `BoxPoincare`. Start from the three finite-exponent statements. At infinity the slice estimate is Lipschitz, the Poincaré constant is the side length, and the trace estimate below keeps the specialization of the finite-exponent constants.

```lean
theorem box_c1_slice_holder_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1))
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {s t : ℝ} (hs : s ∈ Set.Icc (a i) (b i)) (ht : t ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth s y) - u (i.insertNth t y)) ⊤
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      ENNReal.ofReal |s - t| *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤
          (volume.restrict (Set.Icc a b)) := by
  sorry
```

```lean
theorem box_c1_face_trace_le_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) (hi : a i < b i)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i)) :
    eLpNorm (fun y => u (i.insertNth c y)) ⊤
        (volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) ≤
      eLpNorm u ⊤ (volume.restrict (Set.Icc a b)) +
        ENNReal.ofReal (b i - a i) *
          eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤
            (volume.restrict (Set.Icc a b)) := by
  sorry
```

```lean
theorem box_c1_poincare_face_top {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (i : Fin (n + 1))
    (hu_face : ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), u (i.insertNth (a i) x) = 0) :
    eLpNorm u ⊤ (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal (b i - a i) *
        eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤ (volume.restrict (Icc a b)) := by
  sorry
```

**Proof route.**

1. For a box with positive side lengths, show that a continuous quantity on the closed box is bounded at each point by its essential supremum for restricted volume. Use positivity of the volume of every relative neighborhood, including at corners. Apply this to the function and its continuous coordinate derivative. In particular, an a.e. bulk bound cannot simply be restricted to a fixed face.
2. For a fixed transverse point, integrate the coordinate derivative between the two slices. The resulting pointwise estimate is uniform in the transverse variable. Take the essential supremum on the face. For Poincaré, use the zero value at the lower face and the side length as the uniform distance bound.
3. For the face estimate on a nondegenerate box, the pointwise bound from step 1 already gives the stronger estimate by the bulk essential supremum of the function alone. Add the nonnegative derivative term to obtain the displayed compatibility statement.
4. Handle degeneracy explicitly. If a transverse side collapses, restricted transverse volume is zero, as is bulk volume. If only the normal side collapses, the two slice parameters coincide and the slice difference is zero. For Poincaré a collapsed side gives zero bulk norm. The face-trace theorem assumes positive normal width. Include the case of a zero-dimensional transverse face (`n = 0`), whose volume is nonzero.
5. If a uniform-in-`p` API is desired, give it a fresh name and split on `p = ⊤`, calling either the endpoint or existing finite theorem. At infinity check the actual Lean simplifications for `p.toReal⁻¹` and zero distances. Keep the existing finite-signature names callable. The finite-`p` dense-range proof in `BoxSobolevTrace` does not yield density in the $W^{1,\infty}$ norm. A trace on that space needs its own argument and lies outside this patch.

**Check.** Add the endpoint statements independently to the challenge layer with matching configuration targets and theorem notes under the project workflow. If extending the existing box challenge files, log the reason in `docs/SPEC_CHANGES.md`; retain all existing targets. Verify the three endpoint targets against their implementations, including degeneracy. Record challenge checks and review status separately.

## Verification and handoff

From the repository root, use the shared build slot for every manual Lean build. Substitute the module targets listed in each row. For the rectangle work, run the paper build from its own package. The commands below exercise the interval and rectangle callers and run the project checks.

```bash
python3 tools/mfg.py with-slot --purpose "interval representative consumers" -- lake build \
  AnalysisBase.Sobolev.IntervalWeakDerivative AnalysisBase.Sobolev.IntervalCalculus \
  AnalysisBase.Sobolev.IntervalEmbedding AnalysisBase.Sobolev.IntervalExtension \
  AnalysisBase.Sobolev.IntervalDual PDEBase.Elliptic.IntervalSturmLiouville \
  PDEBase.Control.FirstVariation

(
  cd examples/AlmadehBakaryanGomesUcer2026 || exit 1
  python3 ../../tools/mfg.py with-slot --purpose "ranking paper trace consumers" -- lake build \
    Papers.AlmadehBakaryanGomesUcer2026.Existence.TraceTemporal \
    Papers.AlmadehBakaryanGomesUcer2026.Existence.TraceLateral
)

python3 tools/mfg.py preflight --base main
python3 tools/mfg.py check
```

For each patch, report the shared declarations, deleted proof copies, remaining compatibility wrappers, and the modules actually built. For endpoint work also report which new challenges passed and which reviews are current. Acceptance of an implementation refactor requires the old consumer and challenge signatures to elaborate. A shorter file alone does not establish this.
