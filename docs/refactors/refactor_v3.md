# AnalysisBase audit · second pass · refactor v3

Source baseline `219ebc63`. Paths in this proposal are relative to `lean/AnalysisBase/`. The import and declaration inventories cover 551 files and 195,856 lines. The findings below are based on selected proofs and direct call sites. The snippets are developer sketches in the source namespaces. They have not been compiled.

## Organization and progress since v1

The mathematical chapters provide sensible entry points. All direct imports in the inventory are rooted in AnalysisBase, Mathlib or TauCeti. The two modules importing TauCeti directly are in Interface. BV, Sobolev and Lp account for 329 files together. The recurring problem in these chapters is a foundational result declared private in an application module, followed by a second proof in another module.

| v1 proposal | Current source evidence |
|---|---|
| Interval representatives | Still open. IntervalCalculus, IntervalWeakDerivative and IntervalEmbedding still have private proofs of `exists_ac_rep_of_weakDeriv_Ioo`. Four modules still construct `exists_test_primitive_Ioo`. |
| Translation and Haar mollification | Still open. Mollification, KolmogorovRiesz and BoxSobolevMollifier still define `shiftLp` privately. |
| Rectangle BV traces | Substantial progress. RectangleCutoff, RectangleCoordinates and RectangleTestDuality exist. The original two trace modules have shrunk. Reassess the remaining directional Green proof after these extractions. |
| Convex conjugacy | The audited consumers now reuse Conjugate. The original private-copy cleanup appears implemented in the source. |
| BV test-field divergence | TestFieldCalculus owns the shared lemmas and its clients import them. The new BV target below concerns the representation of the derivative measure. |
| Classical box estimates at infinity | The three original declarations remain finite-exponent results. I found no corresponding endpoint declarations in the audited box modules. |

The ledger contains 616 AnalysisBase theorem notes. It records 560 proof checks, six statements without a checked proof, and 50 notes without a formal statement. Review totals for all 662 AnalysisBase notes are 537 approved and 125 pending. The implementation observations above are source-level findings.

## 1. BV derivative measures · highest immediate return

`BoundedVariation/WeakApproximation.lean:30` introduces a long private development of representation and uniqueness. Its local `gradient_mass_eq_variation` at line 625 constructs a sharp gradient and proves uniqueness to identify its mass. `BoundedVariation/DerivativeInterface.lean:838` already exports exactly the needed mass identity as the second conjunct of `gradient_unique_mass`. DerivativeInterface imports only Mathlib and the BV spec at this snapshot, so it can be imported here directly.

```lean
-- Replacement proof of gradient_mass_eq_variation
exact (gradient_unique_mass hΩ hD hD).2
```

Start by making this one change. Trace remaining references in WeakApproximation before deleting local copies of `exists_sharp_gradient`, `vector_riesz_representation`, `gradient_unique_priv` and the helper chain leading to them. Keep or share `compact_cutoff`, which is still called by `exists_open_sdiff_cutoff` well after the copied block. Keep the restriction lemma and open-set variation identity used in the boundary argument. The public theorem tests the zero-extended measures against continuous compactly supported fields in the ambient space. Its strict convergence hypothesis controls mass near the boundary; preserve it.

**Acceptance.** One representation proof remains reachable from the strict-convergence theorem. Check the original WeakApproximation challenge and rebuild RectangleDerivative and CylinderL1Compactness, existing consumers of DerivativeInterface, if that module is edited.

## 2. Weak subsequence extraction from uniform approximations

Compare `Lp/DunfordPettis.lean:28,75` with `Lp/BitingYoung.lean:35,82`. Both implement diagonal extraction and the following Banach-space approximation theorem. There is no measure, order or reflexivity assumption on the ambient space in this statement. Reflexivity enters later for the approximating sequences.

```lean
theorem exists_weak_subsequence_of_approximations {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u : ℕ → X) (v : ℕ → ℕ → X) (δ : ℕ → ℝ)
    (hδnonneg : ∀ k, 0 ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ k n, ‖u n - v k n‖ ≤ δ k)
    (hv : ∀ k (σ : ℕ → ℕ), StrictMono σ →
      ∃ (y : X) (τ : ℕ → ℕ), StrictMono τ ∧
        ∀ f : StrongDual ℝ X,
          Tendsto (fun n => f (v k (σ (τ n)))) atTop (𝓝 (f y))) :
    ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ X, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  sorry
```

Place the two lemmas in FunctionalAnalysis under a weak-compactness module. Expose the diagonal lemma too: BitingYoung uses it independently at lines 277 and 599. Move the two proofs once and replace the four kinds of call sites (diagonal extraction, finite-measure high-tail truncations, biting on restricted sets, and σ-finite Dunford–Pettis). Retain the quantified hypothesis over every starting subsequence and the convergence against **all** continuous linear functionals. A diagonal argument over a countable family of test functionals would change the claim without an additional density argument.

**Acceptance.** Build both Lp modules. Keep the finite-measure tail assumptions in BitingYoung and the σ-finite tightness hypothesis in DunfordPettis. Neither belongs in the common functional-analysis lemma.

## 3. Convex conjugacy · strongest hypothesis simplification

In `Convex/Calculus.lean:691` (`conjugate_sum_attained`) and `Convex/FenchelRockafellar.lean:714` (`fenchel_rockafellar`), each proof immediately sets aside `hfl : LowerSemicontinuous f` and `hgl : LowerSemicontinuous g`. Start by elaborating copies with those two binders and their dummy assignments removed. Retain properness, convexity on the effective domain, the stated continuity qualification, and the respective finiteness hypotheses.

Expose the successful stronger statements under fresh names; let the original challenge-facing declarations call them. Next assess deriving the sum theorem from the generalized Fenchel–Rockafellar theorem using the identity operator and the tilt `x ↦ f x - p x`. The primal infimum is the negative conjugate of the sum; the dual terms should become the conjugates at `p - q` and `q`. Use properness and the common finite point before simplifying extended-real subtraction. Establish the infimal-convolution equality using weak duality for every split and the attained split for the reverse inequality. Do this as a second patch; merely removing the unused assumptions already yields a useful theorem.

If the bridge requires substantial additional arithmetic, share the existing supporting-subgradient lemma first (Calculus:320 and FenchelRockafellar:414). The adjacent theorem `continuity_qualification_iff` **uses** lower semicontinuity of g at line 667. Preserve that hypothesis there. Check both original challenges; test the stronger versions without lower-semicontinuity hypotheses in the local context.

## 4. Rellich compactness on the torus and cylinder

`Sobolev/TorusRellich.lean:151` and `Sobolev/CylinderRellich.lean:126` prove the same integrated spatial translation estimate for a smooth periodic function. Their right sides differ only in the order of two factors. The kernel-existence statements at TorusRellich:451 and CylinderRellich:727 also agree.

```lean
theorem smooth_translation_power {d : ℕ} (φ : SmoothPeriodic d)
    (h : EuclideanSpace ℝ (Fin d)) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, ‖φ.toTorus (x + torusQuotient d h) - φ.toTorus x‖ₑ ^ q
      ∂torusMeasure d) ≤
      ‖h‖ₑ ^ q * (d : ℝ≥0∞) ^ (q - 1) *
        ∑ i : Fin d, ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂torusMeasure d := by
  sorry
```

Extract the estimate and its smooth spatial prerequisites into a shared module over TorusDensity. Extract the normalized continuous torus kernel, retaining its support-in-a-neighborhood conclusion. Use commutativity to match the second caller's factor order. Replace the two private proof chains and build both Rellich modules. Keep time smoothing, spatial slicing at almost every time, and time-boundary estimates in CylinderRellich. Keep the existing strong-value and weak-gradient subsequence results as separate public consequences.

## 5. A measure-independent bounded multiplier lemma

`Sobolev/TorusProducts.lean:38`, `TorusLattice.lean:49`, and `TorusChainRule.lean:83` each prove strong convergence of a uniformly bounded, a.e.-convergent sequence of multipliers applied to a fixed Lp function. The latter two developments and the product rule need the same analytic step. Only the measure occurs in the conclusion.

Put a common real-valued result in Lp with an arbitrary measure μ and finite exponent 1 ≤ p < ∞. Start with the function-level formulation below to avoid requiring clients to construct identical proofs of MemLp.

```lean
theorem tendsto_eLpNorm_mul_sub_of_bounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {a : ℕ → α → ℝ} {b g : α → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : AEStronglyMeasurable b μ) (hg : MemLp g p μ)
    (haC : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ C) (hbC : ∀ᵐ x ∂μ, ‖b x‖ ≤ C)
    (hab : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => a n x) Filter.atTop (𝓝 (b x))) :
    Filter.Tendsto (fun n => eLpNorm (fun x => (a n x - b x) * g x) p μ)
      Filter.atTop (𝓝 0) := by
  sorry
```

For arbitrary μ, dominate the difference by `2 * C * ‖g x‖` and apply dominated convergence. An existing scalar proof for an arbitrary measure and finite real exponent is in `Lp/Nemytskii.lean:128`; expose or adapt it after searching the pinned Mathlib. Convert exponents with `p.toReal` only after ruling out infinity. Existing callers with a signed bound may use `|C|`. Derive one bundled Lp convergence wrapper and use it in all three Sobolev modules. A fixed multiplier acting on a varying Lp sequence is a separate operator-norm estimate and can include the infinity endpoint. Check all three existing Sobolev conclusions and avoid imposing finite total measure on the new lemma.

## Implementation order and verification

Start with BV and the weak subsequence extraction. Both remove independent reconstructions of substantial proofs. The convex generalization can proceed independently. Follow with the spatial Rellich estimate and bounded multipliers. Among v1 items, interval representatives still deserve priority for the interval PDE clients identified in v2.

For each patch preserve public imports and challenge signatures, run targeted builds via the shared build slot, then run preflight and the project check. For example:

```bash
python3 tools/mfg.py with-slot --purpose "BV derivative representation consumers" -- lake build AnalysisBase.BoundedVariation.WeakApproximation AnalysisBase.BoundedVariation.RectangleDerivative AnalysisBase.BoundedVariation.CylinderL1Compactness
python3 tools/mfg.py preflight --base main
python3 tools/mfg.py check
```

Report the proof copies removed and the callers and challenges actually checked. A new mathematical statement should have its own project record when submitted as a top-level result.
