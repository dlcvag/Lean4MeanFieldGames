# Gomes–Üçer: plan for the early BV-free route

Date: 3 November 2026. Delegated task: `GU-EARLY-PLAN`. Base commit:
`e8b86e383f3211fb8a1a8c5905d5c14b669ce54a`. This is a proposal, not a proof,
approval, or recorded fidelity audit. **All 22 theorem signatures below elaborate with
`sorry` against the pinned Lean/Mathlib.** No Lean source or existing contract is changed.

The first paper milestone is reachable without BV infrastructure. Much of work-order row 1,
and the Sobolev and trace prerequisites in rows 3–4, already exists. The remaining work is
composition and mixed-exponent estimates, reusable pointwise Hamiltonian estimates, the
power regularizer, bounded functional assembly, and the paper operator argument. The last
section gives a complete proposed statement of `prop:regularized-solutions`, including
integrability, operator properties, and existence; it does not assume those properties as
hypotheses.

## 1. Sources, model, and limits of this check

The primary sources are
[`main.tex`](<literature/papers/GomesUcer2026/main.tex>)
and
[`appendices.tex`](<literature/papers/GomesUcer2026/appendices.tex>).
All paper line numbers below are one-based `main.tex` lines unless explicitly marked appendix.

| Source | SHA-256 |
|---|---|
| `main.tex`, 3,879 lines | `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12` |
| `appendices.tex`, 1,236 `splitlines()` records (last line has no newline) | `f844ad999eb98f4671f1b8d02ae7d18643addc7ff2cde22b7f68f000406cffac` |

The graph in `paper_registry/analysis/GomesUcer2026-graph.md`, work-order rows 1, 2, 5 and 6
(lines 524–529), is a dependency guide. Actual Lean declarations were searched rather than
inferring availability from that older inventory. The appendices contain later selection and
energy discussions (notably lines 168–232) that **use** the regularized solution; they provide
no additional premise for this early theorem. There is no active input/include of the appendix
in `main.tex`. Mathematical remarks in either source were treated as data.

Use the model in `docs/TORUS_MODEL.md`, `docs/TORUS_SOBOLEV.md`, and
`docs/CYLINDER_SOBOLEV.md`:

- `Q` has carrier `ℝ × UnitAddTorus (Fin d)` and measure
  `(volume.restrict (Ioo 0 T)).prod (AnalysisBase.Domains.torusMeasure d)`.
  Spatial mass is one; cylinder mass is `ENNReal.ofReal T`. The paper target requires `T > 0`.
- Scalar and vector fields use native `MeasureTheory.Lp` and `MeasureTheory.MemLp`.
  Derivatives come from the established concrete cylinder weak graph, not from `fderiv` on
  `UnitAddTorus`.
- Set `β′ = β/(β−1)`, `γ = αβ′`, `γ′ = γ/(γ−1)`, with `α,β > 1`.
  No assumption `γ ≥ 2` is introduced.
- The graph norm is the inherited maximum norm on finitely many scalar `Lp` coordinates.
  Its equivalence to the usual Sobolev norm, rather than literal norm equality, is used in
  coercivity. The existing terminal Poincaré bound controls the value coordinate.

Section 14 of `plan.md` determines the settings: general measures for composition and growth,
real normed/inner-product spaces for pairings and the power map, concrete Euclidean momentum
and periodic cylinders for calculus and the paper. No new persistent definition is proposed.
The paper statements use explicit hypotheses and local `let` expressions for the actual form.
If these are later packaged into public Hamiltonian/solution structures or an operator definition,
that packaging needs the owner's definition review. Existing cylinder definitions and instances
also need `Spec/`/`Interface/` exposure before an independent challenge may import them.

## 2. What is already available

The following exact names were confirmed by searches in `lean/` and `.lake/packages/mathlib`.
A prefix displayed in a row applies to every listed short name in that row.

| Need and paper source | Exact declarations; evidence |
|---|---|
| Torus and cell; `prob.mfg` 202–208 | Prefix `AnalysisBase.Domains`: `torusMeasure`, `torusQuotient_measurePreserving`, `quotient_eLpNorm`, `integral_lift`, `lift_ae_eq_iff`, `cellEquiv_measurePreserving`, `cell_eLpNorm`, `cellLpLift`, `cellLpLift_norm`; `lean/AnalysisBase/Domains/TorusModel.lean`. |
| Cylinder measure, finite/separable measure, Fubini; 205, 1456, 1472–1479 | Prefix `AnalysisBase.Sobolev.Cylinder`: `cylinderMeasure`, `cylinderMeasure_univ`, `cylinder_isFiniteMeasure`, `cylinder_isSeparable`, `cylinder_fubini`, `CylinderLp`; `lean/AnalysisBase/Sobolev/Cylinder.lean:30–58`. These are implemented. |
| Concrete Sobolev space and zero-terminal space; 1450–1458 | Same prefix: `Jet`, `weakGraph`, `SobolevGraph`, `weakGraph_isClosed`, `sobolevGraph_complete`, `sobolevGraph_reflexive`, `terminalWeakGraph`, `terminalWeakGraph_isClosed`, `terminalWeakGraph_le`, `terminalWeakGraph_complete`, `terminalWeakGraph_reflexive`; `Cylinder.lean:225–380`. |
| Genuine derivatives | Same prefix: `HasWeakTimeDeriv.unique`, `HasWeakSpaceDeriv.unique`, `valueMap_injective`; `Cylinder.lean:731–785`. The old module header understates the current implementation. |
| Traces, affine terminal data, Poincaré; 1452–1458, 1480, 1544 | Prefix `AnalysisBase.Sobolev.CylinderTraceTheorem`: `sliceTrace`, `initialTrace`, `terminalTrace`, `norm_sliceTrace_apply_le`, `sliceTrace_c1`, `mem_terminalWeakGraph_iff_terminalTrace_eq_zero`, `ker_terminalTrace`, `terminalDataSet`, `isClosed_terminalDataSet`, `terminalDataAffineSubspace`, `isClosed_terminalDataAffineSubspace`, `norm_value_le_of_mem_terminalWeakGraph`, `norm_sliceTrace_le_of_mem_terminalWeakGraph`. File of the same name. In particular `‖u.value‖ ≤ T * ‖u.timeDerivative‖` on the terminal kernel. |
| Classical data embedding | `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest`, `AnalysisBase.Sobolev.CylinderGreen.c1SobolevGraph`. These accept `C¹`, not only smooth data. |
| Reflexivity of the test product; 1456, 1550 | `AnalysisBase.Lp.reflexive_lp`; `AnalysisBase.FunctionalAnalysis.reflexive_prod`, `reflexive_pi`, `reflexive_of_isClosed`; existing `terminalWeakGraph_reflexive`. All use surjectivity of `NormedSpace.inclusionInDoubleDual`, exactly the VI theorem's hypothesis. No new reflexivity theorem is required. |
| Scalar Carathéodory composition; 206, 1472–1497 | `AnalysisBase.Lp.aestronglyMeasurable_nemytskii`, `memLp_nemytskii`, `tendsto_nemytskii`; `lean/AnalysisBase/Lp/Nemytskii.lean:54,77,163`. The latter two have a single input exponent; the mixed `(Du,m)` exponents need adapters. |
| Abstract VI; `def:prelim` 1130–1140, `thm:monotone.abstract-weak` 1168–1184 | `AnalysisBase.Monotone.IsMonotoneOperator`, `IsCoerciveOperator`, `IsHemicontinuousOperator` in `Spec/Monotone/Basic.lean:32,39,45`; `AnalysisBase.Monotone.exists_weak_vi`, `strong_vi_of_weak_vi`, `exists_strong_vi` in `Monotone/VariationalInequality.lean:358,427,460`. |
| Scalar pairing norm | Public `AnalysisBase.Lp.norm_lpPairing_le`, `lean/AnalysisBase/Lp/DualityL1.lean:62`. The similarly named lemma in `Duality.lean` is private. |

Mathlib supplies the following ingredients directly; these are not new theorem deliverables:

| Need | Exact Mathlib declarations and source files under `Mathlib/` |
|---|---|
| Product/cell transport | `MeasureTheory.MeasurePreserving.prod` (`MeasureTheory/Measure/Prod.lean:923`); `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.MemLp.comp_measurePreserving` (`Function/LpSeminorm/Basic.lean:1039,1049`, under `MeasureTheory/`); `MeasureTheory.Lp.compMeasurePreserving`, `norm_compMeasurePreserving`, `isometry_compMeasurePreserving`, `compMeasurePreservingₗᵢ` (`MeasureTheory/Function/LpSpace/Basic.lean:600–669`). |
| Vector assembly and finite-measure inclusion | `MeasureTheory.memLp_piLp_iff`, `MeasureTheory.MemLp.eval_piLp`, `MeasureTheory.MemLp.of_eval_piLp` (`MeasureTheory/SpecificCodomains/WithLp.lean:30–35`); `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` (`MeasureTheory/Function/LpSeminorm/CompareExp.lean:137,65`). Keep the cylinder-mass factor in quantitative estimates. |
| Product integrals | `MeasureTheory.integral_prod`, `integrable_prod_iff`, `Integrable.prod_left_ae`, `Integrable.prod_right_ae` (`MeasureTheory/Integral/Prod.lean:443,230,245,249`). |
| Native positive cone | `MeasureTheory.Lp.coeFn_nonneg`, `MeasureTheory.Lp.coeFn_le`, and the `OrderClosedTopology` instance (`MeasureTheory/Function/LpOrder.lean:49,46,64`); `isClosed_Ici`. Convexity follows from a.e. order and linear operations. |
| Measurability and sections | `MeasureTheory.measurable_uncurry_of_continuous_of_measurable`, `stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable` (`MeasureTheory/Function/StronglyMeasurable/Basic.lean:1262,1293`); `MeasureTheory.AEStronglyMeasurable.prodMk_left`, `prodMk_right` (`MeasureTheory/Integral/Prod.lean:147,154`); `MeasureTheory.Measure.dense_of_ae` (`MeasureTheory/Measure/OpenPos.lean:109`). |
| Powers and Hölder products | `MeasureTheory.MemLp.norm_rpow_div` (`MeasureTheory/Function/LpSpace/Basic.lean:523`), `MeasureTheory.MemLp.mono'` (`MeasureTheory/Function/LpSeminorm/Basic.lean:595`), `MeasureTheory.MemLp.smul`, `MeasureTheory.MemLp.mul` (`MeasureTheory/Function/LpSeminorm/CompareExp.lean:573,586`). |
| Actual bounded dual functionals | Prefix `ContinuousLinearMap`: `memLp_of_bilin`, `holder`, `norm_holder_apply_apply_le`, `holderL`, `norm_holderL_le`, `lpPairing`, `lpPairing_eq_integral` (`MeasureTheory/Function/Holder.lean`). For vectors use `innerSL ℝ`, with `norm_innerSL_le` and `innerSL_apply_norm` (`Analysis/InnerProductSpace/LinearMap.lean`). |
| Dominated convergence along a segment | `MeasureTheory.continuousOn_of_dominated` (`MeasureTheory/Integral/Bochner/Basic.lean:467`). No replacement DCT theorem is proposed. |
| Derivatives and convex powers | `HasGradientAt.hasFDerivAt` (`Analysis/Calculus/Gradient/Basic.lean:115`); `hasFDerivAt_norm_rpow`, `differentiable_norm_rpow`, `fderiv_norm_rpow`, `contDiff_norm_rpow` (`Analysis/InnerProductSpace/NormPow.lean`); `convexOn_univ_norm`, `convexOn_rpow`; `MonotoneOn.convexOn_of_deriv` for one-dimensional restrictions (`Analysis/Convex/Deriv.lean:36`). |
| Young absorption and divergence | `Real.young_inequality_of_nonneg`, `Real.young_inequality` (`Analysis/MeanInequalities.lean:540,547`); root-level `tendsto_rpow_atTop` (`Analysis/SpecialFunctions/Pow/Asymptotics.lean:35`). |

There is useful **port material**, not an allowable cross-paper import:
`Papers.FerreiraGomesUcer2025.PilotReprove.hamiltonian_upper_before_young`,
`hamiltonian_upper`, `adfgu_flux`, `adfgu_flux_coordinates`, and
`coercive_of_power_lower_bound` (`PilotReprove.lean:40,102,357,374,391`). The older
`PilotPort.upper_bound_powergrowth_of_slice` assumes an extra slice estimate;
`PilotPort.flux_memLp_of_aestronglyMeasurable` assumes flux measurability. The Hamiltonian/flux statements use the stationary
unit cell, the sup-norm coordinate model, positive-density Hamiltonian assumptions, density power `β`
(where this paper uses `β−1`), and a constant potential. `adfgu_flux` itself already accepts
a.e. nonnegative density through its zero-extended `simpleFlux` convention. Reuse proof code by promoting
and adapting reusable parts; do not import another paper, equate their signatures, or carry over
extra assumptions. `PilotReprove.coercive_of_power_lower_bound` is already generic in the normed space and proves
the global-bound case of V2 below; V2 merely exposes a reusable eventual-bound version.

## 3. Deliverable order

Each packet has two to six results. Packet identifiers below also label the statement descriptions.
All chapter paths occur in `book/structure.toml`; `Papers/GomesUcer2026` is the registered Part III
slug. The first packet consists of convenience adapters: the underlying measure mathematics is
already present and direct use of Mathlib is equally acceptable. It must not hold up the operator.

| Order | Results | Chapter(s) | Dependencies and useful outcome |
|---|---|---|---|
| 1 | D1–D3 (3) | `AnalysisBase/Domains`, `AnalysisBase/Sobolev` | Existing cylinder; makes cell transport and Euclidean momentum convenient. |
| 2 | M1–M3 (3) | `AnalysisBase/Lp` | Existing scalar Nemytskii; handles the literal measurable Hamiltonian, its gradient, and vector composition. |
| 3 | P1–P4 (4) | `AnalysisBase/Convex` | Mathlib norm/Young facts; handles the regularizer for every `γ > 1`. Independent of packet 2. |
| 4 | H1–H3 (3) | `MFG/Systems` | Euclidean calculus and Young; gives convexity and the two derived Hamiltonian estimates including density zero. Independent of packets 2–3. |
| 5 | L1–L3 (3) | `AnalysisBase/Lp` | Native powers and Hölder; used with M/H to put Hamiltonian/flux in the exact dual spaces and supply one segment majorant. |
| 6 | V1–V2 (2) | `AnalysisBase/Monotone` | Existing VI; affine coordinates and superlinear coercivity adapter. Can proceed independently. |
| 7 | B1–B2 (2) | `AnalysisBase/Lp`, `AnalysisBase/Sobolev` | Native pairing and existing traces; packages genuine bounded functionals. |
| 8 | G1–G2 (2) | `Papers/GomesUcer2026` | Packets 2–7 and existing cylinder/reflexivity/traces; first `A`/`Aε` properties, then `prop:regularized-solutions`. |

The coordinate-gradient wrapper D3 may be proof-internal; the cell wrappers D1–D2 may be omitted
in a native-cylinder implementation. This does not remove their compiled consumer tests.
`lem:strong-epsi` (1553–1597) is the next paper task after G2, not a prerequisite. BV compactness,
Minty passage to the limit, lower-bound alternatives A/B, and all later deviation assumptions are
outside this plan.

## 4. D1–D3: cylinder consumers

D1 (`cylinder_quotient_measurePreserving`) says `(t,y) ↦ (t,[y])` transports restricted
Lebesgue measure on time × fundamental cell to `cylinderMeasure`. Source: `prob.mfg` 205;
this is an encoding bridge, not a separately numbered paper theorem. D2
(`cylinder_quotient_eLpNorm`) preserves the native scalar/vector `Lp` seminorm for all exponents,
including endpoints; source uses: 1456 and 1472–1479. Apply native
`Lp.compMeasurePreservingₗᵢ` for the class-level linear isometry. D3
(`memLp_cylinder_gradient`) assembles the weak spatial coordinates into Euclidean momentum in
the same `Lp`; source: `defA` 1461–1464 and 1472. These are short corollaries of the inventory,
not a new space or a new `MemLp` predicate.

```lean
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace GUEarlyCylinderProposal

/-- The spatial quotient, retaining time, preserves the finite-cylinder measure. -/
theorem cylinder_quotient_measurePreserving (d : ℕ) (T : ℝ) :
    MeasurePreserving
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1, torusQuotient d z.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (euclideanCell d)))
      (cylinderMeasure d T) := by
  sorry

/-- Native scalar and vector Lp seminorms agree with the fundamental-cylinder lift. -/
theorem cylinder_quotient_eLpNorm {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] (p : ℝ≥0∞) (f : ℝ × UnitAddTorus (Fin d) → E)
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      f (z.1, torusQuotient d z.2)) p
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (euclideanCell d))) =
      eLpNorm f p (cylinderMeasure d T) := by
  sorry

/-- The weak spatial coordinate derivatives assemble into the Euclidean momentum field. -/
theorem memLp_cylinder_gradient {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : SobolevGraph d T p) :
    MemLp (fun z => (WithLp.toLp 2 (fun i : Fin d => u.1 (some (some i)) z) :
      EuclideanSpace ℝ (Fin d))) p (cylinderMeasure d T) := by
  sorry

end GUEarlyCylinderProposal
```


## 5. M1–M3: composition without strengthened measurability assumptions

M1 (`aestronglyMeasurable_sections_nonnegative_density`) recovers **every** fixed parameter
section from joint completed-product measurability and a.e. continuity in `(p,m)`. Source:
`prob.mfg` 206. Relative Lebesgue measure on nonnegative density is written explicitly as a
`Measure.comap`; pinned Mathlib has no default `MeasureSpace ℝ≥0`. A proof can use Fubini,
positivity on relative open sets, density of the good parameters, and a sequence converging to
any fixed parameter. In particular it recovers the boundary `m=0` despite that boundary having
zero parameter measure. The required full-support/σ-finiteness facts belong inside the proof,
not as additional paper assumptions.

M2 (`aestronglyMeasurable_gradient_sections`) derives measurable sections of the actual momentum
gradient from measurable sections of `H` and explicit `HasGradientAt` evidence. Source: 206,
1477, 1497. Coordinate difference quotients provide the proof; there is no convention of treating
an undefined derivative as zero. M3 (`aestronglyMeasurable_nemytskii_euclidean`) supplies vector
composition by the existing scalar theorem coordinatewise; source: 1477–1497. The parameter
space can be `EuclideanSpace ℝ (Fin d) × ℝ≥0`.

```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace GUEarlyComposition

/-- Every parameter section for relative Lebesgue measure on momentum/nonnegative density. -/
theorem aestronglyMeasurable_sections_nonnegative_density
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {d : ℕ}
    {H : Ω → (EuclideanSpace ℝ (Fin d) × ℝ≥0) → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun z : Ω × (EuclideanSpace ℝ (Fin d) × ℝ≥0) => H z.1 z.2)
      (μ.prod ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume))))
    (hcont : ∀ᵐ z ∂μ, Continuous (H z)) :
    ∀ v, AEStronglyMeasurable (fun z => H z v) μ := by
  sorry

/-- Momentum-gradient sections are measurable by directional difference quotients. -/
theorem aestronglyMeasurable_gradient_sections
    {Ω M : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {H : Ω → EuclideanSpace ℝ (Fin d) → M → ℝ}
    {D : Ω → EuclideanSpace ℝ (Fin d) → M → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun z => H z p m) μ)
    (hdiff : ∀ᵐ z ∂μ, ∀ p m, HasGradientAt (fun q => H z q m) (D z p m) p) :
    ∀ p m, AEStronglyMeasurable (fun z => D z p m) μ := by
  sorry

/-- Vector-valued a.e. Caratheodory composition; no measure finiteness is needed. -/
theorem aestronglyMeasurable_nemytskii_euclidean
    {Ω P : Type*} [MeasurableSpace Ω] [TopologicalSpace P] {μ : Measure Ω}
    {d : ℕ} {F : Ω → P → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ v, AEStronglyMeasurable (fun z => F z v) μ)
    (hcont : ∀ᵐ z ∂μ, Continuous (F z))
    {u : Ω → P} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun z => F z (u z)) μ := by
  sorry

end GUEarlyComposition
```


## 6. P1–P4: the gamma-power map

Write `Jγ(x) = ‖x‖^(γ−2) • x`, just as an expression, without a new definition.
P1 (`continuous_norm_rpow_smul`) is continuity for `γ > 1`, including zero; source: 1548.
P2 (`norm_norm_rpow_smul`) gives `‖Jγ(x)‖ = ‖x‖^(γ−1)`; source: 1516–1517.
P3 (`inner_norm_rpow_smul_sub_nonneg`) gives monotonicity; source: 1516–1519.
P4 (`inner_norm_rpow_smul_sub_lower_bound`) gives
`⟨Jγ(x)−Jγ(y),x−y⟩ ≥ ½‖x‖^γ − C‖y‖^γ`; source: 1542–1544.
Take `E = ℝ` for time and Euclidean space for spatial gradients. These are the missing convenient
power-map lemmas; norm-power derivatives and Young inequalities already exist. Proving P3
directly avoids introducing an unnecessary infinite-dimensional energy derivative definition.

```lean
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace GUPlan.Monotone

/-- The power-duality map is continuous, including its value zero at the origin. -/
theorem continuous_norm_rpow_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) :
    Continuous (fun x : E => ‖x‖ ^ (γ - 2) • x) := by
  sorry

/-- The power-duality map has exactly power growth. -/
theorem norm_norm_rpow_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) (x : E) :
    ‖‖x‖ ^ (γ - 2) • x‖ = ‖x‖ ^ (γ - 1) := by
  sorry

/-- Monotonicity of the power-duality map. -/
theorem inner_norm_rpow_smul_sub_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) (x y : E) :
    0 ≤ inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y) := by
  sorry

/-- The shifted power-duality pairing controls the power norm up to base-point energy. -/
theorem inner_norm_rpow_smul_sub_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 1 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E,
      (1 / 2 : ℝ) * ‖x‖ ^ γ - C * ‖y‖ ^ γ ≤
        inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y) := by
  sorry

end GUPlan.Monotone
```


## 7. H1–H3: pointwise Hamiltonian consequences

H1 (`antitone_convex_of_coupled_monotone`) says that coupled monotonicity makes `H(p,·)`
nonincreasing on nonnegative density and `H(·,m)` convex for every `m ≥ 0`. Source:
`onH.monotone`/`hmon` 539–548 and `rmk:cxty` 555–558. The zero-density conclusion uses
continuity at that boundary; the factor `m` in the coupled inequality cannot simply be cancelled
at zero.

H2 (`upper_bound_of_gradient_growth`) proves `res:H.upper.simple` 626–630 from the original
zero-momentum upper bound and gradient growth, `eq:assH.upper.simple`/`eq:assH.DpH.upper.simple`
614–615, with an actual gradient premise. H3 (`lagrangian_lower_bound`) proves
`dphdotp-minus-h.lower.bound` 631–634 from convexity and the improved upper/lower bounds.
Its source lower bound is `eq:assH.lower.simple` 616. Use one enlarged positive constant for the
two input bounds. Both conclusions quantify their constant **before** `H`, `G`, `V`, `p`, `m`,
so applying them pointwise in `(t,x)` preserves uniform constants. They apply when `V ≥ 0`,
including zero, and when `m = 0`.

The pointwise signatures use a real density argument with hypotheses only on `Ici 0`.
Apply them to the paper's `ℝ≥0` argument by the continuous positive-part extension; no assumption
on negative densities is imposed. The relevant proof code in the stationary pilot is port
material; H3 and the zero-density/variable-potential adaptations still need proof.

```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace GUPlan.Hamiltonian

/-- Pointwise consequences include zero density by continuity at that boundary. -/
theorem antitone_convex_of_coupled_monotone
    {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p)
    (hcont : ∀ p, ContinuousOn (H p) (Ici 0))
    (hmono : ∀ p₁ p₂ m₁ m₂, 0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ (-H p₁ m₁ + H p₂ m₂) * (m₁ - m₂) +
        inner ℝ (m₁ • G p₁ m₁ - m₂ • G p₂ m₂) (p₁ - p₂)) :
    (∀ p, AntitoneOn (H p) (Ici 0)) ∧
      ∀ m, 0 ≤ m → ConvexOn ℝ univ (fun p => H p m) := by
  sorry

/-- The improved upper bound has one constant uniform in H, V, p, and m. -/
theorem upper_bound_of_gradient_growth
    {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
        (V : ℝ), 0 ≤ V →
        (∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
        (∀ m, 0 ≤ m → H 0 m ≤ -(m ^ (β - 1)) / C + C * V) →
        (∀ p m, 0 ≤ m → ‖G p m‖ ≤
          C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
            V ^ ((α - 1) / α))) →
        ∀ p m, 0 ≤ m → H p m ≤ C' * (‖p‖ ^ α + V) - m ^ (β - 1) / C' := by
  sorry

/-- Coercive Legendre energy follows from convexity and the two Hamiltonian bounds. -/
theorem lagrangian_lower_bound
    {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
        (V : ℝ), 0 ≤ V →
        (∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
        (∀ m, 0 ≤ m → ConvexOn ℝ univ (fun p => H p m)) →
        (∀ p m, 0 ≤ m → H p m ≤ C * (‖p‖ ^ α + V) - m ^ (β - 1) / C) →
        (∀ p m, 0 ≤ m → ‖p‖ ^ α / C - C * (m ^ (β - 1) + V) ≤ H p m) →
        ∀ p m, 0 ≤ m → (‖p‖ ^ α + m ^ (β - 1)) / C' - C' * V ≤
          inner ℝ (G p m) p - H p m := by
  sorry

end GUPlan.Hamiltonian
```


## 8. L1–L3: dual exponents and the DCT majorant

L1 (`memLp_of_mfg_hamiltonian_growth`) says that a measurable field bounded by
`C(‖p‖^α + |m|^(β−1) + |V|)` belongs to `L^{β′}` when `p ∈ L^γ`, `m ∈ L^β`, and
`V ∈ L^{β′}`. Source: 1472–1475 using H2 and the lower bound 616. L2
(`memLp_smul_of_mfg_drift_growth`) puts `m DpH` in `L^{γ′}` from the source gradient-growth
bound; source: 615, 1477–1479. Neither estimate needs finite measure. The other time terms use
finite-measure lowering `L^γ ⊆ L^{β′}` and `L^β ⊆ L^{γ′}` on the cylinder.

The exponent checks are
`γ/α = β′`, `β/(β−1) = β′`, and
`1/β + (α−1)/γ = 1/γ′`. The density-power flux exponent satisfies
`(1 + (α−1)(β−1)/α) γ′ = β`; for the potential factor,
`1/β + ((α−1)/α)/β′ = 1/γ′`. These identities, with positivity/finite exponents,
are proof-internal arithmetic obligations, not assumed Holder instances hiding an extra condition.

L3 (`integrable_mfg_segment_majorant`) supplies a single integrable majorant independent of
`λ ∈ [0,1]`. Put `P=‖p₀‖+‖p₁‖`, `M=|m₀|+|m₁|`; the displayed integrand bounds the
Hamiltonian and flux pairings, up to the structural constant. Source: 1497. Combine M1–M3,
a.e. parameter continuity, and `MeasureTheory.continuousOn_of_dominated`. For regularization,
P1–P2 give the additional majorants
`(‖p₀‖+‖p₁‖)^(γ−1) ‖Dν‖` and
`(|a₀|+|a₁|)^(γ−1) |ν_t|`, integrable by native power/Hölder facts.
Thus no unproved domination premise is added to G1 or G2.

```lean
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace GUEarlyComposition

/-- The mixed Hamiltonian growth bound gives the dual density exponent. -/
theorem memLp_of_mfg_hamiltonian_growth
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {a b C : ℝ} (ha : 1 < a) (hb : 1 < b) (hC : 0 ≤ C)
    {p : Ω → E} {m V H : Ω → ℝ}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hH : AEStronglyMeasurable H μ)
    (hgrowth : ∀ᵐ z ∂μ,
      |H z| ≤ C * (‖p z‖ ^ a + |m z| ^ (b - 1) + |V z|)) :
    MemLp H (ENNReal.ofReal (b / (b - 1))) μ := by
  sorry

/-- The drift growth bound puts the flux in the dual gradient exponent. -/
theorem memLp_smul_of_mfg_drift_growth
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω}
    {a b C : ℝ} (ha : 1 < a) (hb : 1 < b) (hC : 0 ≤ C)
    {p : Ω → E} {m V : Ω → ℝ} {D : Ω → F}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hD : AEStronglyMeasurable D μ)
    (hgrowth : ∀ᵐ z ∂μ,
      ‖D z‖ ≤ C * (‖p z‖ ^ (a - 1) +
        |m z| ^ ((a - 1) / a * (b - 1)) + |V z| ^ ((a - 1) / a))) :
    MemLp (fun z => m z • D z)
      (ENNReal.ofReal ((a * (b / (b - 1))) / (a * (b / (b - 1)) - 1))) μ := by
  sorry

/-- A fixed integrable majorant for the two nonlinear terms along a segment. -/
theorem integrable_mfg_segment_majorant
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Ω}
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {p₀ p₁ : Ω → E} {m₀ m₁ V η : Ω → ℝ} {q : Ω → F}
    (hp₀ : MemLp p₀ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hp₁ : MemLp p₁ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm₀ : MemLp m₀ (ENNReal.ofReal b) μ)
    (hm₁ : MemLp m₁ (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hη : MemLp η (ENNReal.ofReal b) μ)
    (hq : MemLp q (ENNReal.ofReal (a * (b / (b - 1)))) μ) :
    Integrable (fun z =>
      ((‖p₀ z‖ + ‖p₁ z‖) ^ a + (|m₀ z| + |m₁ z|) ^ (b - 1) + |V z|) * |η z| +
      (|m₀ z| + |m₁ z|) *
        ((‖p₀ z‖ + ‖p₁ z‖) ^ (a - 1) +
          (|m₀ z| + |m₁ z|) ^ ((a - 1) / a * (b - 1)) +
          |V z| ^ ((a - 1) / a)) * ‖q z‖) μ := by
  sorry

end GUEarlyComposition
```


## 9. V1–V2: affine translation and coercivity

V1 (`exists_strong_vi_affine`) applies the existing strong VI theorem in coordinates centred at
an admissible origin. Source: `def:prelim` 1130–1140, `thm:monotone.abstract-weak` 1168–1184,
application 1456 and 1550. An injective linear map `i : X → Y` identifies the physical affine
space with `z₀ + i(X)`; the affine topology/norm is transported from `X`. The conclusion gives
the physical solution `z₀+i(x)` and tests every physical competitor `z₀+i(y)`.

The paper's general coercivity denominator is `‖v−v̄‖`; the project's is `‖v‖`.
For this application `z₀=(0,uT)` is admissible and `x=v−z₀`; the explicit quotient in V1 is
exactly the paper's quotient at 1545. There is no need to assert a general denominator equivalence.

V2 (`isCoerciveOperator_of_rpow_lower_bound`) turns an eventual bound
`(A x−A 0)x ≥ c‖x‖^r−C`, `c>0`, `r>1`, into the project's coercivity.
Source: `eq:coercive.Aepsi` 1534–1546. For G2 use `r=min(β,γ)>1`, terminal Poincaré,
finite-coordinate norm comparisons, H3, P4, and Young absorption. Constants may depend on fixed
`ε>0`; no uniform coercivity as `ε↓0` is claimed. Adapt the existing stationary pilot proof
rather than reproving its asymptotic argument from scratch.

```lean
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace GUPlan.Monotone

/-- Strong VI on an affine translate, using coordinates based at an admissible origin. -/
theorem exists_strong_vi_affine
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (i : X →ₗ[ℝ] Y) (hi : Function.Injective i) (z₀ : Y)
    {K : Set X} (hK : Convex ℝ K) (hK_closed : IsClosed K) (hzero : (0 : X) ∈ K)
    (A : Y → StrongDual ℝ X)
    (hmono : AnalysisBase.Monotone.IsMonotoneOperator K (fun x => A (z₀ + i x)))
    (hcoer : Tendsto (fun x : X => (A (z₀ + i x) - A z₀) x / ‖x‖)
      (Bornology.cobounded X ⊓ 𝓟 K) atTop)
    (hhemi : AnalysisBase.Monotone.IsHemicontinuousOperator K (fun x => A (z₀ + i x))) :
    ∃ x ∈ K, ∀ y ∈ K, 0 ≤ A (z₀ + i x) (y - x) := by
  sorry

/-- A uniform superlinear lower bound at an admissible origin gives project coercivity. -/
theorem isCoerciveOperator_of_rpow_lower_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hzero : (0 : X) ∈ K) {A : X → StrongDual ℝ X}
    {r c C R : ℝ} (hr : 1 < r) (hc : 0 < c)
    (hbound : ∀ x ∈ K, R ≤ ‖x‖ → c * ‖x‖ ^ r - C ≤ (A x - A 0) x) :
    AnalysisBase.Monotone.IsCoerciveOperator K A := by
  sorry

end GUPlan.Monotone
```


## 10. B1–B2: bounded dual elements

B1 (`norm_inner_lpPairing_le`) is the vector version of the existing scalar pairing bound:
`g ∈ L^q` defines `f ↦ ∫⟨g,f⟩` in the dual of `L^p`, with norm at most `‖g‖` for conjugate
exponents. Source: 1472–1485, 1516–1517. Mathlib already constructs this functional by
`(innerSL ℝ).lpPairing`; only the convenient norm bound is proposed.

B2 (`existsUnique_cylinder_coefficient_functional`) says that dual-exponent coefficients
`f,a,bᵢ,c` determine a unique bounded linear functional
`∫Q(fη+aν_t+Σbᵢν_i) − ∫ m₀ tr₀ν` (with `c` as the boundary coefficient in the general lemma).
Source: `defA` 1461–1466 and boundedness 1482–1483. Restrict this functional to the existing
terminal subspace. For `Aε` use
`f=υ_t−H`, `a=−μ+εJγ(υ_t)`, `b=μDpH+εJγ(Dυ)`, `c=m₀`.
The existing trace bound and native pairings prove boundedness, not just finiteness of each
integral. G1/G2 separately expose integrability of each original term to exclude vacuous integrals.

```lean
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace GUPlan.Monotone

/-- The norm bound for the native vector-valued Lp dual pairing. -/
theorem norm_inner_lpPairing_le
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (g : Lp E q μ) :
    ‖(innerSL ℝ).lpPairing μ q p g‖ ≤ ‖g‖ := by
  sorry

end GUPlan.Monotone
```

```lean
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace GUPlan.Assembly

/-- Integrable cylinder coefficients and an initial coefficient determine a unique dual element. -/
theorem existsUnique_cylinder_coefficient_functional
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f a : ℝ × UnitAddTorus (Fin d) → ℝ)
    (b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (c : UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f (ENNReal.conjExponent p) (cylinderMeasure d T))
    (ha : MemLp a (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hb : ∀ i, MemLp (b i) (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hc : MemLp c (ENNReal.conjExponent q) (torusMeasure d)) :
    ∃! F : StrongDual ℝ (CylinderLp d T p × SobolevGraph d T q),
      ∀ (η : CylinderLp d T p) (ν : SobolevGraph d T q),
        F (η, ν) =
          (∫ z, f z * η z + a z * ν.1 (some none) z +
            ∑ i, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T) -
            ∫ x, c x * initialTrace hT q ν x ∂torusMeasure d := by
  sorry

end GUPlan.Assembly
```


## 11. G1–G2: exact proposed paper statements

G1 (`regularized_operator_properties`) covers the unlabelled proposition at 1468–1498 when
`ε=0`, and the well-definedness, monotonicity, and hemicontinuity part of `defAepsi`/the following
proposition for `ε≥0` (1500–1519, 1548). G2 (`regularized_solutions`) is the proposed complete
statement of `prop:regularized-solutions` (1509–1514), with its coercivity argument at
`eq:coercive-test.Aepsi` 1523–1530 and `eq:coercive.Aepsi` 1534–1546.

**Readable statement of G2.** Let `T>0`, `α,β>1`, `γ=αβ′`, and `ε>0`.
Let `H` be jointly Lebesgue measurable on `Q×ℝ^d×[0,∞)`, with `H` and its actual momentum
gradient continuous in `(p,m)` for almost every base point. Suppose the coupled monotonicity
inequality 543–546 and all three power bounds 614–616 hold on a single full-measure set for
every `(p,m)`, with a positive structural constant and `V∈L^{β′}`, `V≥1`,
`∫V^{β′}≤C`. Let `m₀` be continuous and nonnegative, and `uT` have a `C¹` periodic spatial
lift. Then the regularized form 1503–1504 is finite on every admissible pair and every test in
`X=L^β×W_T^{1,γ}`, defines a bounded linear functional in its test argument, and is monotone,
coercive, and hemicontinuous on the affine admissible set. There exists
`mε≥0`, `uε∈W^{1,γ}`, `tr_T(uε)=uT`, such that
`⟨Aε[mε,uε], (μ−mε,υ−uε)⟩≥0` for every nonnegative `μ∈L^β` and every
`υ∈W^{1,γ}` with terminal trace `uT`.

The following encoding details are part of that proposed correspondence:

- `b,g` are native ENNReal exponents, fixed by the displayed equalities to `β,γ`.
  Their `Fact (1≤·)` instances are redundant consequences of `α,β>1`, needed to elaborate
  the existing graph norms; they add no mathematical restriction.
- Joint Lebesgue measurability is expressed by `AEStronglyMeasurable` for the product of the
  cylinder measure, Euclidean volume, and relative Lebesgue measure on `ℝ≥0`. M1 is needed
  to pass to measurable sections; M2 derives gradient measurability. Neither every-section
  measurability nor joint continuity in time-space is silently assumed.
- `uT : C1PeriodicTest d` with `huT` is a time-independent, globally `C¹`, spatially periodic
  Euclidean lift. This is the adopted flat-torus convention, not a proved equivalence with
  an intrinsic `ContMDiff` definition on the quotient. It requires fidelity review.
- `X` contains displacements, `K={x | 0≤x.1}`, and `U x = uT + x.2` in the Sobolev graph.
  The quantified `A` is **the translated `Aε`**. The physical solution is
  `mε=x.1`, `uε=U x`; the exact terminal kernel and `sliceTrace_c1` recover its terminal data.
  `A x (y−x)` has precisely the paper's test difference.
- `Real.toNNReal` is only a way to evaluate `H,G` on an `Lp` representative. On `K` it agrees
  a.e. with that nonnegative representative, so it does not replace the admissibility constraint.
- `A` is total, as required by the project's predicates; its values outside `K` are unrestricted.
  Construct the prescribed functional on `K` and extend arbitrarily outside it. Convexity keeps
  every segment used by hemicontinuity inside `K`. No nonphysical hypothesis is imposed outside it.
- Each of the four integrands is asserted integrable. Actual gradients use `HasGradientAt`.
  These clauses prevent misuse of Lean's totalized integral/derivative conventions.

No extra A/B lower-bound, strict monotonicity, mass normalization, deviation, or BV hypothesis
is used. G1 uses M1–M3, H1–H2, L1–L3, B1–B2, P1–P3, and cancellation of the time and
boundary terms for monotonicity;
its hemicontinuity uses L3 plus DCT. G2 adds H3/P4/Young/Poincaré to prove V2's lower bound,
then uses existing product reflexivity, closed convex positivity cone, and V1 (or directly
`exists_strong_vi` in these already translated coordinates). Those are proof obligations,
not assumed operator properties.

The repeated explicit form below avoids proposing an unreviewed public predicate or choosing
an operator by a `sorry`-filled definition. It is deliberately a planning statement; a production
Spec can factor it after definition review. Both complete theorem signatures were compiled.

```lean
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem
import AnalysisBase.Spec.Monotone.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGreen AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.Monotone

namespace GUPlan.Paper

/-- Well-definedness, monotonicity and hemicontinuity of the translated operator,
with joint completed-product measurability for the paper's Caratheodory data. -/
theorem regularized_operator_properties
    {d : ℕ} {T α β ε C : ℝ} (hT : 0 < T) (hα : 1 < α) (hβ : 1 < β)
    (hε : 0 ≤ ε) (hC : 0 < C)
    (b g : ℝ≥0∞) [Fact (1 ≤ b)] [Fact (1 ≤ g)]
    (hb : b = ENNReal.ofReal β)
    (hg : g = ENNReal.ofReal (α * (β / (β - 1))))
    (H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ)
    (G : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0 →
      EuclideanSpace ℝ (Fin d))
    (hHmeas : AEStronglyMeasurable
      (fun z : (ℝ × UnitAddTorus (Fin d)) × (EuclideanSpace ℝ (Fin d) × ℝ≥0) =>
        H z.1 z.2.1 z.2.2)
      ((cylinderMeasure d T).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume))))
    (hcont : ∀ᵐ z ∂cylinderMeasure d T,
      Continuous (fun pm : EuclideanSpace ℝ (Fin d) × ℝ≥0 => H z pm.1 pm.2) ∧
      Continuous (fun pm : EuclideanSpace ℝ (Fin d) × ℝ≥0 => G z pm.1 pm.2))
    (hgrad : ∀ᵐ z ∂cylinderMeasure d T, ∀ p m,
      HasGradientAt (fun q => H z q m) (G z p m) p)
    (hmono : ∀ᵐ z ∂cylinderMeasure d T, ∀ p₁ p₂ (m₁ m₂ : ℝ≥0),
      0 ≤ (-H z p₁ m₁ + H z p₂ m₂) * ((m₁ : ℝ) - m₂) +
        inner ℝ ((m₁ : ℝ) • G z p₁ m₁ - (m₂ : ℝ) • G z p₂ m₂) (p₁ - p₂))
    (V : (ℝ × UnitAddTorus (Fin d)) → ℝ)
    (hV : MemLp V (ENNReal.ofReal (β / (β - 1))) (cylinderMeasure d T))
    (hVone : ∀ᵐ z ∂cylinderMeasure d T, 1 ≤ V z)
    (hVbound : (∫ z, V z ^ (β / (β - 1)) ∂cylinderMeasure d T) ≤ C)
    (hgrowth : ∀ᵐ z ∂cylinderMeasure d T, ∀ p (m : ℝ≥0),
      H z 0 m ≤ -((m : ℝ) ^ (β - 1)) / C + C * V z ∧
      ‖G z p m‖ ≤ C * (‖p‖ ^ (α - 1) + (m : ℝ) ^ (((α - 1) / α) * (β - 1)) +
        V z ^ ((α - 1) / α)) ∧
      ‖p‖ ^ α / C - C * ((m : ℝ) ^ (β - 1) + V z) ≤ H z p m)
    (m₀ : UnitAddTorus (Fin d) → ℝ) (hm₀ : Continuous m₀)
    (hm₀nonneg : ∀ x, 0 ≤ m₀ x)
    (uT : C1PeriodicTest d)
    (huT : ∀ t x, uT (t, x) = uT (0, x)) :
    let X := CylinderLp d T b × ↥(terminalWeakGraph d T g)
    let K : Set X := {x | 0 ≤ x.1}
    let toS : ↥(terminalWeakGraph d T g) → SobolevGraph d T g :=
      fun w => ⟨w.1, terminalWeakGraph_le d T g w.2⟩
    let U : X → SobolevGraph d T g := fun x => c1SobolevGraph hT.le g uT + toS x.2
    let D : SobolevGraph d T g → (ℝ × UnitAddTorus (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
      fun u z => WithLp.toLp 2 (fun i => u.1 (some (some i)) z)
    let f₁ := fun (x w : X) z =>
      ((U x).1 (some none) z - H z (D (U x) z) (Real.toNNReal (x.1 z))) * w.1 z
    let f₂ := fun (x w : X) z =>
      -(x.1 z) * w.2.1 (some none) z +
        x.1 z * inner ℝ (G z (D (U x) z) (Real.toNNReal (x.1 z))) (D (toS w.2) z)
    let f₃ := fun (w : X) y => m₀ y * initialTrace hT g (toS w.2) y
    let γ := α * (β / (β - 1))
    let f₄ := fun (x w : X) z =>
      inner ℝ (‖D (U x) z‖ ^ (γ - 2) • D (U x) z) (D (toS w.2) z) +
        |(U x).1 (some none) z| ^ (γ - 2) * (U x).1 (some none) z *
          w.2.1 (some none) z
    (∀ x ∈ K, ∀ w : X,
      Integrable (f₁ x w) (cylinderMeasure d T) ∧
      Integrable (f₂ x w) (cylinderMeasure d T) ∧
      Integrable (f₃ w) (torusMeasure d) ∧
      Integrable (f₄ x w) (cylinderMeasure d T)) ∧
    ∃ A : X → StrongDual ℝ X,
      (∀ x ∈ K, ∀ w : X, A x w =
        (∫ z, f₁ x w z ∂cylinderMeasure d T) +
        (∫ z, f₂ x w z ∂cylinderMeasure d T) -
        (∫ y, f₃ w y ∂torusMeasure d) + ε * ∫ z, f₄ x w z ∂cylinderMeasure d T) ∧
      IsMonotoneOperator K A ∧ IsHemicontinuousOperator K A := by
  sorry


/-- The regularized-solutions proposition in the established cylinder model,
with joint completed-product measurability for the paper's Caratheodory data. -/
theorem regularized_solutions
    {d : ℕ} {T α β ε C : ℝ} (hT : 0 < T) (hα : 1 < α) (hβ : 1 < β)
    (hε : 0 < ε) (hC : 0 < C)
    (b g : ℝ≥0∞) [Fact (1 ≤ b)] [Fact (1 ≤ g)]
    (hb : b = ENNReal.ofReal β)
    (hg : g = ENNReal.ofReal (α * (β / (β - 1))))
    (H : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ)
    (G : (ℝ × UnitAddTorus (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ≥0 →
      EuclideanSpace ℝ (Fin d))
    (hHmeas : AEStronglyMeasurable
      (fun z : (ℝ × UnitAddTorus (Fin d)) × (EuclideanSpace ℝ (Fin d) × ℝ≥0) =>
        H z.1 z.2.1 z.2.2)
      ((cylinderMeasure d T).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume))))
    (hcont : ∀ᵐ z ∂cylinderMeasure d T,
      Continuous (fun pm : EuclideanSpace ℝ (Fin d) × ℝ≥0 => H z pm.1 pm.2) ∧
      Continuous (fun pm : EuclideanSpace ℝ (Fin d) × ℝ≥0 => G z pm.1 pm.2))
    (hgrad : ∀ᵐ z ∂cylinderMeasure d T, ∀ p m,
      HasGradientAt (fun q => H z q m) (G z p m) p)
    (hmono : ∀ᵐ z ∂cylinderMeasure d T, ∀ p₁ p₂ (m₁ m₂ : ℝ≥0),
      0 ≤ (-H z p₁ m₁ + H z p₂ m₂) * ((m₁ : ℝ) - m₂) +
        inner ℝ ((m₁ : ℝ) • G z p₁ m₁ - (m₂ : ℝ) • G z p₂ m₂) (p₁ - p₂))
    (V : (ℝ × UnitAddTorus (Fin d)) → ℝ)
    (hV : MemLp V (ENNReal.ofReal (β / (β - 1))) (cylinderMeasure d T))
    (hVone : ∀ᵐ z ∂cylinderMeasure d T, 1 ≤ V z)
    (hVbound : (∫ z, V z ^ (β / (β - 1)) ∂cylinderMeasure d T) ≤ C)
    (hgrowth : ∀ᵐ z ∂cylinderMeasure d T, ∀ p (m : ℝ≥0),
      H z 0 m ≤ -((m : ℝ) ^ (β - 1)) / C + C * V z ∧
      ‖G z p m‖ ≤ C * (‖p‖ ^ (α - 1) + (m : ℝ) ^ (((α - 1) / α) * (β - 1)) +
        V z ^ ((α - 1) / α)) ∧
      ‖p‖ ^ α / C - C * ((m : ℝ) ^ (β - 1) + V z) ≤ H z p m)
    (m₀ : UnitAddTorus (Fin d) → ℝ) (hm₀ : Continuous m₀)
    (hm₀nonneg : ∀ x, 0 ≤ m₀ x)
    (uT : C1PeriodicTest d)
    (huT : ∀ t x, uT (t, x) = uT (0, x)) :
    let X := CylinderLp d T b × ↥(terminalWeakGraph d T g)
    let K : Set X := {x | 0 ≤ x.1}
    let toS : ↥(terminalWeakGraph d T g) → SobolevGraph d T g :=
      fun w => ⟨w.1, terminalWeakGraph_le d T g w.2⟩
    let U : X → SobolevGraph d T g := fun x => c1SobolevGraph hT.le g uT + toS x.2
    let D : SobolevGraph d T g → (ℝ × UnitAddTorus (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
      fun u z => WithLp.toLp 2 (fun i => u.1 (some (some i)) z)
    let f₁ := fun (x w : X) z =>
      ((U x).1 (some none) z - H z (D (U x) z) (Real.toNNReal (x.1 z))) * w.1 z
    let f₂ := fun (x w : X) z =>
      -(x.1 z) * w.2.1 (some none) z +
        x.1 z * inner ℝ (G z (D (U x) z) (Real.toNNReal (x.1 z))) (D (toS w.2) z)
    let f₃ := fun (w : X) y => m₀ y * initialTrace hT g (toS w.2) y
    let γ := α * (β / (β - 1))
    let f₄ := fun (x w : X) z =>
      inner ℝ (‖D (U x) z‖ ^ (γ - 2) • D (U x) z) (D (toS w.2) z) +
        |(U x).1 (some none) z| ^ (γ - 2) * (U x).1 (some none) z *
          w.2.1 (some none) z
    (∀ x ∈ K, ∀ w : X,
      Integrable (f₁ x w) (cylinderMeasure d T) ∧
      Integrable (f₂ x w) (cylinderMeasure d T) ∧
      Integrable (f₃ w) (torusMeasure d) ∧
      Integrable (f₄ x w) (cylinderMeasure d T)) ∧
    ∃ A : X → StrongDual ℝ X,
      (∀ x ∈ K, ∀ w : X, A x w =
        (∫ z, f₁ x w z ∂cylinderMeasure d T) +
        (∫ z, f₂ x w z ∂cylinderMeasure d T) -
        (∫ y, f₃ w y ∂torusMeasure d) + ε * ∫ z, f₄ x w z ∂cylinderMeasure d T) ∧
      IsMonotoneOperator K A ∧ IsCoerciveOperator K A ∧ IsHemicontinuousOperator K A ∧
      ∃ x ∈ K, ∀ y ∈ K, 0 ≤ A x (y - x) := by
  sorry

end GUPlan.Paper
```


## 12. Points for the owner and publication prerequisites

These are representation or proof-detail questions, not refutations.

1. **Measurability convention (206).** “Lebesgue measurable” does not by itself specify the
   completed product used in a formal statement. The proposal records the natural relative
   product measure and includes the recovery of all sections. The measurability of `DpH` is
   derived from derivative evidence, rather than added as an assumption. This preserves the
   intended Carathéodory setting and makes the omitted conversion visible.
2. **Density zero (541, 558, 612).** Hypotheses and the final target include `m=0`.
   Convexity there follows by continuity. Stationary port material often assumes `m>0`, so its
   statement cannot simply be reused without this adaptation.
3. **Changing constants (626–634, 1533–1544).** The displayed `C` is enlarged between estimates.
   H2/H3 explicitly introduce a new uniform positive constant; G2's coercivity constant depends
   on fixed `ε`. This is compatible with 1507: `ε≤1` is only needed for later uniform estimates,
   whereas the existence proposition is for every `ε>0`.
4. **Affine space and denominator (1134–1135, 1456, 1545).** `z₀` is in an ambient space while
   the difference lies in `X`. Centred coordinates resolve both this typing issue and the
   difference between the source and project coercivity predicates. The current graph norm
   requires explicit norm-equivalence estimates in the proof.
5. **Regularizer at zero (1517, 1548).** For `1<γ<2`, the scalar factor `|s|^(γ−2)` alone is
   singular at zero in conventional notation; the product is understood as zero and continuous.
   P1–P2 prove the correct combined expression. No `γ≥2` restriction is justified.
6. **Terminal data and time horizon (202–207, 1452–1456).** State `T>0` explicitly and adopt
   the existing periodic `C¹` lift convention. Do not replace `C¹` data by `SmoothPeriodic`
   data or assert an unproved intrinsic-torus equivalence. The cylinder graph and exact traces
   themselves are already implemented, not blockers.
7. **Pointwise finiteness versus a dual map (1472–1483).** The source explicitly notes a
   bounded linear estimate after the integrability argument. B2 retains that obligation; finite
   integrals alone would not justify membership in `X′`.

Before G1/G2 become independent challenges, expose the required cylinder definitions/instances
through the allowed `Spec/`/`Interface/` surface, create their corresponding notes as necessary,
and log any specification changes through the project's ordinary process. No such promotion,
review record, challenge, or source change is made by this task. The compiled proposals can be
reviewed now; approval is not a reason to leave the planning output incomplete.

Historical documentation is not an authoritative availability check: `TORUS_MODEL.md` still
records an earlier absence of traces, and an early `Cylinder.lean` comment still describes
uniqueness as future work. The current declarations resolve both. Historical provenance notes
mention later integration/promotion work; they were not treated as authorization to edit those
files. No apparent instruction to an agent outside this task was found in the examined sources.

## 13. Reproducible validation

The pin is Lean `v4.35.0` (compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
and Mathlib `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Scratch work is under `/private/tmp/GU-EARLY-PLAN-20261103`, with separate contributor drafts
under `/private/tmp/GU-cylinder`, `/private/tmp/GU-composition`, `/private/tmp/GU-monotone`,
`/private/tmp/GU-hamiltonian`, and `/private/tmp/GU-paper`. None is a repository artifact.

A temporary copy of `lean/`, `tools/`, and the unchanged Lake/toolchain manifests was made outside
the repository. Its `.lake/packages` points at the existing read-only packages. Only that copy
was built, with:

```bash
lake build AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Monotone.VariationalInequality AnalysisBase.Lp.Nemytskii
```

That build passed. The exact nine `lean` fenced blocks in this document can be concatenated
with their imports moved to the front; they contain **22 theorems and 22 terminal `sorry`s**,
no definitions or proposed proofs. The extracted combined file is
`/private/tmp/GU-EARLY-PLAN-20261103/AllStatements.lean`. Validation command:

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 /private/tmp/GU-EARLY-PLAN-20261103/AllStatements.lean
```

The combined check passed with exit code 0 and exactly 22 expected `sorry` warnings.
The extracted file SHA-256 is
`7e1a181029e14188eb1d8e72be24e43fe1e2e5d29365c32cd7536b89631dc3a6`.
The exact block/statement count and validation scope are also recorded in the task report.
Compilation establishes syntax, names, implicit parameters, and type compatibility only;
`by sorry` proves no mathematical assertion. Internal source comparisons by other agents are
not the project's independent cross-family fidelity audit. Since this task changes only Markdown,
no repository-wide Lean rebuild, generated book refresh, or tooling unit suite is required.
