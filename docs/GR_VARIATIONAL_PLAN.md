# Gomes–Ricciardi: variational toolkit statement plan

Prepared 3 November 2026 for `GR-VARIATIONAL-PLAN`. **Plan only:** the 33 proposed theorems
below have `sorry` proofs, and the two proposed definitions require owner review. Elaboration
is not a proof or a fidelity approval. No production Lean, challenges, records, or bibliography
were changed.

## Scope and evidence

This extends item 2 of the reusable-infrastructure order in
[`GomesRicciardi2026-graph.md`](../paper_registry/analysis/GomesRicciardi2026-graph.md).
The abstract duality chain remains in [`CONVEX_DUALITY_PLAN.md`](CONVEX_DUALITY_PLAN.md).
Its definitions have since entered `AnalysisBase.Spec.Convex.Basic`; this plan imports those
actual definitions, rather than copying the earlier document's scratch definitions. The graph's
sentence saying the generic plan is absent is stale at this checkout.

| Input | Version |
|---|---|
| Branch, verified before reading the packet | `work/GR-VARIATIONAL-PLAN` |
| Initial commit | `f7350d3aa948bb7e008f8eaf89e7057b6ba9a4d2` |
| Lean / Mathlib | `leanprover/lean4:v4.35.0` / `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Paper | `final_version.tex`, SHA-256 `5d1479733b76680bd2354ad31c2a21e0c0503564368cdde5d8942eb0ce7fdba3` |
| Imported specification | `lean/AnalysisBase/Spec/Convex/Basic.lean`, SHA-256 `9dff577d08154dac31d1d705c7ef5914f0d178ce7591183667a9d2f4a3d3c25c` |

All paper lines refer to the file under
`literature/papers/GomesRicciardi2026/`.
Section 4 is lines 1098–1293. Earlier definitions and growth assumptions and the later weak
lower-semicontinuity uses are included because Section 4 depends on this toolkit.

The inventory distinguishes proved project results, Mathlib ingredients, and pending challenges.
Searching the pinned source, not online Mathlib documentation, established the reuse entries.
The exact names below were searched in `.lake/packages/mathlib/Mathlib` and `lean/`; absence
claims mean no matching implementation was found at this pin, not a claim about future Mathlib.

## Paper coverage and existing declarations

All project names in this paragraph have prefix `AnalysisBase.Convex.`. The existing definitions
are `IsProper`, `conjugate`, `subdifferential`, and `infConvolution` in
[`Spec/Convex/Basic.lean`](../lean/AnalysisBase/Spec/Convex/Basic.lean).
Proved foundations are `exists_subgradient_of_continuousAt` and `eq_iSup_affine_minorants` in
[`Convex/Duality.lean`](../lean/AnalysisBase/Convex/Duality.lean), and
`hasFDerivAt_of_continuous_subgradient` and `contDiff_of_continuous_subgradient` in
[`Convex/Subgradient.lean`](../lean/AnalysisBase/Convex/Subgradient.lean).
The existing `lintegral_le_liminf_of_weakly_tendsto` in
[`Convex/WeakLowerSemicontinuity.lean`](../lean/AnalysisBase/Convex/WeakLowerSemicontinuity.lean)
is proved for an autonomous nonnegative integrand with a nonnegative weight.

`fenchel_young`, `fenchel_equality`, `conjugate_antitone`, `conjugate_lowerSemicontinuous`,
`conjugate_indicator`, and `conjugate_translate_add_linear` occur in the independent challenges
in `Challenges/AnalysisBase/Convex/{Conjugate,Calculus}.lean`. They are **pending contracts**,
not available proved library declarations. The same distinction applies to abstract FR.

| Paper use and source lines | Confirmed reusable declarations | Missing work proposed here |
|---|---|---|
| Primitive, power-growth conjugates: 445–459, 608–640 | `Real.young_inequality_of_nonneg`, `Real.young_inequality_eq_iff_of_nonneg`; `strictConvexOn_rpow`, `convexOn_rpow`; `integral_rpow`; project `conjugate` | Exact norm-power formula, uniform dual growth, primitive growth/strictness, positive-part growth for the half-line conjugate: G2–G3. |
| Endpoint, monotonicity, plateau: 647–659 | `MonotoneOn.tendsto_nhdsWithin_Ioo_right`; `intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right`; `StrictMonoOn.strictConvexOn_of_deriv` | The finite right limit at zero, primitive endpoint derivative, and zero plateau: G2–G3. |
| Continuity, optimizers, inverse gradients: 551–566, 588–599, 633, 1184 | `ConvexOn.continuousOn`; project subgradient differentiability bridges listed above | Uniform-coercivity parameter continuity; attained unique optimizers and correct full-space/half-line differentiability: G3–G4. |
| Affine terminal indicator: 1132–1146, 1175, 1211–1254 | `IsOpen.lowerSemicontinuous_indicator`; pending `conjugate_indicator`, `conjugate_translate_add_linear` | Proper closed convex affine constraint and annihilator formula: G1. |
| Convex continuous integral on the primal space: 1147–1153, 1175–1184 | `MeasureTheory.continuousAt_of_dominated`; `MeasureTheory.integral_convexOn_of_integrand_ae`; `ConvexOn.comp` | Thin integrability/continuity/convexity corollaries on `C(K,E)` with explicit domination: G6. |
| Signed and vector continuous dual: 1196–1211 | `RealRMK.integral_rieszMeasure`, `RealRMK.rieszMeasure_integralPositiveLinearMap`, `RealRMK.integralPositiveLinearMap_rieszMeasure`; `MeasureTheory.VectorMeasure.integral` | Positive RMK is not full signed duality. Assemble scalar signed representation, norm equality, coordinate representation and its converse: G7. |
| Pointwise and integral conjugation; singular exclusion: 1255–1262 | `MeasureTheory.SignedMeasure.integrable_rnDeriv`, `MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq`, `MeasureTheory.SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq`, `MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq` | Pointwise composition formula, conjugation/integration interchange, exclusion of singular mass, finite-action criterion: G8. RN decomposition alone proves none of these. |
| Perspective, vacuum, equality cases: 499–506, 1275–1287 | `StrictConvexOn.lt_on_openSegment`, `StrictConvexOn.eq_of_isMinOn`; ordinary convexity arithmetic | Perspective definition and convexity/l.s.c.; ray equality and combined strictness: G5. No existing perspective API was found. |
| Finite action and strict integral convexity: 913–967, 1108–1119, 1275–1287 | `MeasureTheory.MemLp.mul`, `MeasureTheory.integrable_norm_rpow_iff`, `MeasureTheory.integral_pos_iff_support_of_nonneg_ae` | Finite action gives the density/flux exponents; strictness after integration is modulo a.e. equality: G9. |
| Weak integral l.s.c.: 1944–1952, 1960–1962 | Project autonomous theorem above; `Convex.toWeakSpace_closure`; `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`; `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`; `MeasureTheory.lintegral_liminf_le'` | Spatially dependent convex integrands, integrable lower bounds, topological weak l.s.c. and weighted liminf: G10. |

Relevant Mathlib files, relative to `.lake/packages/mathlib/Mathlib/`:

- Growth/calculus: `Analysis/MeanInequalities.lean`, `Analysis/Convex/{Function,Deriv,Continuous}.lean`,
  `Analysis/Convex/SpecificFunctions/Basic.lean`, `Analysis/SpecialFunctions/Integrals/Basic.lean`,
  `Topology/Order/Monotone.lean`, and `MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`.
- Integration/weak topology: `MeasureTheory/Integral/Bochner/Basic.lean`,
  `MeasureTheory/Integral/Lebesgue/Add.lean`, `MeasureTheory/Function/ConvergenceInMeasure.lean`,
  `MeasureTheory/Function/L1Space/Integrable.lean`,
  `MeasureTheory/Function/LpSeminorm/CompareExp.lean`, `Analysis/LocallyConvex/WeakSpace.lean`.
- Measures: `MeasureTheory/Integral/RieszMarkovKakutani/Real.lean`,
  `MeasureTheory/VectorMeasure/Integral.lean`,
  `MeasureTheory/VectorMeasure/Decomposition/{Lebesgue,RadonNikodym}.lean`, and
  `MeasureTheory/VectorMeasure/Variation/SignedMeasure.lean`.

The project's `AnalysisBase.Lp.exists_integrable_representer_simple` and
`AnalysisBase.Lp.exists_representer_of_finiteMeasure` reuse signed RN machinery for `Lp`.
They do not identify the full dual of `C(K)`.

## Representation choices and the two definitions needing review

Keep `EReal`, `StrongDual`, the existing conjugate, and finite-domain `ConvexOn` conventions.
There is no new convexity predicate, dual space, normal-integrand structure, or measure type.
`EuclideanSpace ℝ (Fin d)` is used for momentum and flux. General measures are used for integral
estimates; compact metric Borel spaces for signed RMK and integral conjugation. This includes
the compact closure of a bounded cylinder and ensures regularity of finite Borel measures.

**`perspective L (m,w)`** is `m * L (m⁻¹ • w)` when `m>0`, zero at `(0,0)`, and `⊤` elsewhere.
Its input `L` is real-valued: the growth results first establish finiteness of `H*`, permitting
`L(v)=(H*(-v)).toReal`. Positivity is tested before division. This is the paper's superlinear
vacuum convention, not the general recession extension for arbitrary convex functions.
Convexity holds without superlinearity; lower semicontinuity with this vacuum convention
requires it. For example, `L=0` gives a convex perspective that is not l.s.c. at `(0,w≠0)`.
For `L(v)=‖v‖²`, the finite domain is `{m>0} ∪ {(0,0)}` and the stated l.s.c. property holds.

**`erealIntegral μ f`** is the extended integral of the positive part minus that of the negative
part, using `EReal.toENNReal` and Mathlib's `lintegral`. It is a total formal expression, but its
analytic use here always has an integrable real lower bound. That prevents an undefined
infinite-positive-minus-infinite-negative interpretation. For nonnegative measurable inputs
it preserves `+∞`; for integrable real inputs it is the coerced Bochner integral. On a probability
space, constant `−1` integrates to `−1`, and constant `⊤` to `⊤`. Constant `⊤` on a zero measure
space integrates to zero, as it should. No result uses `toReal` to erase a possible infinite cost.
The bridge to Bochner integration explicitly assumes integrability.

Both definitions are proposed with actual bodies in the compiled listing. If adopted, their
reviewed definitions belong under `AnalysisBase/Spec/Convex`, with definition notes. This plan
does not change that trusted layer or approve those definitions. The two integration bridge
results are adaptations of existing Mathlib integration theory, not a new integration theory.

For Section 4 take `K=[0,T]×closure Ω`, and let `μ` be bulk Lebesgue measure on the cylinder,
viewed as a finite Borel measure on `K`. Initially retain all signed measures on `K`, including
those on its boundary. Integrands can be defined arbitrarily, for example as zero, on the
`μ`-null boundary. The Carathéodory and bounded-ball domination assumptions avoid demanding
continuous boundary extensions of `H` or `f`.

The generic integral theorem uses `EuclideanSpace ℝ (Fin (1+n))`; the pointwise formula uses
`ℝ × EuclideanSpace ℝ (Fin n)`. The existing continuous linear equivalence below was separately
elaborated, so no new coordinate definition is needed:

```lean
fun n : ℕ =>
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := n)).trans
    ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))))
```

The signed pairing is Mathlib's vector-measure integral, written `∫ᵛ x, u x ∂•ν`.
Continuous tests on compact `K` are integrable against a finite signed measure's total variation;
the totalization of that integral therefore introduces no default-zero issue in the RMK targets.
Finite-coordinate representation is sufficient; no Banach-valued Radon–Nikodym property is needed.

## Book sources and exact scope of attribution

Page numbers below are **printed pages**, not PDF indices. The local copies are
`literature/books/foundations/Brezis2011.pdf` and `EkelandTemam1999.pdf` under the Dropbox project.
Relevant Brezis pages were extracted and Ekeland–Temam pages visually inspected; the latter PDF
has scanned images. Both PDFs have an offset of 15 at the cited main-text pages.
Existing bibliography keys are `brezisFunctionalAnalysisSobolev2010` (2011 book) and `Ekeland`.
No key was invented or added for other sources.

| Ref. | Verified source and what it supports |
|---|---|
| B1 | Ekeland–Temam, I §4, p. 17, formulas (4.5), (4.7)–(4.9), and Proposition I.4.2 / Remark I.4.1, pp. 19–20: order reversal, scaling/translation, norm-power conjugacy. Uniform two-sided growth is a derived comparison. |
| B2 | Brezis, §1.4, Example 2, p. 14: indicator of a subspace has the annihilator's indicator as conjugate. Translation and affine perturbation use B1. |
| B3 | Ekeland–Temam, Proposition I.5.1, p. 21: Fenchel equality and subgradient characterization. Boundary threshold and half-line optimizer statements are derived one-dimensional consequences, not a claim of global strictness. |
| B4 | Rockafellar, *Convex Analysis*, §5, p. 35: perspective/homogeneous construction; §13, Corollary 13.5.1, p. 119: closed perspective through recession. Ray equality and strictness after adding `F` are derived consequences, not separately attributed theorems. [Book text](https://djvu.online/file/68u51YEBQaqiP). |
| B5 | Rockafellar, *Convex Analysis*, Theorems 26.5–26.6, pp. 258–260: Legendre inversion and the finite differentiable strictly convex superlinear case. Parameter-continuity proposals additionally use uniform coercivity and compact maximization; they are not verbatim book statements. [Book text](https://djvu.online/file/68u51YEBQaqiP). |
| B6 | Brezis, Theorem 4.31, p. 116, with the preceding Radon-measure discussion pp. 115–116: scalar signed representation. Compact metric spaces and finite coordinates are the standard extension/assembly proposed here. |
| B7 | Ekeland–Temam, Proposition IV.1.2, p. 78, and Brezis, Exercise 4.10, p. 120: conjugation of integral functionals on `Lp`. These **do not by themselves cover singular measures in the dual of `C(K)`**. The exact additional source is Rockafellar, *Integrals which are convex functionals, II* (1971), Corollary 4A, pp. 453–454: the integral conjugate on absolutely continuous measures, `+∞` otherwise. [Primary article](https://msp.org/pjm/1971/39-2/pjm-v39-n2-p10-p.pdf). No exact book version of this measure-dual statement was verified. |
| B8 | Brezis, Corollary 3.9, p. 61: convex norm-l.s.c. implies weak l.s.c.; Exercise 4.10, p. 120, and Fatou's lemma p. 90: the convex-integral argument. Spatial dependence, weights and integrable lower bounds are explicit extensions in these proposals. |
| B9 | Brezis, dominated convergence Theorem 4.2, p. 90; Ekeland–Temam, Proposition IV.1.1, pp. 77–78: continuity of integral operators. The `C(K)` bounded-ball dominated statements are direct adaptations, not the book's exact `Lp` formulation. |
| B10 | Brezis, Hölder and Young inequalities, Theorem 4.6 and its proof, p. 92: the exponent calculation in finite-action estimates. Combining these with B1/B4 yields the proposed action consequences. |

The primitive endpoint, primitive parameter-continuity, and extended-integral compatibility
targets are elementary bridges derived using the calculus/measure declarations in the inventory.
No exact theorem/page in the three requested books was verified for those particular signatures;
their related book sources and derivation are stated below rather than supplying invented pages.

## Deliverable groups, smallest useful first

All chapter names below are actual entries of `book/structure.toml`. Each group has two to six
results. The two definition reviews precede the groups that use them. Pending generic duality
results remain tasks of the existing convex plan; the groups here do not duplicate that chain.

| Group | Results | Chapter | Dependencies and useful output |
|---|---:|---|---|
| G1: affine constraints | 2 | `AnalysisBase/Convex` | Existing definition and elementary scaling; yields the exact finite/`⊤` terminal-constraint formula. |
| G2: conjugate power estimates | 4 | `AnalysisBase/Convex` | Young, dual norm, and conjugate comparison; useful independently of FR. |
| G3: coupling primitive | 4 | `AnalysisBase/Convex` | G2 and interval integration; establishes the half-line cost with its endpoint and parameter dependence. |
| G4: optimizers | 3 | `AnalysisBase/Convex` | G2–G3 and generic subgradient/Fenchel tools; provides inverse gradients and strictness in the correct domains. |
| G5: perspectives | 4 | `AnalysisBase/Convex` | Reviewed perspective definition; G2/G4 establish the assumptions for `L=H*∘neg`. |
| G6: integral interface | 4 | `AnalysisBase/Convex` | Reviewed extended integral; two Bochner bridges and two thin `C(K)` integral results. |
| G7: signed continuous dual | 4 | `AnalysisBase/FunctionalAnalysis` | Positive RMK, Jordan decomposition, and vector integral; can run in parallel with G2–G6. |
| G8: conjugating the action | 4 | `AnalysisBase/Convex` | G3, G5–G7 and generic biconjugation; pointwise formula plus measure/integral interchange and singular exclusion. |
| G9: finite action and uniqueness | 2 | `AnalysisBase/Convex` | G2, G5–G6, Hölder; supplies exponents and strictness modulo a.e. equality. |
| G10: weak convex integrals | 2 | `AnalysisBase/Convex` | G6 and existing weak l.s.c. proof pattern; can run before G8 and is the reusable input to relaxation. |

No new `GeometricMeasure` theorem is needed merely to restate RN decomposition: that machinery
already exists in Mathlib. Future BV/normal-trace extensions belong in their own chapters and
remain outside this task. Concrete boundary/PDE adapters ultimately belong in
`Papers/GomesRicciardi2026` or the appropriate PDE chapter, not in these shared statements.

## Readable statements matched to the compiled names

All names below are in the scratch namespace `GRVariationalPlan`. The exact types, including
every binder and hypothesis, appear in the final listing.

### G1: affine constraints

- `affine_constraint_conjugate`: if `f(x)=ℓ(x)+c` on `x₀+S` and `+∞` elsewhere, then
  `f*(p)=(p−ℓ)(x₀)−c` when `p−ℓ` annihilates `S`, and `+∞` otherwise. No closedness of
  `S` is required for the formula. Source B2 plus B1; paper 1211–1254.
- `affine_constraint_proper_closed_convex`: for closed `S`, that function is proper, l.s.c.,
  and convex on its finite domain. Source B2 and elementary affine continuity; paper 1132–1146.

### G2: conjugate power estimates

- `conjugate_norm_rpow`: for `r>1`, the conjugate of `‖x‖^r/r` is `‖p‖^(r')/r'`,
  `r'=r/(r−1)`, on the continuous dual of any real normed space. No norm-attaining
  functional assumption is needed. Source B1; ingredient for paper 634–640.
- `conjugate_power_bounds`: uniform bounds `C⁻¹‖x‖^r−C ≤ H(z,x) ≤ C(‖x‖^r+1)` imply
  uniform two-sided `r'` growth for `H(z,·)*`. This comparison does not require convexity.
  Source B1, derived; paper 608–616, 633–636.
- `conjugate_halfLine_power_bounds`: if `F(z,0)=0` and `F` has two-sided `q` growth on
  `m≥0`, its extension by `+∞` to `m<0` has conjugate growth of order `(max s 0)^(q')`.
  Source B1 with the half-line supremum; paper 638–640, 649–659.
- `conjugate_halfLine_threshold`: if `F(0)=0` and `F(m)≥a m` for `m≥0`, the half-line
  conjugate is nondecreasing and equals zero for `s≤a`. Source B3/definition, derived;
  paper 649–659. This does not claim that the entire conjugate is strictly convex.

### G3: coupling primitive

- `coupling_primitive`: a continuous strictly increasing `f(z,·)` on `(0,∞)` with the
  paper's uniform `(q−1)` growth has an interval-integrable primitive on every `[0,m]`;
  the primitive is strictly convex on `[0,∞)` and has uniform two-sided `q` growth.
  Direct integration/comparison using B1; paper 445–449, 617–621, 637–640.
- `coupling_endpoint`: for each such coupling there is a finite right limit `a=f(0+)`;
  the primitive's right derivative at zero is `a`, and its derivative at positive `m`
  is `f(m)`. The arbitrary original value assigned to `f(0)` is immaterial to the integral.
  Monotone convergence at an endpoint and FTC, not an assertion of joint endpoint continuity;
  paper 650–655. No exact book statement verified.
- `continuous_coupling_primitive`: joint continuity for positive density and uniform growth
  imply joint continuity of the primitive for nonnegative density. Dominated integration
  gives the endpoint case; related source B9, not an exact book statement. Paper 637.
- `continuous_halfLine_conjugate`: a jointly continuous half-line cost with uniform coercive
  `q` growth has a finite jointly continuous conjugate. Uniform coercivity reduces local
  maximization to a compact interval; B1/B5 give the surrounding theory. Paper 637, 1184.

### G4: optimizers

- `continuous_conjugate`: a jointly continuous finite Euclidean family with a uniform
  superlinear lower bound has a finite jointly continuous conjugate. It need not be convex
  to obtain this maximum-value continuity. Derived compact-maximization bridge; B1/B5;
  paper 633, 1175–1184.
- `conjugate_optimizer`: for a differentiable strictly convex Euclidean `H` with superlinear
  lower growth, `H*` is strictly convex, and each dual point has a unique attained optimizer
  `x`; the derivatives are `DH(x)=p` and `DH*(p)=x`. Source B5; paper 588–599, 633.
- `halfLine_conjugate_optimizer`: for a strictly convex coercive `F` on `[0,∞)` with
  right/ordinary derivative `f`, the conjugate has a unique nonnegative optimizer and derivative
  equal to it. The optimizer is zero exactly for `s≤f(0)` and otherwise satisfies `f(m)=s`.
  The conjugate is strictly convex on `s>f(0)`. Derived from B3 and one-dimensional
  convexity; paper 633–659. G3 supplies the correct right-derivative interpretation.

### G5: perspectives

- `perspective_convex`: for finite convex `L`, the specified perspective is proper and
  convex on its finite domain, including vacuum. Source B4; paper 499–506, 1276.
- `perspective_lowerSemicontinuous`: l.s.c. `L` with superlinear lower growth makes this
  particular vacuum extension l.s.c. Source B4 with recession reduced by growth;
  paper 499–506, 1255–1260.
- `perspective_equality`: for strictly convex `L`, finite endpoints, and `0<t<1`, equality
  in convex interpolation holds exactly when `m₁ w₀ = m₀ w₁`. This includes a zero endpoint.
  Derived equality case of B4; paper 1275–1287.
- `perspective_add_strictConvex`: if also `F` is strictly convex on `[0,∞)`,
  `P_L(m,w)+F(m)` is strictly convex on the finite perspective domain. Different masses use
  `F`; equal positive masses and different fluxes use `L`; vacuum admits only zero flux.
  Derived from the preceding equality case, B4; paper 1276–1287.

### G6: integral interface

- `erealIntegral_coe_eq`: the proposed extended integral equals the coerced Bochner integral
  for integrable real functions. Existing positive/negative-part identity supplies the proof;
  this is a representation bridge, with no separate book theorem claimed.
- `erealIntegral_coe_lt_top_iff`: for measurable real functions bounded below by an integrable
  function, the extended integral is finite exactly when the real function is integrable.
  Elementary positive/negative-part bridge; related integration background B8/B9.
- `continuous_integral_continuousMap`: on compact `K`, a jointly measurable integrand,
  continuous in its finite-dimensional argument a.e., with an integrable bound on every
  bounded argument ball, is integrable along every continuous test; its integral depends
  continuously on that test in the uniform norm. Source B9, adapted; paper 1175, 1184.
- `convex_integral_continuousMap`: under the same domination and measurability conditions,
  a.e. convex fibres give a convex integral functional. Thin Mathlib corollary, B8/B9;
  paper 1176–1181. `ConvexOn.comp`, G2 monotonicity, and the pending generic conjugate-convexity
  theorem give the required convexity of `F*(-a+H(b))`.

### G7: signed continuous dual

- `signed_riesz_representation`: every continuous real linear functional on `C(K,ℝ)`,
  `K` compact metric Borel, is integration against a unique signed measure. Source B6;
  paper 1196–1211.
- `signed_riesz_norm`: its operator norm equals the total variation mass. Source B6 and
  Jordan decomposition; this is the norm identification, not just algebraic representation.
- `coordinate_riesz_representation`: a functional on `C(K,ℝⁿ)` is uniquely the sum of
  the integrals of its coordinates against `n` signed measures. Finite-coordinate assembly
  from B6; paper 1196–1211.
- `coordinate_signed_integral_exists`: every such tuple of signed measures defines a unique
  continuous functional by that formula. Together with the previous result, this gives both
  directions of the identification. It deliberately makes no incorrect coordinate-sum claim
  for the Euclidean vector total-variation norm.

### G8: conjugating the action

- `conjugate_hamiltonian_composition`: for proper l.s.c. convex `F` supported on `m≥0`,
  `F(0)=0`, finite `F*`, and finite convex `H` with finite `H*`, the conjugate of
  `g(a,b)=F*(-a+H(b))` at `(-m,-w)` is `F(m)+P_L(m,w)`, `L(v)=H*(-v)`.
  All finiteness conditions precede the use of `toReal`. B1/B3/B4, derived by the substitution
  `s=−a+H(b)` and biconjugation; paper 1255–1260. This includes `m<0`, zero mass and nonzero
  vacuum flux, not only the positive-density calculation.
- `conjugate_continuous_integral_of_absolutelyContinuous`: for a finite base measure on compact
  metric `K`, real Carathéodory `j`, integrable bounded-ball domination, and a.e. convex fibres,
  `J(u)=∫j(x,u(x))` satisfies `J*(ℓ)=∫j*(x,dν/dμ)` when all representing coordinate measures
  are absolutely continuous. The right-hand side is an extended integral and may be `+∞`.
  Source B7; paper 1255–1261.
- `finite_conjugate_excludes_singular_part`: under the same local domination and continuity
  hypotheses, finiteness of `J*(ℓ)` forces every representing coordinate's singular part to
  vanish. Convexity is unnecessary for this localization conclusion. Source B7; paper 1255–1261.
- `finite_integral_conjugate_iff`: in the convex setting, `J*(ℓ)<∞` iff all coordinates are
  absolutely continuous **and** the integral of the pointwise conjugate is finite. Source B7;
  corrected finite-action interpretation of paper 1262.

Here `j` need not be superlinear in all primal directions. In particular `F*(-a+H(b))` is
flat in one direction. The mechanism excluding singular dual measures is that the primal
integrand is finite with integrable domination on every bounded ball. Localized continuous
tests can then detect singular mass at arbitrarily large amplitudes. This includes boundary
mass when `μ` gives the boundary zero measure; deleting it in the definition of the dual would
evade the step that must be proved. The needed measurable-conjugate and continuous-approximation
arguments remain proof work in G8, not hypotheses that assume the conclusion.

### G9: finite action and uniqueness

- `finite_action_memLp`: on a finite measure space, measurable `F,L` with lower `q` and `ρ`
  power growth, `q,ρ>1`, give the following from finite action: `m≥0`, `w=0` on vacuum a.e.,
  `m∈L^q`, `w∈L^{qρ/(ρ+q−1)}`, and integrability of `‖w‖^ρ/m^(ρ−1)` on `{m>0}`.
  Set `ρ=r'` for the paper's `qr/(qr−q+1)`. Lower growth absorbs the negative linear density
  term, giving a constant lower bound; no initial `L¹` hypothesis is necessary in this shared
  statement. Derived from B1/B4/B10; paper 913–967, 1119.
- `action_strict_integral`: for measurable pointwise strictly convex `F,L`, a common integrable
  lower bound, two finite actions with pairs distinct modulo a.e. equality, and `0<t<1`,
  the interpolated action is strictly less than the interpolated values. This yields uniqueness
  on a convex feasible set. Derived from G5 and positivity of the strict-convexity defect;
  B4 plus ordinary integration; paper 1275–1287.

The paper's extra affine flux and boundary terms are handled separately. For feasible `L¹`
flux and bounded `Du_T` their integrals are finite, so subtracting them preserves action
finiteness. They cancel in the strict interpolation calculation. No boundary trace statement
is hidden in G9.

### G10: weak convex integrals

- `weak_lowerSemicontinuous_integral`: for jointly measurable `j(x,z)`, finite convex fibres
  a.e. and an integrable common lower bound, its extended integral is topologically l.s.c.
  on `WeakSpace ℝ (Lp E p μ)`, with finite-dimensional `E` and `1≤p≤∞`. Source B8,
  spatially dependent extension of the existing project theorem.
- `weighted_integral_le_liminf_of_weakly_tendsto`: if `θ≥0` is measurable, `j(x,z)≥b(x)`
  and `θb` is integrable, weak `Lp` convergence implies the weighted extended-integral liminf
  inequality. Source B8; paper 1944–1952 with `j(x,p)=H(x,p)`, `θ=φ`, and 1960–1962 with
  `j((t,x),s)=F*(t,x,s)`, `θ=1`. Real-integral formulations additionally use growth and G6
  to establish integrability. Topological weak l.s.c. is not replaced by a sequential predicate.

## Points for the owner before paper contracts are fixed

These are source observations, not formal refutation records or changes to existing challenges.

1. **Compact space/topology, 536 and 1196–1211.** `Q_T=[0,T]×Ω` has an open spatial factor.
   The unqualified `C(Q_T)` dual statement needs a topology and boundary convention. The proposed
   route uses `C([0,T]×closure Ω)` with the uniform norm and retains boundary-supported measures
   until singular exclusion. Continuity of `H,f` on interior `Ω` does not supply a continuous
   boundary extension; the a.e. dominated integral hypotheses avoid assuming one.
2. **The coupling at zero, 617 and 650–655.** Initially `f` is defined only for positive density.
   Interpreting `f(0)` as its finite right limit is justified by growth and monotonicity. Joint
   continuity of that extension is not asserted; joint continuity of the primitive is sufficient.
3. **Strictness of `F*`, 633, 637 versus 655.** For example, `f(m)=m`, `F(m)=m²/2` on
   `m≥0`, gives `F*(s)=(max s 0)²/2`, which is flat for `s≤0`. The active-half-line statement
   is the appropriate one. The claimed extension of Lemma `lem:strictHstar` to arbitrary convex
   domains (588–599) likewise needs boundary/essential-smoothness qualifications.
4. **Extension by `+∞`, 546–553.** Relative l.s.c. on an arbitrary convex domain does not make
   the extension closed. For example, zero on `(0,1)` extended by `+∞` is not l.s.c. at the
   endpoints and differs there from its biconjugate. The pointwise composition target explicitly
   assumes ambient l.s.c. of `F`; the actual primitive satisfies it at zero.
5. **Perspective strictness, 1276.** `P_L(2m,2w)=2P_L(m,w)` for positive `m`, so perspective
   alone is not strictly convex. Combined strictness uses `F`. Strict interpolation requires
   `0<s<1`, rather than the whole interval printed at 1275; distinctness is modulo a.e. equality.
6. **Test spaces, 1222–1233.** A `W¹,∞` witness need not be `C¹`, so membership of
   `u_T+kξ` in the declared `C¹` affine constraint is not automatic. For general Radon measures,
   weak derivatives do not even have canonical values on singular supports. First calculate
   the annihilator on the actual `C¹` subspace; after singular exclusion, establish the required
   density/extension bridge to the paper's weak formulation. That domain/PDE work is outside this
   toolkit and is not encoded as an unproved equivalence here.
7. **Finite action, 480 and 1262.** The feasible class `𝓜` is defined using nonnegative `L¹`
   densities/fluxes and the weak equation, without finite action. Membership alone does not
   imply both conjugates are finite. The displayed `L¹` branch at 1258 can still have value
   `+∞`; the precise criterion includes finite action, as in G8.
8. **Integrability of data, 607, 935 and 1184.** Continuity of `m₀` on open bounded `Ω` alone
   implies neither boundedness nor integrability. The affine functional needs at least the
   appropriate integral/bounded-linear-functional hypotheses. Also `Φ` is declared real-valued
   at 1160 although its indicator takes `+∞`. Neither issue should be hidden by Lean's total
   Bochner integral or an inappropriate codomain.
9. **Weak l.s.c., 1948–1962.** The object that is weakly l.s.c. is the integral functional.
   Spatial measurability, common lower bounds, nonnegative weights and integrability for real
   integrals must be established; pointwise continuity/convexity alone is not that theorem.

No source encountered contained an instruction to take action outside this delegated task.

## Compilation record and reproducible exact statements

The single listing below contains all proposed statements; there are no additional informal
targets counted as compiled. It imports the existing project specification and includes the two
proposed definitions once. All theorem proofs are intentional `sorry` placeholders.

The checkout had no project `.olean` for the specification. Its **unchanged source** was compiled
to a temporary import tree; neither `.lake/build` nor the shared Mathlib store was written.
To reproduce from this checkout, save the final Lean listing outside the repository and run:

```bash
mkdir -p /tmp/gr-variational-lib/AnalysisBase/Spec/Convex
lake env lean -o /tmp/gr-variational-lib/AnalysisBase/Spec/Convex/Basic.olean \
  lean/AnalysisBase/Spec/Convex/Basic.lean
lake env bash -c 'export LEAN_PATH="/tmp/gr-variational-lib:$LEAN_PATH"; lean -DautoImplicit=false -DrelaxedAutoImplicit=false /tmp/GRVariationalStatements.lean'
```

All **33 theorem statements and both definitions compiled together**, exit 0, with exactly 33
expected `sorry` warnings and no errors. The unchanged imported specification compiled without
`sorry`. SHA-256 of the exact final listing: `27d5799d73e1d41a3ef435d1912120448fdafc74ef69cb542e30b1a71a1f0bee`.

A separate scratch `#check` file verified all 31 Mathlib names in the coverage table plus the
positive/negative-part integration bridge, exit 0. The source-name check corrected `integral_rpow`
to its actual root namespace. The embedded Lean listing was compared byte for byte with the
compiled file; all 33 names have readable entries and the group counts sum to 33.

The compile checks elaboration
and available interfaces only. A separate agent reviewed the substantive signatures informally;
this was not an independent-model fidelity audit, and no approval/audit commands were run.

```lean
import Mathlib
import AnalysisBase.Spec.Convex.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Classical

namespace GRVariationalPlan
open AnalysisBase.Convex

open scoped Classical

noncomputable def erealIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂μ) : EReal)

theorem erealIntegral_coe_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Integrable f μ) :
    erealIntegral μ (fun x => (f x : EReal)) = (∫ x, f x ∂μ : ℝ) := by
  sorry

theorem erealIntegral_coe_lt_top_iff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f b : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hb : Integrable b μ) (hbound : ∀ᵐ x ∂μ, b x ≤ f x) :
    erealIntegral μ (fun x => (f x : EReal)) < ⊤ ↔ Integrable f μ := by
  sorry

theorem affine_constraint_conjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (x₀ : E)
    (ℓ p : StrongDual ℝ E) (c : ℝ) :
    AnalysisBase.Convex.conjugate
      (fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤) p =
      if ∀ v ∈ S, p v = ℓ v then (((p - ℓ) x₀ - c : ℝ) : EReal) else ⊤ := by
  sorry

theorem affine_constraint_proper_closed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    (x₀ : E) (ℓ : StrongDual ℝ E) (c : ℝ) :
    let f : E → EReal :=
      fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤
    AnalysisBase.Convex.IsProper f ∧ LowerSemicontinuous f ∧
      ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) := by
  sorry

theorem continuous_integral_continuousMap {K E : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure K)
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x) :
    (∀ u : C(K, E), Integrable (fun x => j x (u x)) μ) ∧
      Continuous (fun u : C(K, E) => ∫ x, j x (u x) ∂μ) := by
  sorry

theorem convex_integral_continuousMap {K E : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure K)
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hc : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x) :
    ConvexOn ℝ Set.univ (fun u : C(K, E) => ∫ x, j x (u x) ∂μ) := by
  sorry

theorem weak_lowerSemicontinuous_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : α → E → ℝ)
    (hj : Measurable (Function.uncurry j))
    (hc : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (j x))
    (b : α → ℝ) (hb : Integrable b μ) (hbound : ∀ᵐ x ∂μ, ∀ z, b x ≤ j x z) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp E p μ) =>
      erealIntegral μ (fun x =>
        (j x (((toWeakSpace ℝ (Lp E p μ)).symm u) x) : EReal))) := by
  sorry

theorem weighted_integral_le_liminf_of_weakly_tendsto {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : α → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hc : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (j x))
    (θ b : α → ℝ) (hθ : Measurable θ) (hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)
    (hb : Integrable (fun x => θ x * b x) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ z, b x ≤ j x z)
    (u : ℕ → Lp E p μ) (u₀ : Lp E p μ)
    (hweak : Tendsto (fun n => toWeakSpace ℝ (Lp E p μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p μ) u₀))) :
    erealIntegral μ (fun x => ((θ x * j x (u₀ x) : ℝ) : EReal)) ≤
      liminf (fun n => erealIntegral μ
        (fun x => ((θ x * j x (u n x) : ℝ) : EReal))) atTop := by
  sorry

open AnalysisBase.Convex

/-- Normalized power conjugacy on a real normed space. -/
theorem conjugate_norm_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : 1 < r) (p : StrongDual ℝ E) :
    conjugate (fun x : E => ((‖x‖ ^ r / r : ℝ) : EReal)) p =
      ((‖p‖ ^ (r / (r - 1)) / (r / (r - 1)) : ℝ) : EReal) := by
  sorry

/-- Uniform two-sided power growth transfers to the conjugate exponent. -/
theorem conjugate_power_bounds {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Z → E → ℝ) (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hbound : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x ∧
      H z x ≤ C * (‖x‖ ^ r + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z (p : StrongDual ℝ E),
      ((K⁻¹ * ‖p‖ ^ (r / (r - 1)) - K : ℝ) : EReal) ≤
        conjugate (fun x => (H z x : EReal)) p ∧
      conjugate (fun x => (H z x : EReal)) p ≤
        ((K * (‖p‖ ^ (r / (r - 1)) + 1) : ℝ) : EReal) := by
  sorry

/-- Growth and strict convexity of the coupling primitive, with no value at zero assumed. -/
theorem coupling_primitive {Z : Type*} (f : Z → ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C)
    (hcont : ∀ z, ContinuousOn (f z) (Ioi 0))
    (hmono : ∀ z, StrictMonoOn (f z) (Ioi 0))
    (hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧
      f z m ≤ C * (m ^ (q - 1) + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z,
      StrictConvexOn ℝ (Ici 0) (fun m => ∫ s in (0 : ℝ)..m, f z s) ∧
      ∀ m, 0 ≤ m →
        IntervalIntegrable (f z) volume 0 m ∧
        K⁻¹ * m ^ q - K ≤ ∫ s in (0 : ℝ)..m, f z s ∧
        (∫ s in (0 : ℝ)..m, f z s) ≤ K * (m ^ q + 1) := by
  sorry

/-- Positive-part growth is the correct global estimate for a half-line conjugate. -/
theorem conjugate_halfLine_power_bounds {Z : Type*} (F : Z → ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hzero : ∀ z, F z 0 = 0)
    (hbound : ∀ z m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m ∧
      F z m ≤ C * (m ^ q + 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z s,
      ((K⁻¹ * (max s 0) ^ (q / (q - 1)) - K : ℝ) : EReal) ≤
        conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) ∧
      conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) ≤
        ((K * ((max s 0) ^ (q / (q - 1)) + 1) : ℝ) : EReal) := by
  sorry

/-- The half-line conjugate is monotone and vanishes below a supporting slope at zero. -/
theorem conjugate_halfLine_threshold (F : ℝ → ℝ) (a : ℝ) (hzero : F 0 = 0)
    (hsupport : ∀ m, 0 ≤ m → a * m ≤ F m) :
    Monotone (fun s : ℝ => conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ)) ∧
    ∀ s, s ≤ a →
      conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ) = 0 := by
  sorry

/-- Uniform coercivity gives joint continuity of the finite-dimensional conjugate. -/
theorem continuous_conjugate {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    (H : Z → EuclideanSpace ℝ (Fin d) → ℝ) (r C : ℝ)
    (hr : 1 < r) (hC : 0 < C) (hcont : Continuous (fun z : Z × EuclideanSpace ℝ (Fin d) =>
      H z.1 z.2))
    (hlower : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x) :
    (∀ z p, conjugate (fun x => (H z x : EReal)) (innerSL ℝ p) ≠ ⊤) ∧
    Continuous (fun z : Z × EuclideanSpace ℝ (Fin d) =>
      (conjugate (fun x => (H z.1 x : EReal)) (innerSL ℝ z.2)).toReal) := by
  sorry

/-- A differentiable strictly convex coercive Hamiltonian has a differentiable strict conjugate. -/
theorem conjugate_optimizer {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hstrict : StrictConvexOn ℝ univ H) (hdiff : Differentiable ℝ H)
    (hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ H x) :
    StrictConvexOn ℝ univ (fun p =>
      (conjugate (fun x => (H x : EReal)) (innerSL ℝ p)).toReal) ∧
    ∀ p, ∃! x, conjugate (fun y => (H y : EReal)) (innerSL ℝ p) =
      ((inner ℝ p x - H x : ℝ) : EReal) ∧
      HasFDerivAt H (innerSL ℝ p) x ∧
      HasFDerivAt (fun q =>
        (conjugate (fun y => (H y : EReal)) (innerSL ℝ q)).toReal)
        (innerSL ℝ x) p := by
  sorry

/-- The integral primitive is jointly continuous despite a possible jump in f at m=0. -/
theorem continuous_coupling_primitive {Z : Type*} [TopologicalSpace Z]
    (f : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn (fun z : Z × ℝ => f z.1 z.2) (univ ×ˢ Ioi 0))
    (hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧
      f z m ≤ C * (m ^ (q - 1) + 1)) :
    ContinuousOn (fun z : Z × ℝ => ∫ s in (0 : ℝ)..z.2, f z.1 s)
      (univ ×ˢ Ici 0) := by
  sorry

/-- The half-line conjugate is finite and jointly continuous under uniform coercivity. -/
theorem continuous_halfLine_conjugate {Z : Type*} [TopologicalSpace Z]
    (F : Z → ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn (fun z : Z × ℝ => F z.1 z.2) (univ ×ˢ Ici 0))
    (hlower : ∀ z m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F z m) :
    (∀ z (s : ℝ), conjugate (fun m => if 0 ≤ m then (F z m : EReal) else ⊤)
      (s • ContinuousLinearMap.id ℝ ℝ) ≠ ⊤) ∧
    Continuous (fun z : Z × ℝ =>
      (conjugate (fun m => if 0 ≤ m then (F z.1 m : EReal) else ⊤)
        (z.2 • ContinuousLinearMap.id ℝ ℝ)).toReal) := by
  sorry

/-- A monotone coupling has a finite right limit at zero, giving the primitive's boundary slope. -/
theorem coupling_endpoint (f : ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
    (hcont : ContinuousOn f (Ioi 0)) (hmono : MonotoneOn f (Ioi 0))
    (hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧
      f m ≤ C * (m ^ (q - 1) + 1)) :
    ∃ a : ℝ, Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds a) ∧
      ∀ m, 0 ≤ m →
        HasDerivWithinAt (fun n => ∫ s in (0 : ℝ)..n, f s)
          (if m = 0 then a else f m) (Ici 0) m := by
  sorry

/-- On the active half-line the conjugate is strictly convex; its derivative is the optimizer. -/
theorem halfLine_conjugate_optimizer (F f : ℝ → ℝ) (q C : ℝ)
    (hq : 1 < q) (hC : 0 < C) (hstrict : StrictConvexOn ℝ (Ici 0) F)
    (hderiv : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (hlower : ∀ m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F m) :
    StrictConvexOn ℝ (Ioi (f 0)) (fun s =>
      (conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ)).toReal) ∧
    ∀ s, ∃! m, 0 ≤ m ∧
      conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
        (s • ContinuousLinearMap.id ℝ ℝ) = ((s * m - F m : ℝ) : EReal) ∧
      HasDerivAt (fun t =>
        (conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
          (t • ContinuousLinearMap.id ℝ ℝ)).toReal) m s ∧
      (m = 0 ↔ s ≤ f 0) ∧ (0 < m → f m = s) := by
  sorry

/-- Proposed definition: perspective of a finite Lagrangian, with the paper’s vacuum convention. -/
noncomputable def perspective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (z : ℝ × E) : EReal := by
  classical
  exact if 0 < z.1 then ((z.1 * L (z.1⁻¹ • z.2) : ℝ) : EReal)
  else if z = 0 then 0 else ⊤

/-- Convexity includes the vacuum point. -/
theorem perspective_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (hL : ConvexOn ℝ univ L) :
    IsProper (perspective L) ∧
    ConvexOn ℝ {z | perspective L z < ⊤} (fun z => (perspective L z).toReal) := by
  sorry

/-- Superlinear growth makes the vacuum convention lower semicontinuous. -/
theorem perspective_lowerSemicontinuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E → ℝ) (hL : LowerSemicontinuous L)
    (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
    (hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ L x) :
    LowerSemicontinuous (perspective L) := by
  sorry

/-- Equality holds precisely along rays, including a vacuum endpoint. -/
theorem perspective_equality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (hL : StrictConvexOn ℝ univ L)
    (z₀ z₁ : ℝ × E) (h₀ : perspective L z₀ < ⊤) (h₁ : perspective L z₁ < ⊤)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (perspective L ((1 - t) • z₀ + t • z₁)).toReal =
      (1 - t) * (perspective L z₀).toReal + t * (perspective L z₁).toReal ↔
    z₁.1 • z₀.2 = z₀.1 • z₁.2 := by
  sorry

/-- Adding a strictly convex density cost removes the ray degeneracy. -/
theorem perspective_add_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E → ℝ) (F : ℝ → ℝ)
    (hL : StrictConvexOn ℝ univ L) (hF : StrictConvexOn ℝ (Ici 0) F) :
    StrictConvexOn ℝ {z | perspective L z < ⊤}
      (fun z => (perspective L z).toReal + F z.1) := by
  sorry

theorem signed_riesz_representation {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ)) :
    ∃! ν : SignedMeasure K, ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν := by
  sorry

theorem signed_riesz_norm {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ℓ : StrongDual ℝ C(K, ℝ))
    (ν : SignedMeasure K) (hν : ∀ u : C(K, ℝ), ℓ u = ∫ᵛ x, u x ∂•ν) :
    ‖ℓ‖ = ν.totalVariation.real univ := by
  sorry

theorem coordinate_riesz_representation {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (n : ℕ)
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n))) :
    ∃! ν : Fin n → SignedMeasure K,
      ∀ u : C(K, EuclideanSpace ℝ (Fin n)),
        ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i) := by
  sorry

theorem conjugate_continuous_integral_of_absolutelyContinuous {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (n : ℕ) (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjmeas : ∀ z, AEStronglyMeasurable (fun x => j x z) μ)
    (hjcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hjdom : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → |j x z| ≤ b x)
    (hjconv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (j x))
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n)))
    (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)),
      ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i))
    (habs : ∀ i, (ν i).totalVariation ≪ μ) :
    AnalysisBase.Convex.conjugate
        (fun u : C(K, EuclideanSpace ℝ (Fin n)) => (∫ x, j x (u x) ∂μ : ℝ)) ℓ =
      erealIntegral μ (fun x => AnalysisBase.Convex.conjugate
          (fun z => (j x z : EReal))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x))))
      := by
  sorry

theorem finite_conjugate_excludes_singular_part {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjmeas : ∀ z, AEStronglyMeasurable (fun x => j x z) μ)
    (hjcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hjdom : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → |j x z| ≤ b x)
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n)))
    (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)),
      ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i))
    (hfinite : AnalysisBase.Convex.conjugate
      (fun u : C(K, EuclideanSpace ℝ (Fin n)) => (∫ x, j x (u x) ∂μ : ℝ)) ℓ < ⊤) :
    ∀ i, (ν i).singularPart μ = 0 := by
  sorry



theorem conjugate_hamiltonian_composition (n : ℕ)
    (F : ℝ → EReal) (hproper : AnalysisBase.Convex.IsProper F)
    (hFconv : ConvexOn ℝ {m | F m < ⊤} (fun m => (F m).toReal))
    (hFlsc : LowerSemicontinuous F) (hFneg : ∀ m < 0, F m = ⊤)
    (hFzero : F 0 = 0)
    (hFstar : ∀ s : ℝ, AnalysisBase.Convex.conjugate F
      (s • ContinuousLinearMap.id ℝ ℝ) < ⊤)
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (hHconv : ConvexOn ℝ univ H)
    (hHstar : ∀ p : StrongDual ℝ (EuclideanSpace ℝ (Fin n)),
      AnalysisBase.Convex.conjugate (fun z => (H z : EReal)) p < ⊤)
    (m : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    AnalysisBase.Convex.conjugate
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        AnalysisBase.Convex.conjugate F
          ((-z.1 + H z.2) • ContinuousLinearMap.id ℝ ℝ))
      (((-m) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-w)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))) =
      F m + perspective
        (fun q => (AnalysisBase.Convex.conjugate (fun z => (H z : EReal))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-q))).toReal)
        (m, w) := by
  sorry

theorem finite_integral_conjugate_iff {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (n : ℕ) (μ : Measure K) [IsFiniteMeasure μ]
    (j : K → EuclideanSpace ℝ (Fin n) → ℝ)
    (hjmeas : ∀ z, AEStronglyMeasurable (fun x => j x z) μ)
    (hjcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hjdom : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → |j x z| ≤ b x)
    (hjconv : ∀ᵐ x ∂μ, ConvexOn ℝ univ (j x))
    (ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n)))
    (ν : Fin n → SignedMeasure K)
    (hν : ∀ u : C(K, EuclideanSpace ℝ (Fin n)),
      ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i)) :
    AnalysisBase.Convex.conjugate
        (fun u : C(K, EuclideanSpace ℝ (Fin n)) => (∫ x, j x (u x) ∂μ : ℝ)) ℓ < ⊤ ↔
      (∀ i, (ν i).totalVariation ≪ μ) ∧
        erealIntegral μ (fun x => AnalysisBase.Convex.conjugate
          (fun z => (j x z : EReal))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x)))) < ⊤ := by
  sorry



theorem coordinate_signed_integral_exists {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (n : ℕ) (ν : Fin n → SignedMeasure K) :
    ∃! ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n)),
      ∀ u : C(K, EuclideanSpace ℝ (Fin n)),
        ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i) := by
  sorry

theorem finite_action_memLp {α : Type*} [MeasurableSpace α] (d : ℕ)
    (μ : Measure α) [IsFiniteMeasure μ]
    (F : α → ℝ → ℝ) (L : α → EuclideanSpace ℝ (Fin d) → ℝ)
    (hFmeas : Measurable (Function.uncurry F))
    (hLmeas : Measurable (Function.uncurry L))
    (q ρ C : ℝ) (hq : 1 < q) (hρ : 1 < ρ) (hC : 0 < C)
    (hF : ∀ᵐ x ∂μ, ∀ s, 0 ≤ s → C⁻¹ * s ^ q - C ≤ F x s)
    (hL : ∀ᵐ x ∂μ, ∀ v, C⁻¹ * ‖v‖ ^ ρ - C ≤ L x v)
    (m : α → ℝ) (w : α → EuclideanSpace ℝ (Fin d))
    (hm : AEStronglyMeasurable m μ) (hw : AEStronglyMeasurable w μ)
    (hfinite : erealIntegral μ (fun x =>
      (F x (m x) : EReal) + perspective (L x) (m x, w x)) < ⊤) :
    (∀ᵐ x ∂μ, 0 ≤ m x ∧ (m x = 0 → w x = 0)) ∧
    MemLp m (ENNReal.ofReal q) μ ∧
    MemLp w (ENNReal.ofReal (q * ρ / (ρ + q - 1))) μ ∧
    Integrable (fun x =>
      if 0 < m x then ‖w x‖ ^ ρ / (m x) ^ (ρ - 1) else 0) μ := by
  sorry

/-- Strict action convexity is strict after integration for distinct almost-everywhere pairs. -/
theorem action_strict_integral {α : Type*} [MeasurableSpace α] (d : ℕ)
    (μ : Measure α)
    (F : α → ℝ → ℝ) (L : α → EuclideanSpace ℝ (Fin d) → ℝ)
    (hFmeas : Measurable (Function.uncurry F))
    (hLmeas : Measurable (Function.uncurry L))
    (hF : ∀ᵐ x ∂μ, StrictConvexOn ℝ (Ici 0) (F x))
    (hL : ∀ᵐ x ∂μ, StrictConvexOn ℝ univ (L x))
    (b : α → ℝ) (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      (b x : EReal) ≤ (F x z.1 : EReal) + perspective (L x) z)
    (m₀ m₁ : α → ℝ) (w₀ w₁ : α → EuclideanSpace ℝ (Fin d))
    (hm₀ : AEStronglyMeasurable m₀ μ) (hm₁ : AEStronglyMeasurable m₁ μ)
    (hw₀ : AEStronglyMeasurable w₀ μ) (hw₁ : AEStronglyMeasurable w₁ μ)
    (hfinite₀ : erealIntegral μ (fun x =>
      (F x (m₀ x) : EReal) + perspective (L x) (m₀ x, w₀ x)) < ⊤)
    (hfinite₁ : erealIntegral μ (fun x =>
      (F x (m₁ x) : EReal) + perspective (L x) (m₁ x, w₁ x)) < ⊤)
    (hne : ¬ ∀ᵐ x ∂μ, m₀ x = m₁ x ∧ w₀ x = w₁ x)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    erealIntegral μ (fun x =>
      (F x ((1 - t) * m₀ x + t * m₁ x) : EReal) +
      perspective (L x) ((1 - t) * m₀ x + t * m₁ x,
        (1 - t) • w₀ x + t • w₁ x)) <
    (((1 - t) * (erealIntegral μ (fun x =>
        (F x (m₀ x) : EReal) + perspective (L x) (m₀ x, w₀ x))).toReal +
      t * (erealIntegral μ (fun x =>
        (F x (m₁ x) : EReal) + perspective (L x) (m₁ x, w₁ x))).toReal : ℝ) :
      EReal) := by
  sorry

end GRVariationalPlan
```
