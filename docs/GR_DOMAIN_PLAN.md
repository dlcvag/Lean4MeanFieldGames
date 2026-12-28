# Box-Domain Interface Plan for Gomes–Ricciardi (`GR-DOMAIN-PLAN`)

Date: 5 November 2026. Agent: Antigravity. Branch: `work/GR-DOMAIN-PLAN`.
Lean `v4.35.0`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

This document is a specification and infrastructure plan for the nonperiodic rectangular-domain
interface needed by Diogo Gomes and Michele Ricciardi, *First-Order Mean Field Games in Bounded
Domains with Neumann Conditions* (`literature/papers/GomesRicciardi2026/final_version.tex`),
corresponding to Item 3 of *"Order of work for reusable infrastructure"* and the section
*"Rectangular adaptation nodes"* in `paper_registry/analysis/GomesRicciardi2026-graph.md`.

All 28 proposed Lean 4 theorem statements and their supporting definitions in Section 3 were
compiled with `sorry` against the pinned Mathlib in a standalone scratch file outside the
repository (`~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/GRDomainPlanScratch.lean`)
via `lake env lean`. No production, challenge, vault, or book files were altered.

---

## 1. Domain Results Used on Rectangles in Gomes–Ricciardi, Confirmed Existing Coverage, and Gaps

### 1.1 Exact Mathlib Coverage for Boxes and the Divergence Theorem

Searches of `.lake/packages/mathlib/Mathlib/Analysis/BoxIntegral/` and
`.lake/packages/mathlib/Mathlib/MeasureTheory/` confirm the following exact declarations:

1. **Box structure and sets (`Mathlib/Analysis/BoxIntegral/Box/Basic.lean`):**
   - `BoxIntegral.Box ι` (line 76): bundles `lower upper : ι → ℝ` and
     `lower_lt_upper : ∀ i, lower i < upper i`.
   - Coercion `(I : Set (ι → ℝ))` (line 103): half-open product
     `pi univ fun i => Ioc (I.lower i) (I.upper i)` (`Box.coe_eq_pi`, line 119).
   - `BoxIntegral.Box.Icc I : Set (ι → ℝ)` (line 184): closed box `Icc I.lower I.upper`
     (`Box.Icc_eq_pi`, line 200; `Box.isCompact_Icc`, line 197; `Box.isBounded_Icc`, line 215).
   - `BoxIntegral.Box.Ioo I : Set (ι → ℝ)` (line 397): open box
     `pi univ fun i => Ioo (I.lower i) (I.upper i)`.
   - `BoxIntegral.Box.face (I : Box (Fin (n + 1))) (i : Fin (n + 1)) : Box (Fin n)` (line 357):
     the $(i)$-th codimension-$1$ face box with corners `I.lower ∘ Fin.succAbove i` and
     `I.upper ∘ Fin.succAbove i`.
   - Face embeddings `Fin.insertNth i (I.upper i)` (front/upper face $x_i = b_i$) and
     `Fin.insertNth i (I.lower i)` (back/lower face $x_i = a_i$), with
     `Box.mapsTo_insertNth_face_Icc` (line 372) and `Box.continuousOn_face_Icc` (line 385).
   - Interior exhaustion by closed subboxes: `Box.exists_seq_mono_tendsto` (line 424) and
     `Box.iUnion_Ioo_of_tendsto` (line 408).
2. **Box measures and null-boundary equivalences (`Mathlib/Analysis/BoxIntegral/Partition/Measure.lean`):**
   - Measurability: `Box.measurableSet_coe` (line 56), `Box.measurableSet_Icc` (line 60),
     `Box.measurableSet_Ioo` (line 63).
   - Finiteness: `Box.measure_Icc_lt_top` (line 46), `Box.measure_coe_lt_top` (line 49).
   - Null-boundary equivalence: `Box.coe_ae_eq_Icc` (line 70) and `Box.Ioo_ae_eq_Icc` (line 74),
     wrapping `MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc` and `univ_pi_Ioo_ae_eq_Icc`.
   - Volume formulas: `Box.volume_apply'` (line 123, `((volume : Measure (ι → ℝ)) I).toReal = ∏ i, (I.upper i - I.lower i)`)
     and `Box.volume_face_mul` (line 127).
3. **Bochner divergence theorem on boxes (`Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean`):**
   - `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` (line 267): for
     `a b : Fin (n + 1) → ℝ` with `hle : a ≤ b`, a vector field
     `f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → E)` into a normed space `E`, derivative family
     `f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → E)`, and countable
     exception set `s : Set (Fin (n + 1) → ℝ)`, if
     - `Hc : ContinuousOn f (Icc a b)`,
     - `Hd : ∀ x ∈ (Set.pi univ fun i => Ioo (a i) (b i)) \ s, HasFDerivAt f (f' x) x`, and
     - `Hi : IntegrableOn (fun x => ∑ i, f' x (Pi.single i 1) i) (Icc a b)`,
     then
     \[
       \int_{x \in \operatorname{Icc} a b} \sum_{i : \operatorname{Fin}(n+1)} f'(x)(e_i)_i
       = \sum_{i : \operatorname{Fin}(n+1)}
         \left(\int_{y \in \operatorname{face}(i)} f(\operatorname{frontFace}_i(y))_i
             - \int_{y \in \operatorname{face}(i)} f(\operatorname{backFace}_i(y))_i\right),
     \]
     where `face i = Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)`,
     `frontFace i = Fin.insertNth i (b i)`, and `backFace i = Fin.insertNth i (a i)`.
   - `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` (line 297): componentwise
     variant for `f : Fin (n + 1) → (Fin (n + 1) → ℝ) → E`.
   - `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv` (line 314):
     transport along an order-preserving, volume-preserving continuous linear equivalence
     `eL : F ≃L[ℝ] (Fin (n + 1) → ℝ)`.
   - `MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le` (line 374) and
     `MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le` (line 428):
     $1$D interval and $2$D rectangle specializations.
4. **What Mathlib's box divergence theorem does *not* directly provide:**
   - It is stated on the sup-norm coordinate space `Fin (n + 1) → ℝ` rather than
     `EuclideanSpace ℝ (Fin d)` or the space-time product `ℝ × EuclideanSpace ℝ (Fin d)`.
   - It expresses the boundary term as a raw sum of $(n)$-dimensional integrals over
     `Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)` rather than an integral
     $\int_{\partial\Omega} \langle w, \nu\rangle\,d\sigma$ against a single boundary measure
     $\sigma$ and outward normal vector field $\nu$ on the ambient space.
   - It states the divergence of a single field rather than the product-rule first Green identity
     $\int_\Omega (\phi\operatorname{div} w + \langle w, \nabla\phi\rangle) = \int_{\partial\Omega} \phi\langle w, \nu\rangle\,d\sigma$
     or the subcylinder space-time Green formula on $(s, t) \times \Omega$.
   - It requires classical interior differentiability (off a countable set) and continuity up to
     $\overline\Omega$, so weak Sobolev/BV and normal-trace versions must be built on top of it.

### 1.2 Confirmed Project Coverage (`lean/`)

- `lean/AnalysisBase/Domains/TorusModel.lean`: `partialDeriv` (line 142), `toLp_cell_measurePreserving`
  (line 184), `euclideanCell_eLpNorm` (line 189), and the `MeasurableEquiv.piFinSuccAbove`
  coordinate-Fubini pattern (`integral_pi_partialDeriv_eq_zero`, lines 323–375).
- `lean/AnalysisBase/Sobolev/Torus.lean`: closed weak-gradient graph `weakGradientGraph` / `W1p`,
  completeness, reflexivity (`reflexive`), and weak-limit preservation (`hasWeakDeriv_of_weak_limit`).
- `lean/AnalysisBase/Sobolev/Cylinder.lean`, `CylinderGreen.lean`, `CylinderRepresentative.lean`,
  `CylinderTraceTheorem.lean`: space-time cylinder product measure, separated test functions,
  weak time/space derivative uniqueness (`HasWeakTimeDeriv.unique`, `HasWeakSpaceDeriv.unique`),
  canonical time representative (`canonicalRep`), bounded linear time-slice traces (`sliceTrace`),
  and temporal Green identities (`sobolev_time_green`) on `(0, T) × 𝕋^d`.

### 1.3 Complete Table of Domain Results Used on Rectangles in Gomes–Ricciardi

| # | Domain result used in Gomes–Ricciardi | Paper lines (`final_version.tex`) & graph nodes | Confirmed in Mathlib / `lean/` | Missing for rectangular domains |
|---|---|---|---|---|
| 1 | Open box $\Omega = \prod_{i=1}^N (a_i, b_i)$, closure $\overline\Omega$, cylinder $Q_T = (0, T) \times \Omega$, subcylinders $Q_t$, restricted volume, and $\Omega =^{\text{a.e.}} \overline\Omega$ | 376–378 (`problem_mfg`), 535–538 (`standing:domain`), 2339–2342 (`hprect`, `item10`) | `BoxIntegral.Box`, `Box.Ioo`, `Box.Icc`, `Box.Ioo_ae_eq_Icc`, `Box.volume_apply'`, `PiLp.volume_preserving_toLp` | Euclidean wrappers `boxOpen`, `boxClosed`, `boxMeasure`, `boxCylinderMeasure`, volume/finiteness/separability instances |
| 2 | Closed-domain continuous data $m_0 \in C(\overline\Omega)$, $u_T \in C^1(\overline\Omega)$, $v \in C^1(\overline Q_T)$ embed into $L^\infty$ and $L^1$ on the open domain/cylinder | 379, 467 (`eq:Iset`), 607–609 (`item1`), 928–935 (`prop_regM`), 1142–1153 (`dualityA`, `gap:data-spaces`) | `IsCompact.bddAbove_image`, `Box.isCompact_Icc`, `memLp_top_of_bound`, `continuous_comp_cylinderSection_memLp_top` (`Cylinder.lean:98`) | `continuousOn_boxClosed_memLp_top` and `continuousOn_boxCylinderClosed_memLp_top` on `boxMeasure I` and `boxCylinderMeasure I T` |
| 3 | Box and cylinder are bounded convex Lipschitz domains | 377 (`problem_mfg`), 536 (`standing:domain`), 1935–1942 (`gap:BV-compactness`), 2250–2258 (`gap:Simon`), 2420 (`GR-BOX-GEOMETRY`) | `Box.isBounded_Icc`, `convex_Ioo`, `convex_pi` | `LipschitzBoundary` predicate (`BV_PLAN.md`) and proof `isOpen_isBounded_convex_lipschitzBoundary_boxOpen` for `boxOpen I` and `cylinderBox I hst` |
| 4 | Surface measure $\sigma_{\partial\Omega}$ on $\partial\Omega$, lateral measure on $(0, T) \times \partial\Omega$, outward unit normal $\nu = \pm e_i$ on faces, finite boundary area, and Hausdorff identification | 377–379, 387 (`mfg`), 471 (`var1`), 491 (`either`), 497 (`def:M`), 746 (`item8`), 909 (`stimamL1`), 934 (`prop_regM`), 1880 (`boundary`) | `Box.face`, `Fin.insertNth`, `Box.volume_face_mul`, `Measure.hausdorffMeasure` (`μH[n]`) | `boxFaceMeasure`, `boxSurfaceMeasure`, `boxLateralMeasure`, `boxNormal`, disjoint open-face support, finite mass formula, face-integral bridge, Hausdorff bridge |
| 5 | Classical divergence theorem and spatial/space-time Green identities on boxes $\Omega$ and subcylinders $Q_t = (0, t) \times \Omega$ and $(t, T) \times \Omega$, plus total-mass balance | 481–492 (`eq:fp`, `either`), 790–795 (`solitem1`), 827 (`u:classical-weak`), 866–888 (`pro_1promfg`), 906–910 (`stimamL1`), 980–1006 (`generalformula`), 1083–1090 (`remark35`), 1310 (`eq:distribution`), 1542–1563 (`est_L3`, `est_L4`) | `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` (`DivergenceTheorem.lean:267`), `sobolev_time_green` (`CylinderTraceTheorem.lean:501`) | Euclidean `box_integral_partialDeriv`, `box_integral_divergence`, `box_green_first_identity`, `boxCylinder_green_subcylinder`, and `boxCylinder_mass_balance_c1` |
| 6 | Weak spatial derivatives on boxes/cylinders, $L^1(\partial\Omega) \leftarrow W^{1,1}(\Omega)$ boundary trace inequality, and weak continuity of the $j$-weighted lateral functional on $L^s(0, T; W^{1,s}(\Omega))$ | 1776–1784 (`eq:convJ`, `R.eq:convJ`, `gap:sobolev-trace`), 1880–1910 (`boundary`, `R.boundary`), 1979–1993 (`u:lateral-weak`, `R.u:lateral-weak`, `gap:bochner-sobolev`) | `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `AnalysisBase.Sobolev.Torus` closed-graph pattern | `HasBoxWeakDeriv`, `HasBoxWeakDeriv.unique`, `box_face_trace_l1_smooth`, `box_surface_trace_l1_smooth`, `boxLateralTrace_l1_smooth`, `exists_boxLateralTrace_clm` |
| 7 | $3^N$ rectangular reflection cells $\Omega_{\mathbf{j}}$ on $U = \prod_i (2a_i - b_i, 2b_i - a_i)$, $|\det D\Phi_{\mathbf{j}}| = 1$, global $1$-Lipschitz folding map, preservation of weak derivatives and spatial Hölder modulus `item6.5`, and momentum-evenness decomposition | 2339–2421 (`sec9`, `hprect`, `item10`, `item11`, `lem:regularization2`, `thm:mainalt`, `u:rect-extension`, `gap:rectangular`, `gap:extension-modulus`, `R.*`) | `Measure.map`, affine linear equivalences, `LipschitzWith` | `expandedBox`, `boxCellMap`, `boxFold`, `boxCellMap_measurePreserving`, `pairwiseDisjoint_boxCellOpen_and_ae_cover`, `lipschitzWith_one_boxFold`, `reflectedHamiltonian_spatial_holder`, `hasBoxWeakDeriv_comp_boxFold`, `integral_expandedBox_comp_boxFold_of_even` |

---

## 2. Proposed Box and Boundary Measure Model vs. Alternatives

### 2.1 Proposed Model: Euclidean Carrier + `BoxIntegral.Box` + Face-Product Pushforward Surface Measure

1. **Spatial and cylinder carriers:**
   - Spatial points live in `EuclideanSpace ℝ (Fin d)` and space-time points live in
     `ℝ × EuclideanSpace ℝ (Fin d)`, matching `AnalysisBase.Domains.TorusModel`,
     `AnalysisBase.Sobolev.Cylinder`, and `docs/BV_PLAN.md`.
   - Nondegenerate boxes reuse Mathlib's `BoxIntegral.Box (Fin d)` (`lower upper : Fin d → ℝ` with
     `lower_lt_upper : ∀ i, lower i < upper i`), avoiding any duplicate box structure.
   - Bulk and cylinder measures are restricted measures on the ambient types:
     `boxMeasure I = volume.restrict (boxOpen I)` and
     `boxCylinderMeasure I T = (volume.restrict (Ioo 0 T)).prod (boxMeasure I)`.
     All $L^p$ spaces use native `MeasureTheory.Lp` and `MeasureTheory.MemLp`.
2. **Face and surface measures:**
   - For each coordinate `i : Fin d` and side `b : Bool` (`true` for the upper face
     $x_i = I.\text{upper } i$, `false` for the lower face $x_i = I.\text{lower } i$),
     `boxFaceMeasure I i b : Measure (EuclideanSpace ℝ (Fin d))` is the pushforward under
     `WithLp.toLp 2` of the product measure
     \[
       \bigotimes_{j : \operatorname{Fin} d}
       \begin{cases}
         \delta_{\operatorname{boxFaceCoord} I\,i\,b} & \text{if } j = i, \\
         \operatorname{volume}\llcorner(I.\text{lower } j, I.\text{upper } j) & \text{if } j \ne i.
       \end{cases}
     \]
   - `boxSurfaceMeasure I : Measure (EuclideanSpace ℝ (Fin d))` is the finite sum
     $\sum_{i : \operatorname{Fin} d} (\operatorname{boxFaceMeasure} I\,i\,\text{true} + \operatorname{boxFaceMeasure} I\,i\,\text{false})$,
     and `boxLateralMeasure I T = (volume.restrict (Ioo 0 T)).prod (boxSurfaceMeasure I)`.
   - The outward unit normal `boxNormal I : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`
     is defined via indicator functions on the $2d$ pairwise disjoint open faces
     `boxFaceOpen I i b` as $+e_i$ on `boxFaceOpen I i true`, $-e_i$ on `boxFaceOpen I i false`,
     and $0$ on the $(d - 2)$-dimensional ridge/corner skeleton and off $\partial\Omega$.
3. **Why this model works uniformly across all dimensions and connects directly to Mathlib:**
   - Unlike `Box.face` (which requires dimension `n + 1` in its type), `boxFaceMeasure I i b` is
     defined uniformly for every `d : ℕ` (when `d = 0`, `Fin 0` is empty and `boxSurfaceMeasure I = 0`).
   - Each factor in `Measure.pi` is a finite measure, so `IsFiniteMeasure (boxFaceMeasure I i b)`
     and `IsFiniteMeasure (boxSurfaceMeasure I)` follow directly from Mathlib's product and sum
     instances.
   - When `d = n + 1`, `MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i` identifies the integral
     against `boxFaceMeasure I i b` with Mathlib's face integral
     `∫ y in Box.Icc (I.face i), f (WithLp.toLp 2 (i.insertNth c y))`, which is the exact right-hand
     side of `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.

### 2.2 Comparison with Two Concrete Alternatives

| Criterion | Proposed Model (Ambient `EuclideanSpace ℝ (Fin d)` + Face-Product Sum Measure) | Alternative A: Raw Hausdorff Restriction `(μH[d - 1]).restrict (frontier (boxOpen I))` | Alternative B: Subtype Carriers `↥(boxOpen I)` and `Σ (i : Fin d) (b : Bool), ↥(I.face i)` |
|---|---|---|---|
| **Carrier type for bulk, boundary, and reflections** | Single ambient space `EuclideanSpace ℝ (Fin d)` (and `ℝ × EuclideanSpace ℝ (Fin d)`) | Single ambient space `EuclideanSpace ℝ (Fin d)` | Separate subtype `↥(boxOpen I)` for bulk, `Σ i b, ↥(I.face i)` for boundary, `↥(boxOpen (expandedBox I))` for reflection |
| **Connection to `integral_divergence_of_hasFDerivAt_off_countable`** | Immediate via `piFinSuccAbove` (`integral_boxFaceMeasure_eq_face_setIntegral`) | Indirect: requires first proving Hausdorff-to-Lebesgue face parameterization and $(d-2)$-skeleton nullity before any Green identity can be stated | Requires subtype-coercion adapters on every face integral |
| **1D FTC + Fubini trace inequality (`box_surface_trace_l1_smooth`)** | Immediate coordinate Fubini splitting coordinate `i` from the remaining $d - 1$ coordinates | Blocked on Hausdorff measure identification | Requires transporting functions between `↥(boxOpen I)` and `↥(I.face i)` |
| **$3^d$-cell reflection and mollification (`lem:regularization2`)** | `boxFold I : E d → E d` and `boxCellMap I m : E d → E d` are ordinary maps on `E d`; convolution uses Euclidean `E (d+1)` | Same for bulk reflection, harder for boundary | Subtype coercions obstruct `boxFold`, cell unions, and Euclidean convolution |
| **Alignment with `TORUS_MODEL.md` and `CYLINDER_SOBOLEV.md`** | Exact match: restricted/product measures on ambient space, native `Lp` classes, closed Sobolev weak-derivative graphs | Compatible carrier, high upfront GMT proof cost | Incompatible with the hybrid ambient-calculus design of `TORUS_MODEL.md` |

**Conclusion:** Use the Proposed Model as the primary interface, and include the identification
`boxSurfaceMeasure_eq_hausdorff` (`boxSurfaceMeasure I = (μH[n]).restrict (frontier (boxOpen I))`)
as a separate theorem in Group 2 (`AnalysisBase/GeometricMeasure`).

### 2.3 Alignment with the Torus and Cylinder Models (`TORUS_MODEL.md`, `CYLINDER_SOBOLEV.md`)

- **Measure-first cylinder architecture:** In `AnalysisBase.Sobolev.Cylinder`, the periodic cylinder
  is `ℝ × UnitAddTorus (Fin d)` with product measure
  `(volume.restrict (Ioo 0 T)).prod (torusMeasure d)`. On a box `I : Box (Fin d)`, the cylinder is
  `ℝ × EuclideanSpace ℝ (Fin d)` with product measure
  `boxCylinderMeasure I T = (volume.restrict (Ioo 0 T)).prod (boxMeasure I)`, and the lateral
  boundary uses `boxLateralMeasure I T = (volume.restrict (Ioo 0 T)).prod (boxSurfaceMeasure I)`.
- **Direct reuse of time-slice infrastructure:** Because `boxMeasure I` is a finite, separable
  measure space, the canonical time-primitive and slice-trace constructions in
  `CylinderRepresentative.lean` and `CylinderTraceTheorem.lean` (`scalarTerminalPrimitive`,
  `canonicalRep`, `sliceTrace`, `sobolev_time_green`) depend only on Fubini and Hölder on the
  spatial measure space whenever a function has a weak time derivative in $L^p(Q_T)$.
- **New definitions requiring owner approval:** To keep new definitions to a strict minimum, we
  reuse Mathlib's `BoxIntegral.Box` and `AnalysisBase.Domains.partialDeriv`, and propose only:
  1. Bulk/cylinder sets and measures: `boxOpen`, `boxClosed`, `boxMeasure`, `boxCylinderOpen`,
     `boxCylinderClosed`, `boxCylinderMeasure`, `cylinderBox`, and `LipschitzBoundary` (shared with
     `BV_PLAN.md`).
  2. Boundary sets, measures, and normal: `boxFaceCoord`, `boxFaceOpen`, `boxFaceClosed`,
     `boxFaceMeasure`, `boxSurfaceMeasure`, `boxLateralMeasure`, `boxNormal`.
  3. Weak derivatives on boxes/cylinders: `HasBoxWeakDeriv`, `HasBoxCylinderWeakSpaceDeriv`.
  4. Rectangular reflection geometry (`sec9`): `expandedBox`, `cellMap1D`, `cellSign`,
     `boxCellMap`, `boxCellOpen`, `fold1D`, `foldSign1D`, `boxFold`, `IsCoordEvenHamiltonian`.

---

## 3. Proposed Exact Lean 4 Statements (Compiled with `sorry` Against Pinned Mathlib)

### 3.1 Statement Register and Book / Paper Sources

| Lean declaration | Readable mathematical statement | Source / reference |
|---|---|---|
| `boxOpen_ae_eq_boxClosed` | $\Omega =^{\text{a.e.}} \overline\Omega$ under Lebesgue measure, so $\operatorname{vol}\llcorner\Omega = \operatorname{vol}\llcorner\overline\Omega$. | Mathlib `Box.Ioo_ae_eq_Icc` (`Partition/Measure.lean:74`) transported via `PiLp.volume_preserving_toLp`. |
| `boxMeasure_univ_eq` | $\operatorname{vol}(\Omega) = \prod_{i=1}^d (b_i - a_i) < \infty$, and $\operatorname{vol}\llcorner\Omega$ is finite and separable. | Mathlib `Box.volume_apply'` (`Partition/Measure.lean:123`). |
| `boxCylinderMeasure_univ_eq` | For $T \ge 0$, $\operatorname{vol}(Q_T) = T \prod_{i=1}^d (b_i - a_i) < \infty$, finite and separable. | Product of `Real.volume_Ioo` and `boxMeasure_univ_eq`; cf. `cylinderMeasure_univ` (`Cylinder.lean:37`). |
| `continuousOn_boxClosed_memLp_top` | Every $f \in C(\overline\Omega)$ belongs to $L^\infty(\Omega)$ and $L^1(\Omega)$. | Compactness of $\overline\Omega$ (`Box.isCompact_Icc`); discharges spatial `gap:data-spaces` (GR lines 379, 607). |
| `continuousOn_boxCylinderClosed_memLp_top` | Every $\phi \in C(\overline Q_T)$ belongs to $L^\infty(Q_T)$ and $L^1(Q_T)$. | Compactness of $[0, T] \times \overline\Omega$; discharges cylinder `gap:data-spaces` (GR lines 1142–1153). |
| `isOpen_isBounded_convex_lipschitzBoundary_boxOpen` | Every open box $\Omega$ (and space-time box `cylinderBox I hst`) is open, bounded, convex, and has a Lipschitz boundary. | Evans–Gariepy (1992) §4.2 / §5.2; GR lines 377, 2342, 2420 (`GR-BOX-GEOMETRY`). |
| `pairwiseDisjoint_boxFaceOpen` | The $2d$ open faces $F_{i,\pm}$ of $\Omega$ are pairwise disjoint subsets of $\partial\Omega$, and $\sigma_{i,\pm}(F_{i,\pm}^c) = 0$. | Elementary coordinate separation using $a_i < b_i$. |
| `boxNormal_ae_eq` | $\nu = \pm e_i$ $\sigma_{i,\pm}$-a.e. on each face, and $\|\nu\|_2 = 1$ $\sigma_{\partial\Omega}$-a.e. | Disjoint open-face support of `boxFaceMeasure`. |
| `boxSurfaceMeasure_univ_eq` | $\sigma_{\partial\Omega}(\mathbb{R}^d) = 2\sum_{i=1}^d \prod_{j \ne i} (b_j - a_j) < \infty$, and both $\sigma_{\partial\Omega}$ and the lateral measure on $(0, T) \times \partial\Omega$ are finite. | Product measure mass on `boxFaceMeasure`; used in GR lines 909, 934 (`stimamL1`, `prop_regM`). |
| `integral_boxFaceMeasure_eq_face_setIntegral` | In $\mathbb{R}^{n+1}$, integrating against $\sigma_{i,\pm}$ equals the $(n)$-dimensional integral over `Box.Icc (I.face i)` via `Fin.insertNth`. | Mathlib `volume_preserving_piFinSuccAbove` (`Constructions/Pi.lean:819`) + `Box.Ioo_ae_eq_Icc`. |
| `integral_boxSurfaceMeasure_normal_mul` | $\int_{\partial\Omega} \phi\langle w, \nu\rangle\,d\sigma = \sum_{i=1}^d \bigl(\int_{F_{i,+}} \phi w_i - \int_{F_{i,-}} \phi w_i\bigr)$. | Linearity over the $2d$ face measures and `boxNormal_ae_eq`. |
| `boxSurfaceMeasure_eq_hausdorff` | On $\mathbb{R}^{n+1}$, $\sigma_{\partial\Omega} = \mathcal{H}^n\llcorner\partial\Omega$. | Evans–Gariepy (1992) §2.1 / §3.3; isometric hyperplane embeddings + nullity of $(n-1)$-skeleton. |
| `box_integral_partialDeriv` | $\int_\Omega \partial_i f\,dx = \int_{F_{i,+}} f\,d\sigma_{i,+} - \int_{F_{i,-}} f\,d\sigma_{i,-}$. | Coordinate Fubini + Mathlib `integral_eq_of_hasDerivAt_off_countable_of_le` (`DivergenceTheorem.lean:374`). |
| `box_integral_divergence` | $\int_\Omega \operatorname{div} w\,dx = \int_{\partial\Omega} \langle w, \nu\rangle\,d\sigma_{\partial\Omega}$. | Sum of `box_integral_partialDeriv` over `i : Fin d` (or `integral_divergence_of_hasFDerivAt_off_countable`). |
| `box_green_first_identity` | $\int_\Omega \phi\operatorname{div} w\,dx + \int_\Omega \langle w, \nabla\phi\rangle\,dx = \int_{\partial\Omega} \phi\langle w, \nu\rangle\,d\sigma_{\partial\Omega}$. | Evans–Gariepy (1992) §4.3; product rule applied to `box_integral_divergence`. |
| `boxCylinder_green_subcylinder` | Classical space-time Green identity on $(s, t) \times \Omega$ with spatial slices at $s, t$ and lateral flux integral on $(s, t) \times \partial\Omega$. | GR lines 490–492 (`either`), 982, 1004–1005 (`generalformula`), 1084 (`remark35`). |
| `boxCylinder_mass_balance_c1` | For classical solutions of $m_t + \operatorname{div} w = 0$ with $m(0) = m_0$ and $-w\cdot\nu = j$, $\int_\Omega m(t) = \int_\Omega m_0 + \int_0^t\int_{\partial\Omega} j$. | GR lines 906–910 (`stimamL1`, `u:mass-balance`), taking $\xi = 1$ in `boxCylinder_green_subcylinder`. |
| `HasBoxWeakDeriv.unique` | Weak partial derivatives on an open box $\Omega$ are unique almost everywhere. | Mathlib `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`; Brezis (2011) §8.1 / §9.1. |
| `box_face_trace_l1_smooth` | $\int_{F_{i,\pm}} |u|\,d\sigma_{i,\pm} \le (b_i - a_i)^{-1}\|u\|_{L^1(\Omega)} + \|\partial_i u\|_{L^1(\Omega)}$ for $u \in C^1(\mathbb{R}^d)$. | 1D FTC $|u(b_i, x')| \le |u(y, x')| + \int_{a_i}^{b_i} |\partial_i u|$ averaged over $y \in (a_i, b_i)$; Evans–Gariepy §4.3 / Brezis §9.3. |
| `box_surface_trace_l1_smooth` | $\int_{\partial\Omega} |u|\,d\sigma \le \bigl(\sum_i \frac{2}{b_i - a_i}\bigr)\|u\|_{L^1(\Omega)} + 2\sum_i \|\partial_i u\|_{L^1(\Omega)}$. | Sum of `box_face_trace_l1_smooth` over the $2d$ faces. |
| `boxLateralTrace_l1_smooth` | $\int_0^T\int_{\partial\Omega} |u|\,d\sigma\,dt \le C_\Omega \|u\|_{L^1(Q_T)} + 2\sum_i \|\partial_i u\|_{L^1(Q_T)}$. | Time integration of `box_surface_trace_l1_smooth`; GR lines 1776–1784 (`eq:convJ`) and 1880–1900 (`boundary`). |
| `exists_boxLateralTrace_clm` | Continuous linear lateral trace operator $L^p(0, T; W^{1,p}(\Omega)) \to L^p((0, T) \times \partial\Omega)$ ($1 \le p < \infty$) extending $C^1$ restriction. | Density/extension of `boxLateralTrace_l1_smooth` + Hölder; GR lines 1778–1784 (`eq:convJ`) and 1986–1993 (`u:lateral-weak`). |
| `boxCellMap_measurePreserving` | Each reflection map $\Phi_{\mathbf{m}} : \Omega \to \Omega_{\mathbf{m}}$ ($\mathbf{m} \in \{0,1,2\}^d$) preserves Lebesgue volume ($|\det D\Phi_{\mathbf{m}}| = 1$) and is inverted on $\overline\Omega$ by `boxFold I`. | GR Section 9, lines 2366–2368, 2396 (`lem:regularization2`, `u:rect-extension`). |
| `pairwiseDisjoint_boxCellOpen_and_ae_cover` | The $3^d$ open reflected cells $\Omega_{\mathbf{m}}$ are pairwise disjoint and cover the expanded box $U = \prod_i (2a_i - b_i, 2b_i - a_i)$ up to a null set. | GR lines 2366–2368, 2394; resolves `GR-BOX-INTERFACES`. |
| `lipschitzWith_one_boxFold` | The coordinatewise folding map `boxFold I : ℝ^d → ℝ^d` is globally $1$-Lipschitz and maps $\overline U$ onto $\overline\Omega$. | 1D piecewise-affine folding `fold1D` has slope $\pm 1$ and is continuous at $a_i, b_i$. |
| `reflectedHamiltonian_spatial_holder` | If $H$ satisfies the spatial Hölder bound `item6.5` on $\overline\Omega$, then $\bar H(x, \xi) := H(\operatorname{boxFold} I\,x, \xi)$ satisfies `item6.5` on $\overline U$ with the same constant $C$. | Composition of `hH` with `lipschitzWith_one_boxFold`; discharges `gap:extension-modulus` (GR lines 1601–1614, 2384). |
| `hasBoxWeakDeriv_comp_boxFold` | If $u$ has weak derivative $g_i = \partial_i u$ on $\Omega$, then $u \circ \operatorname{boxFold} I$ has weak derivative $\sigma_i(x_i)\,g_i(\operatorname{boxFold} I\,x)$ on $U$ with no interface jumps. | Continuity of `fold1D` across $x_i = a_i, b_i$ cancels boundary terms in cellwise integration by parts; GR lines 2387–2388 (`gap:BV-reflection`, `gap:rectangular`). |
| `integral_expandedBox_comp_boxFold_of_even` | For coordinatewise momentum-even $H$ (`item11`), $\int_U \bar H(x, \nabla(u \circ \operatorname{boxFold} I)(x))\,\phi(x)\,dx = \sum_{\mathbf{m} \in \{0,1,2\}^d} \int_\Omega H(y, \nabla u(y))\,\phi(\Phi_{\mathbf{m}}(y))\,dy$. | Cell decomposition `pairwiseDisjoint_boxCellOpen_and_ae_cover` + `boxCellMap_measurePreserving` + `IsCoordEvenHamiltonian`; GR lines 2394–2405 (`lem:regularization2`). |

### 3.2 Complete Self-Contained Lean 4 Block (Verified with `lake env lean`)

The following file was compiled in `~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/GRDomainPlanScratch.lean`
using `lake env lean` in the `GR-DOMAIN-PLAN` clone and exited with code `0` (only the expected
28 `declaration uses 'sorry'` warnings):

```lean
import Mathlib

open MeasureTheory Set Filter BoxIntegral
open scoped ENNReal Topology ContDiff

namespace GRDomainPlanScratch

noncomputable section

/-!
## Group 1: Euclidean box carrier, bulk and cylinder measures, and closed-to-open L∞ bridge
-/

/-- Classical coordinate directional derivative on Euclidean space. -/
def partialDeriv {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Spatial gradient vector in `EuclideanSpace ℝ (Fin d)` assembled from `partialDeriv`. -/
def spatialGrad {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => partialDeriv i f x)

/-- Classical divergence on `EuclideanSpace ℝ (Fin d)`. -/
def spatialDiv {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (fun y => w y i) x

/-- Open rectangular box `Ω = ∏ i, (l_i, u_i)` in `EuclideanSpace ℝ (Fin d)`. -/
def boxOpen {d : ℕ} (I : Box (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (I.lower i) (I.upper i)}

/-- Closed rectangular box `Ω̄ = ∏ i, [l_i, u_i]` in `EuclideanSpace ℝ (Fin d)`. -/
def boxClosed {d : ℕ} (I : Box (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (I.lower i) (I.upper i)}

/-- Restricted Lebesgue bulk measure on the open box `Ω`. -/
def boxMeasure {d : ℕ} (I : Box (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (boxOpen I)

/-- Open space-time box cylinder `Q_T = (0, T) × Ω`. -/
def boxCylinderOpen {d : ℕ} (I : Box (Fin d)) (T : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Ioo 0 T ×ˢ boxOpen I

/-- Closed space-time box cylinder `Q̄_T = [0, T] × Ω̄`. -/
def boxCylinderClosed {d : ℕ} (I : Box (Fin d)) (T : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Icc 0 T ×ˢ boxClosed I

/-- Space-time cylinder product measure `(dt|_(0,T)) ⊗ dx|_Ω`. -/
def boxCylinderMeasure {d : ℕ} (I : Box (Fin d)) (T : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Ioo 0 T)).prod (boxMeasure I)

/-- Open and closed boxes differ by a Lebesgue-null boundary, so their restricted measures agree. -/
theorem boxOpen_ae_eq_boxClosed {d : ℕ} (I : Box (Fin d)) :
    boxOpen I =ᵐ[volume] boxClosed I ∧
      volume.restrict (boxOpen I) = volume.restrict (boxClosed I) := by
  sorry

/-- Explicit finite volume and measure-class instances for `boxMeasure I`. -/
theorem boxMeasure_univ_eq {d : ℕ} (I : Box (Fin d)) :
    (boxMeasure I univ).toReal = ∏ i : Fin d, (I.upper i - I.lower i) ∧
      IsFiniteMeasure (boxMeasure I) ∧ IsSeparable (boxMeasure I) := by
  sorry

/-- Explicit finite volume and measure-class instances for `boxCylinderMeasure I T`. -/
theorem boxCylinderMeasure_univ_eq {d : ℕ} (I : Box (Fin d)) {T : ℝ} (hT : 0 ≤ T) :
    (boxCylinderMeasure I T univ).toReal = T * ∏ i : Fin d, (I.upper i - I.lower i) ∧
      IsFiniteMeasure (boxCylinderMeasure I T) ∧ IsSeparable (boxCylinderMeasure I T) := by
  sorry

/-- Any function continuous on the compact closed box `Ω̄` belongs to `L^∞(Ω)` and `L^1(Ω)`. -/
theorem continuousOn_boxClosed_memLp_top {d : ℕ} (I : Box (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (boxClosed I)) :
    MemLp f ⊤ (boxMeasure I) ∧ Integrable f (boxMeasure I) := by
  sorry

/-- Any function continuous on the compact closed cylinder `Q̄_T` belongs to `L^∞(Q_T)` and `L^1(Q_T)`. -/
theorem continuousOn_boxCylinderClosed_memLp_top {d : ℕ} (I : Box (Fin d)) {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContinuousOn φ (boxCylinderClosed I T)) :
    MemLp φ ⊤ (boxCylinderMeasure I T) ∧ Integrable φ (boxCylinderMeasure I T) := by
  sorry

/-- Local orthogonal-graph Lipschitz-boundary predicate on `EuclideanSpace ℝ (Fin d)`
(matching `BVPlan.LipschitzBoundary` in `docs/BV_PLAN.md`). -/
def LipschitzBoundary {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ frontier Ω,
    ∃ (r : ℝ) (i : Fin d)
      (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → ℝ) (L : NNReal),
      0 < r ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      (∀ (y : EuclideanSpace ℝ (Fin d)) (s : ℝ),
        g (y + s • EuclideanSpace.single i 1) = g y) ∧
      ∀ y ∈ Metric.ball x r, (y ∈ Ω ↔ g (R (y - x)) < R (y - x) i)

/-- View the space-time cylinder `(s, t) × Ω` (`s < t`) as a `(d + 1)`-dimensional `Box (Fin (d + 1))`
with coordinate `0` representing time in `(s, t)` and `i.succ` representing space in `I`. -/
def cylinderBox {d : ℕ} (I : Box (Fin d)) {s t : ℝ} (hst : s < t) : Box (Fin (d + 1)) where
  lower := Fin.cons s I.lower
  upper := Fin.cons t I.upper
  lower_lt_upper := Fin.cases hst I.lower_lt_upper

/-- Every open rectangular box `boxOpen I` (and hence every space-time box cylinder `cylinderBox I hst`)
is open, bounded, convex, and has a Lipschitz boundary. -/
theorem isOpen_isBounded_convex_lipschitzBoundary_boxOpen {d : ℕ} (I : Box (Fin d)) :
    IsOpen (boxOpen I) ∧ Bornology.IsBounded (boxOpen I) ∧
      Convex ℝ (boxOpen I) ∧ LipschitzBoundary (boxOpen I) := by
  sorry

/-!
## Group 2: Box face and surface measures, outward unit normal, finite boundary mass, and Hausdorff bridge
-/

/-- Coordinate value of the `(i, b)`-face of `I`: `I.upper i` when `b = true`, `I.lower i` when `b = false`. -/
def boxFaceCoord {d : ℕ} (I : Box (Fin d)) (i : Fin d) (b : Bool) : ℝ :=
  if b then I.upper i else I.lower i

/-- Open `(i, b)`-face of `I`: `x_i = boxFaceCoord I i b` and `x_j ∈ (l_j, u_j)` for `j ≠ i`. -/
def boxFaceOpen {d : ℕ} (I : Box (Fin d)) (i : Fin d) (b : Bool) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x i = boxFaceCoord I i b ∧ ∀ j : Fin d, j ≠ i → x j ∈ Ioo (I.lower j) (I.upper j)}

/-- Closed `(i, b)`-face of `I`: `x_i = boxFaceCoord I i b` and `x_j ∈ [l_j, u_j]` for `j ≠ i`. -/
def boxFaceClosed {d : ℕ} (I : Box (Fin d)) (i : Fin d) (b : Bool) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x i = boxFaceCoord I i b ∧ ∀ j : Fin d, j ≠ i → x j ∈ Icc (I.lower j) (I.upper j)}

/-- `(d - 1)`-dimensional Lebesgue measure on the `(i, b)`-face of `I` in `EuclideanSpace ℝ (Fin d)`,
constructed as the pushforward under `WithLp.toLp 2` of the product measure placing `dirac` at
coordinate `i` and restricted Lebesgue measure on `(l_j, u_j)` for `j ≠ i`. -/
def boxFaceMeasure {d : ℕ} (I : Box (Fin d)) (i : Fin d) (b : Bool) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (WithLp.toLp 2)
    (Measure.pi fun j : Fin d =>
      if j = i then Measure.dirac (boxFaceCoord I i b)
      else volume.restrict (Ioo (I.lower j) (I.upper j)))

/-- Total surface measure on `∂Ω`, defined as the sum of the `2d` face measures. -/
def boxSurfaceMeasure {d : ℕ} (I : Box (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin d, (boxFaceMeasure I i true + boxFaceMeasure I i false)

/-- Lateral boundary product measure `(dt|_(0,T)) ⊗ dσ_{∂Ω}` on `(0, T) × ∂Ω`. -/
def boxLateralMeasure {d : ℕ} (I : Box (Fin d)) (T : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Ioo 0 T)).prod (boxSurfaceMeasure I)

/-- Outward unit normal vector on `∂Ω`, equal to `+e_i` on the upper `i`-th open face,
`-e_i` on the lower `i`-th open face, and `0` outside the open faces. -/
def boxNormal {d : ℕ} (I : Box (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d,
    ((boxFaceOpen I i true).indicator (fun _ => EuclideanSpace.single i (1 : ℝ)) x +
      (boxFaceOpen I i false).indicator (fun _ => EuclideanSpace.single i (-1 : ℝ)) x)

/-- The `2d` open faces are pairwise disjoint subsets of `frontier (boxOpen I)` and carry full face mass. -/
theorem pairwiseDisjoint_boxFaceOpen {d : ℕ} (I : Box (Fin d)) :
    Pairwise (Function.onFun Disjoint fun p : Fin d × Bool => boxFaceOpen I p.1 p.2) ∧
      (∀ i b, boxFaceOpen I i b ⊆ frontier (boxOpen I)) ∧
      (∀ i b, boxFaceMeasure I i b (boxFaceOpen I i b)ᶜ = 0) := by
  sorry

/-- On the `(i, b)`-face, `boxNormal I` is a.e. constant and equal to `(±1) • e_i`, and has unit norm a.e. -/
theorem boxNormal_ae_eq {d : ℕ} (I : Box (Fin d)) (i : Fin d) (b : Bool) :
    (boxNormal I =ᵐ[boxFaceMeasure I i b]
      fun _ => (if b then (1 : ℝ) else -1) • EuclideanSpace.single i (1 : ℝ)) ∧
    (∀ᵐ x ∂boxSurfaceMeasure I, ‖boxNormal I x‖ = 1) := by
  sorry

/-- Explicit finite total boundary area and lateral boundary measure for a box. -/
theorem boxSurfaceMeasure_univ_eq {d : ℕ} (I : Box (Fin d)) (T : ℝ) :
    (boxSurfaceMeasure I univ).toReal =
        2 * ∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, (I.upper j - I.lower j) ∧
      IsFiniteMeasure (boxSurfaceMeasure I) ∧
      IsFiniteMeasure (boxLateralMeasure I T) := by
  sorry

/-- Exact bridge between `boxFaceMeasure` and Mathlib's `Box.face` + `Fin.insertNth` face integrals
used in `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`. -/
theorem integral_boxFaceMeasure_eq_face_setIntegral {n : ℕ} (I : Box (Fin (n + 1)))
    (i : Fin (n + 1)) (b : Bool) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    (∫ x, f x ∂boxFaceMeasure I i b) =
      ∫ y in Box.Icc (I.face i),
        f (WithLp.toLp 2 (i.insertNth (boxFaceCoord I i b) y)) := by
  sorry

/-- Decomposition of a normal-weighted surface integral into the signed sum of `2d` face integrals. -/
theorem integral_boxSurfaceMeasure_normal_mul {d : ℕ} (I : Box (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ (boxClosed I)) (hw : ContinuousOn w (boxClosed I)) :
    (∫ x, φ x * inner ℝ (w x) (boxNormal I x) ∂boxSurfaceMeasure I) =
      ∑ i : Fin d,
        ((∫ x, φ x * w x i ∂boxFaceMeasure I i true) -
          ∫ x, φ x * w x i ∂boxFaceMeasure I i false) := by
  sorry

/-- Identification of `boxSurfaceMeasure I` with `(n)`-dimensional Hausdorff measure on `∂Ω` in `ℝ^{n+1}`. -/
theorem boxSurfaceMeasure_eq_hausdorff {n : ℕ} (I : Box (Fin (n + 1))) :
    boxSurfaceMeasure I = (μH[n]).restrict (frontier (boxOpen I)) := by
  sorry

/-!
## Group 3: Classical divergence theorem, spatial Green identity, and cylinder Green identities
-/

/-- Coordinate integration-by-parts / fundamental theorem of calculus on a box in any dimension `d`. -/
theorem box_integral_partialDeriv {d : ℕ} (I : Box (Fin d)) (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ContinuousOn f (boxClosed I))
    (hd : ∀ x ∈ boxOpen I, DifferentiableAt ℝ f x)
    (hi : Integrable (partialDeriv i f) (boxMeasure I)) :
    (∫ x, partialDeriv i f x ∂boxMeasure I) =
      (∫ x, f x ∂boxFaceMeasure I i true) - ∫ x, f x ∂boxFaceMeasure I i false := by
  sorry

/-- Classical divergence theorem on `boxOpen I` in `EuclideanSpace ℝ (Fin d)` with `boxSurfaceMeasure I`. -/
theorem box_integral_divergence {d : ℕ} (I : Box (Fin d))
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc : ContinuousOn w (boxClosed I))
    (hd : ∀ x ∈ boxOpen I, DifferentiableAt ℝ w x)
    (hi : Integrable (spatialDiv w) (boxMeasure I)) :
    (∫ x, spatialDiv w x ∂boxMeasure I) =
      ∫ x, inner ℝ (w x) (boxNormal I x) ∂boxSurfaceMeasure I := by
  sorry

/-- Spatial first Green identity on a box for `C¹` scalar test `φ` and vector field `w`. -/
theorem box_green_first_identity {d : ℕ} (I : Box (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 φ) (hw : ContDiff ℝ 1 w) :
    (∫ x, φ x * spatialDiv w x ∂boxMeasure I) +
        (∫ x, inner ℝ (w x) (spatialGrad φ x) ∂boxMeasure I) =
      ∫ x, φ x * inner ℝ (w x) (boxNormal I x) ∂boxSurfaceMeasure I := by
  sorry

/-- Space-time subcylinder Green identity on `(s, t) × Ω` (`0 ≤ s ≤ t ≤ T`) for `C¹` density-flux `(m, w)`
and test function `ξ`, matching `generalformula` (lines 1004–1005 of Gomes–Ricciardi). -/
theorem boxCylinder_green_subcylinder {d : ℕ} (I : Box (Fin d)) {s t : ℝ} (hst : s ≤ t)
    {m ξ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 m) (hw : ContDiff ℝ 1 w) (hξ : ContDiff ℝ 1 ξ) :
    (∫ τ in Ioo s t, ∫ x,
        (m (τ, x) * fderiv ℝ ξ (τ, x) (1, 0) +
          inner ℝ (w (τ, x)) (spatialGrad (fun y => ξ (τ, y)) x) +
          (fderiv ℝ m (τ, x) (1, 0) + spatialDiv (fun y => w (τ, y)) x) * ξ (τ, x))
        ∂boxMeasure I) =
      (∫ x, m (t, x) * ξ (t, x) ∂boxMeasure I) -
        (∫ x, m (s, x) * ξ (s, x) ∂boxMeasure I) +
        ∫ τ in Ioo s t, ∫ x,
          ξ (τ, x) * inner ℝ (w (τ, x)) (boxNormal I x) ∂boxSurfaceMeasure I := by
  sorry

/-- Classical total-mass balance on `(0, t) × Ω`: if `∂_t m + div_x w = 0`, `m(0, ·) = m_0`, and
`-⟨w, ν⟩ = j` on `(0, t) × ∂Ω`, then total mass at time `t` equals initial mass plus cumulative inflow. -/
theorem boxCylinder_mass_balance_c1 {d : ℕ} (I : Box (Fin d)) {t : ℝ} (ht : 0 ≤ t)
    {m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {j : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiff ℝ 1 m) (hw : ContDiff ℝ 1 w)
    (heq : ∀ τ ∈ Ioo 0 t, ∀ x ∈ boxOpen I,
      fderiv ℝ m (τ, x) (1, 0) + spatialDiv (fun y => w (τ, y)) x = 0)
    (hinit : ∀ x ∈ boxOpen I, m (0, x) = m₀ x)
    (hflux : ∀ τ ∈ Ioo 0 t, ∀ᵐ x ∂boxSurfaceMeasure I,
      -inner ℝ (w (τ, x)) (boxNormal I x) = j (τ, x)) :
    (∫ x, m (t, x) ∂boxMeasure I) =
      (∫ x, m₀ x ∂boxMeasure I) +
        ∫ τ in Ioo 0 t, ∫ x, j (τ, x) ∂boxSurfaceMeasure I := by
  sorry

/-!
## Group 4: Box Sobolev spaces and lateral boundary trace inequalities
-/

/-- Weak `i`-th partial derivative on the open box `Ω = boxOpen I`, tested against `C¹` functions
compactly supported inside `boxOpen I`. -/
def HasBoxWeakDeriv {d : ℕ} (I : Box (Fin d)) (i : Fin d)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable f (boxMeasure I) ∧ Integrable g (boxMeasure I) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ boxOpen I →
        (∫ x, g x * φ x ∂boxMeasure I) = -(∫ x, f x * partialDeriv i φ x ∂boxMeasure I)

/-- Ambient `L^p` product for the first-order Sobolev graph on `boxOpen I`. -/
abbrev BoxAmbient {d : ℕ} (I : Box (Fin d)) (p : ℝ≥0∞) :=
  Lp ℝ p (boxMeasure I) × (Fin d → Lp ℝ p (boxMeasure I))

/-- Weak spatial derivative uniqueness on `boxOpen I`. -/
theorem HasBoxWeakDeriv.unique {d : ℕ} {I : Box (Fin d)} {i : Fin d}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasBoxWeakDeriv I i f g₁) (h₂ : HasBoxWeakDeriv I i f g₂) :
    g₁ =ᵐ[boxMeasure I] g₂ := by
  sorry

/-- 1D FTC + Fubini trace inequality on a single `(i, b)`-face of a box for `C¹` functions. -/
theorem box_face_trace_l1_smooth {d : ℕ} (I : Box (Fin d)) (i : Fin d) (b : Bool)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ x, |u x| ∂boxFaceMeasure I i b) ≤
      (I.upper i - I.lower i)⁻¹ * (∫ x, |u x| ∂boxMeasure I) +
        ∫ x, |partialDeriv i u x| ∂boxMeasure I := by
  sorry

/-- Global `L¹(∂Ω) ← W^{1,1}(Ω)` boundary trace inequality on a box for `C¹` functions. -/
theorem box_surface_trace_l1_smooth {d : ℕ} (I : Box (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ x, |u x| ∂boxSurfaceMeasure I) ≤
      (∑ i : Fin d, 2 * (I.upper i - I.lower i)⁻¹) * (∫ x, |u x| ∂boxMeasure I) +
        2 * ∑ i : Fin d, ∫ x, |partialDeriv i u x| ∂boxMeasure I := by
  sorry

/-- Space-time lateral boundary `L¹((0, T) × ∂Ω)` trace bound for `C¹` functions on the cylinder,
discharging `eq:convJ` (lines 1776–1784 of Gomes–Ricciardi) on rectangular domains. -/
theorem boxLateralTrace_l1_smooth {d : ℕ} (I : Box (Fin d)) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ z, |u z| ∂boxLateralMeasure I T) ≤
      (∑ i : Fin d, 2 * (I.upper i - I.lower i)⁻¹) * (∫ z, |u z| ∂boxCylinderMeasure I T) +
        2 * ∑ i : Fin d, ∫ z, |partialDeriv i (fun y => u (z.1, y)) z.2| ∂boxCylinderMeasure I T := by
  sorry

/-- Weak spatial derivative on the space-time box cylinder `Q_T = (0, T) × Ω`. -/
def HasBoxCylinderWeakSpaceDeriv {d : ℕ} (I : Box (Fin d)) (T : ℝ) (i : Fin d)
    (f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable f (boxCylinderMeasure I T) ∧ Integrable g (boxCylinderMeasure I T) ∧
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ boxCylinderOpen I T →
        (∫ z, g z * φ z ∂boxCylinderMeasure I T) =
          -(∫ z, f z * partialDeriv i (fun y => φ (z.1, y)) z.2 ∂boxCylinderMeasure I T)

/-- Existence of a bounded linear lateral trace operator on the spatial Sobolev cylinder graph
`L^p(Q_T) × (Fin d → L^p(Q_T))` (`1 ≤ p < ∞`), compatible with restriction of `C¹` functions
and making `z ↦ ∫_0^T ∫_{∂Ω} j z dσ dt` a continuous linear functional (`u:lateral-weak`). -/
theorem exists_boxLateralTrace_clm {d : ℕ} (I : Box (Fin d)) {T : ℝ} (hT : 0 < T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ Tr : (Lp ℝ p (boxCylinderMeasure I T) × (Fin d → Lp ℝ p (boxCylinderMeasure I T))) →L[ℝ]
        Lp ℝ p (boxLateralMeasure I T),
      ∀ (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hu : ContDiff ℝ 1 u)
        (hu₀ : MemLp u p (boxCylinderMeasure I T))
        (hu₁ : ∀ i : Fin d, MemLp (fun z => partialDeriv i (fun y => u (z.1, y)) z.2) p
          (boxCylinderMeasure I T))
        (hu_lat : MemLp u p (boxLateralMeasure I T)),
        Tr (hu₀.toLp u, fun i => (hu₁ i).toLp _) = hu_lat.toLp u := by
  sorry

/-!
## Group 5: `3^d` rectangular reflection cells, global `1`-Lipschitz folding map, and reflection theorems
-/

/-- The triple-width expanded box `U = ∏ i, (2 l_i - u_i, 2 u_i - l_i)` from `lem:regularization2` (line 2366). -/
def expandedBox {d : ℕ} (I : Box (Fin d)) : Box (Fin d) where
  lower i := 2 * I.lower i - I.upper i
  upper i := 2 * I.upper i - I.lower i
  lower_lt_upper i := by linarith [I.lower_lt_upper i]

/-- 1D cell reflection map `Φ_k : (a, b) → (a_k, b_k)` for `k ∈ Fin 3`:
- `k = 0`: lower reflected cell `(2a - b, a)` via `y ↦ 2a - y`,
- `k = 1`: central cell `(a, b)` via `y ↦ y`,
- `k = 2`: upper reflected cell `(b, 2b - a)` via `y ↦ 2b - y`. -/
def cellMap1D (a b : ℝ) (k : Fin 3) (y : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => 2 * a - y
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => 2 * b - y

/-- Derivative sign `±1` of `cellMap1D a b k`: `+1` on the central cell (`k = 1`), `-1` on reflected cells. -/
def cellSign (k : Fin 3) : ℝ :=
  match k with
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- `d`-dimensional reflection map `Φ_m : Ω → Ω_m` indexed by `m : Fin d → Fin 3`. -/
def boxCellMap {d : ℕ} (I : Box (Fin d)) (m : Fin d → Fin 3)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => cellMap1D (I.lower i) (I.upper i) (m i) (y i))

/-- Open reflected cell `Ω_m = Φ_m '' Ω`. -/
def boxCellOpen {d : ℕ} (I : Box (Fin d)) (m : Fin d → Fin 3) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  boxCellMap I m '' boxOpen I

/-- 1D continuous piecewise-affine folding retraction `ℝ → [a, b]` on `U_i = [2a - b, 2b - a]`. -/
def fold1D (a b : ℝ) (x : ℝ) : ℝ :=
  if x < a then 2 * a - x else if x ≤ b then x else 2 * b - x

/-- 1D folding derivative sign on `U_i`: `-1` outside `[a, b]`, `+1` inside `(a, b)`. -/
def foldSign1D (a b : ℝ) (x : ℝ) : ℝ :=
  if x < a then -1 else if x ≤ b then 1 else -1

/-- Global coordinatewise folding map `R_box : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
def boxFold {d : ℕ} (I : Box (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => fold1D (I.lower i) (I.upper i) (x i))

/-- Coordinatewise momentum sign-flip invariance of `H` (`item11` of Assumption `hprect`, lines 2343–2346). -/
def IsCoordEvenHamiltonian {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (x p : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ),
    (∀ i, σ i = 1 ∨ σ i = -1) →
      H x (WithLp.toLp 2 (fun i => σ i * p i)) = H x p

/-- Each cell map `boxCellMap I m` is a measure-preserving affine involution with `|det DΦ_m| = 1`. -/
theorem boxCellMap_measurePreserving {d : ℕ} (I : Box (Fin d)) (m : Fin d → Fin 3) :
    MeasurePreserving (boxCellMap I m) (boxMeasure I) (volume.restrict (boxCellOpen I m)) ∧
      ∀ y ∈ boxClosed I, boxFold I (boxCellMap I m y) = y := by
  sorry

/-- The `3^d` open cells `boxCellOpen I m` are pairwise disjoint and cover `boxOpen (expandedBox I)` up to a null set. -/
theorem pairwiseDisjoint_boxCellOpen_and_ae_cover {d : ℕ} (I : Box (Fin d)) :
    Pairwise (Function.onFun Disjoint fun m : Fin d → Fin 3 => boxCellOpen I m) ∧
      (⋃ m : Fin d → Fin 3, boxCellOpen I m) =ᵐ[volume] boxOpen (expandedBox I) := by
  sorry

/-- `boxFold I` is globally `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)` and maps `expandedBox I` into `boxClosed I`. -/
theorem lipschitzWith_one_boxFold {d : ℕ} (I : Box (Fin d)) :
    LipschitzWith 1 (boxFold I) ∧
      MapsTo (boxFold I) (boxClosed (expandedBox I)) (boxClosed I) := by
  sorry

/-- Because `boxFold I` is `1`-Lipschitz, the reflected Hamiltonian `H̄(x, ξ) = H(boxFold I x, ξ)`
preserves the spatial Hölder modulus `item6.5` across all `3^d` cells and interfaces with the same constant `C`. -/
theorem reflectedHamiltonian_spatial_holder {d : ℕ} (I : Box (Fin d))
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C θ varsigma : ℝ} (hC : 0 ≤ C) (hvar : 0 ≤ varsigma)
    (hH : ∀ x ∈ boxClosed I, ∀ y ∈ boxClosed I, ∀ ξ : EuclideanSpace ℝ (Fin d),
      |H x ξ - H y ξ| ≤ C * (1 + ‖ξ‖) ^ θ * ‖x - y‖ ^ varsigma) :
    ∀ x ∈ boxClosed (expandedBox I), ∀ y ∈ boxClosed (expandedBox I),
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        |H (boxFold I x) ξ - H (boxFold I y) ξ| ≤ C * (1 + ‖ξ‖) ^ θ * ‖x - y‖ ^ varsigma := by
  sorry

/-- Folding across the `3^d` cells preserves weak spatial derivatives with no interface jump terms,
and multiplies `L^p` norms by `3^(d/p)`. -/
theorem hasBoxWeakDeriv_comp_boxFold {d : ℕ} (I : Box (Fin d)) (i : Fin d)
    {u g : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasBoxWeakDeriv I i u g) :
    HasBoxWeakDeriv (expandedBox I) i (u ∘ boxFold I)
      (fun x => foldSign1D (I.lower i) (I.upper i) (x i) * g (boxFold I x)) := by
  sorry

/-- Change-of-variables and momentum-evenness decomposition on `expandedBox I` (`lem:regularization2`, lines 2394–2405). -/
theorem integral_expandedBox_comp_boxFold_of_even {d : ℕ} (I : Box (Fin d))
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hEven : IsCoordEvenHamiltonian H)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContinuousOn φ (boxClosed (expandedBox I)))
    (h_int : Integrable (fun y => H y (WithLp.toLp 2 (fun i => g i y))) (boxMeasure I)) :
    (∫ x, H (boxFold I x)
        (WithLp.toLp 2 (fun i => foldSign1D (I.lower i) (I.upper i) (x i) * g i (boxFold I x))) *
        φ x ∂boxMeasure (expandedBox I)) =
      ∑ m : Fin d → Fin 3,
        ∫ y, H y (WithLp.toLp 2 (fun i => g i y)) * φ (boxCellMap I m y) ∂boxMeasure I := by
  sorry

end
end GRDomainPlanScratch
```

---

## 4. Deliverable Groups (2 to 6 Results Each, Smallest Useful First)

All chapter paths below are taken from `book/structure.toml`.

| Group | Chapter (`book/structure.toml`) | Count | Theorems in Group | Prerequisites | First Consumers in Gomes–Ricciardi |
|---|---|---:|---|---|---|
| **G1: Box carrier, bulk/cylinder measures, $L^\infty$ test bridge, and Lipschitz property** | `AnalysisBase/Domains` | 6 | `boxOpen_ae_eq_boxClosed`; `boxMeasure_univ_eq`; `boxCylinderMeasure_univ_eq`; `continuousOn_boxClosed_memLp_top`; `continuousOn_boxCylinderClosed_memLp_top`; `isOpen_isBounded_convex_lipschitzBoundary_boxOpen` | Mathlib `BoxIntegral.Box`, `PiLp.volume_preserving_toLp` | Standing setup (`standing:domain`, `gap:data-spaces`), Section 4 Fenchel–Rockafellar (`duality`), BV compactness (`gap:BV-compactness`) |
| **G2: Box face/surface measures, outward normal, finite boundary mass, and Hausdorff bridge** | `AnalysisBase/Domains` (5) & `AnalysisBase/GeometricMeasure` (1) | 6 | `pairwiseDisjoint_boxFaceOpen`; `boxNormal_ae_eq`; `boxSurfaceMeasure_univ_eq`; `integral_boxFaceMeasure_eq_face_setIntegral`; `integral_boxSurfaceMeasure_normal_mul`; `boxSurfaceMeasure_eq_hausdorff` (`GeometricMeasure`) | G1; Mathlib `volume_preserving_piFinSuccAbove`, `Measure.hausdorffMeasure` | Boundary integrals in `var1`, `var2`, `either` (lines 471, 491, 497), `prop_regM` (line 934) |
| **G3: Classical divergence theorem, spatial Green identity, and cylinder Green / mass-balance identities** | `AnalysisBase/Domains` | 5 | `box_integral_partialDeriv`; `box_integral_divergence`; `box_green_first_identity`; `boxCylinder_green_subcylinder`; `boxCylinder_mass_balance_c1` | G1, G2; Mathlib `integral_divergence_of_hasFDerivAt_off_countable` | Section 3 classical optimality (`pro_1promfg`), total-mass bound (`stimamL1`, `u:mass-balance`), subcylinder Green formulas (`generalformula`, `remark35`), terminal-strip IBP (`est_L3`, `est_L4`) |
| **G4: Box Sobolev spaces and lateral boundary trace inequalities** | `AnalysisBase/Sobolev` | 5 | `HasBoxWeakDeriv.unique`; `box_face_trace_l1_smooth`; `box_surface_trace_l1_smooth`; `boxLateralTrace_l1_smooth`; `exists_boxLateralTrace_clm` | G1–G3; `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` | Strong lateral trace recovery (`eq:convJ`, `R.eq:convJ`, lines 1776–1784), boundary $L^1$ coercivity (`boundary`, `R.boundary`, line 1898), weak continuity of $j$-weighted lateral action (`u:lateral-weak`, `R.u:lateral-weak`, lines 1986–1993) |
| **G5: $3^d$ rectangular reflection cells, global $1$-Lipschitz folding map, and reflection theorems** | `AnalysisBase/Domains` | 6 | `boxCellMap_measurePreserving`; `pairwiseDisjoint_boxCellOpen_and_ae_cover`; `lipschitzWith_one_boxFold`; `reflectedHamiltonian_spatial_holder`; `hasBoxWeakDeriv_comp_boxFold`; `integral_expandedBox_comp_boxFold_of_even` | G1, G3, G4 | Section 9 rectangular regularization (`lem:regularization2`, lines 2357–2406) and rectangular main theorem (`thm:mainalt`, lines 2410–2421) |

**Recommended execution order:** **G1 → G2 → G3 → G4 → G5** (with `boxSurfaceMeasure_eq_hausdorff`
in G2 decoupled from G3–G5, since G3–G5 only need `boxFaceMeasure` and `boxSurfaceMeasure`).

---

## 5. Neutral Observations on Imprecise Points in the Paper for Owner Review

1. **Shared reflection interfaces in the $3^N$-cell partition (`GR-BOX-INTERFACES`, lines 2366–2368 and 2394):**
   In the proof of Lemma 9.3 (`lem:regularization2`, line 2368), the text states: *"For any
   $(t, x) \in Q_T^\varepsilon$, find the unique $\mathbf{j}$ and $y \in \Omega$ such that
   $x = \Phi_{\mathbf{j}}(y)$."* Since $\Omega = \prod_{i=1}^N (a_i, b_i)$ is open, the $3^N$
   reflected open cells $\Omega_{\mathbf{j}} = \Phi_{\mathbf{j}}(\Omega)$ are pairwise disjoint and
   omit the $(N-1)$-dimensional reflection hyperplanes $x_i \in \{a_i, b_i\}$ inside
   $U = \prod_{i=1}^N (2a_i - b_i, 2b_i - a_i)$. Defining the spatial extension via the global
   continuous folding map `boxFold I : ℝ^N → Ω̄` (which agrees with $\Phi_{\mathbf{j}}^{-1}$ on each
   open cell $\Omega_{\mathbf{j}}$ and is continuous across every hyperplane $x_i = a_i, b_i$)
   resolves this ambiguity everywhere and ensures that no distributional jump measures appear on
   the internal cell faces when proving $(\bar v^\varepsilon, \bar\alpha^\varepsilon) \in BV(Q_T^\varepsilon) \times L^{q'}(Q_T^\varepsilon)$
   and $\nabla \bar v^\varepsilon \in L^r(Q_T^\varepsilon)$ (lines 2387–2388).
2. **Scope of geometry-dependent steps in Remark 9.2 and Theorem 9.4 (`GR-BOX-GEOMETRY`, lines 438–440, 2002, 2353–2355, 2419–2420):**
   Remark 9.2 (`ultimoremark`, line 2354) and the proof of Theorem 9.4 (`thm:mainalt`, line 2420)
   state that Lemma 5.3 (`lem:regularization`) is *"the only place of the proof where the geometry
   of the domain is relevant"*. More precisely, it is the only place where **$\mathcal{C}^2$
   convexity and radiality of $H$ (`item5` and `item6`)** are used. Elsewhere, the proof still uses:
   - the Lipschitz boundary property of $\Omega$ and $Q_T$ for lateral Sobolev traces (`eq:convJ`,
     `u:lateral-weak`), BV compactness (`pro:ex_relax`), normal traces (`pro33`), and
     Rellich–Simon compactness (`lem81`), all of which hold on boxes (`isOpen_isBounded_convex_lipschitzBoundary_boxOpen`,
     `boxLateralTrace_l1_smooth`, `exists_boxLateralTrace_clm`);
   - the spatial Hölder condition `item6.5` for the **reflected** Hamiltonian $\bar H(x, p) = H(\operatorname{boxFold} I\,x, p)$
     across cell interfaces during the convolution error estimate (lines 1601–1614), which holds on
     boxes with the same constant $C$ because `boxFold I` is $1$-Lipschitz
     (`reflectedHamiltonian_spatial_holder`); and
   - the fixed-width reflected extension on $U$ to apply the interior one-sided temporal Hölder
     estimate (`lem:holder`) uniformly up to $\partial\Omega$ in `liminf` (lines 1769–1774),
     `pos_est` (lines 1887–1890), and `limsup` (lines 1965–1977).
3. **Open vs. closed domain conventions (`GR-DATA-CLOSURE`, lines 377–379, 467, 607–609, 1142–1197):**
   The paper writes $Q_T = [0, T] \times \Omega$ with open $\Omega$ (line 377), assumes
   $m_0 \in \mathcal{C}(\Omega)$, $u_T \in \mathcal{C}^1(\overline\Omega)$,
   $j \in \mathcal{C}([0, T] \times \partial\Omega)$, and $H : \Omega \times \mathbb{R}^N \to \mathbb{R}$
   (lines 608–610), and then applies Fenchel–Rockafellar and Riesz–Markov–Kakutani on
   $\mathcal{C}^1(Q_T)$ and $E = \mathcal{C}(Q_T) \times \mathcal{C}(Q_T; \mathbb{R}^N)$ (lines 1147–1211).
   In Lean, using `ContinuousOn` on the compact closed box `boxClosed I` (`Ω̄`) and compact closed
   cylinder `boxCylinderClosed I T` (`[0, T] × Ω̄`) for test spaces and continuous data (`m₀`, `u_T`,
   `H`) provides a genuine sup-norm Banach space and compact carrier for signed Radon measures while
   restricting to the open box/cylinder measures (`boxOpen_ae_eq_boxClosed`,
   `continuousOn_boxClosed_memLp_top`, `continuousOn_boxCylinderClosed_memLp_top`).
4. **Solution space wording in Theorem 9.4 vs. Theorem 1.2 (`GR-EDITORIAL-RETURN-SPACE`, line 425 vs. line 2413):**
   In Theorem 1.2 (`thm:main`, line 425), the blue revision updated the solution space from
   $L^1([0, T]; W^{1,1}(\Omega)) \times L^1([0, T] \times \Omega)$ to
   $(u, m) \in BV(Q_T) \times L^q(Q_T)$ *"in the sense of Definition 2.9 (`defmfg`)"*. In Theorem 9.4
   (`thm:mainalt`, line 2413), the statement still writes
   $(u, m) \in L^1([0, T]; W^{1,1}(\Omega)) \times L^1([0, T] \times \Omega)$ *"in the sense of
   Definition 2.9 (`defmfg`)"*. Since Definition 2.9 (`defmfg`, line 780) itself requires
   $(u, m) \in BV(Q_T) \times L^q(Q_T)$ with $(1 + m)|\nabla u|^r \in L^1(Q_T)$ (which implies
   $u \in L^1([0, T]; W^{1,1}(\Omega))$ and $m \in L^1(Q_T)$ on the finite-measure cylinder), both
   theorems refer to the same Definition 2.9 contract.
5. **Optional bounded non-even perturbation remark (lines 2349–2351, `gap:bounded-perturbation`):**
   Lines 2349–2351 remark (without proof) that `item11` can be relaxed to $H = H_1 + H_0$ with
   $H_1$ coordinatewise even and $H_0 \in L^\infty$. Note that if $H_0$ is not coordinatewise even,
   flipping momentum signs on reflected cells $\Omega_{\mathbf{j}}$ ($\mathbf{j} \ne (1,\dots,1)$)
   introduces an error $H_0(y, D\Phi_{\mathbf{j}}\nabla v) - H_0(y, \nabla v) \le 2\|H_0\|_\infty$,
   so $\bar\alpha^\varepsilon$ on reflected cells would need an additive constant $+ 2\|H_0\|_\infty$
   (just like $+ C$ in line 1388 of the smooth-domain proof) rather than zero additive constant
   (line 2389). Since the paper explicitly omits this extension from `thm:mainalt`, it is not needed
   for the rectangular main theorem.
