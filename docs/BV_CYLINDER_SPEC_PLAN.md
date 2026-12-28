# Anisotropic Cylinder BV Specification and Batches B3, B4, B7 Plan

Date: 2026-11-04  
Task: `BV-CYLINDER-SPEC-PLAN`  
Branch: `work/BV-CYLINDER-SPEC-PLAN`

This plan updates the anisotropic cylinder BV definitions (`HasAnisotropicBV`, `HasTimeTraces`, and the non-periodic Euclidean space-time `AnisotropicBV` specialization) and the theorem batches **B3** (time traces and Green formula), **B4** (cylinder compactness and weak-$\ast$ derivative limits), and **B7** (maximum calculus, derivative locality, and smooth time products) from `docs/BV_PLAN.md` (§§2.2–2.4, 3.1, 4, 7.1–7.2) against:

1. the reviewed periodic cylinder specification in `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean` (Decision D3) and `lean/AnalysisBase/Spec/Domains/Torus.lean` (Decision D1);
2. the Euclidean bounded-variation specification in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean` (Decision D4) and the running Euclidean BV batches `BV-B0`, `BV-B1`, and `BV-B2`;
3. the completed cylinder Sobolev trace and Green infrastructure in `lean/AnalysisBase/Sobolev/CylinderTrace.lean`, `CylinderGreen.lean`, `CylinderRepresentative.lean`, `CylinderTraceTheorem.lean`, and `TorusLattice.lean`;
4. the Gomes–Üçer Stage 4 existence plan in `~/WorkLocal/lean4mfg/delegated/GU-STAGE4-PLAN/docs/GU_STAGE4_PLAN.md` (Packets B and C).

Every proposed Lean 4 definition, behaviour check example, and theorem statement in Section 3 has been elaborated and compiled (with `by sorry` on theorem proofs and complete non-`sorry` bodies on all definitions) against the pinned Mathlib and project modules using `lake env lean` in an external scratch file outside the repository.

---

## 1. What the Papers Need

### 1.1 Gomes–Üçer (`GomesUcer2026`, `main.tex`, `paper_registry/analysis/GomesUcer2026-graph.md`, `paper_registry/ROADMAP.md`)

Gomes and Üçer work on the periodic space-time cylinder $(0, T) \times \mathbb{T}^d$ with reference measure $\lambda = \mathrm{Leb}_{(0, T)} \otimes \mathrm{Haar}_{\mathbb{T}^d}$ (`cylinderMeasure d T`). Their weak and strong monotone variational inequality (MVI) solutions belong to the anisotropic cylinder BV class
$$u \in L^1((0, T) \times \mathbb{T}^d), \qquad D_x u \in L^1((0, T) \times \mathbb{T}^d; \mathbb{R}^d), \qquad \partial_t u = \mu \in \mathcal{M}((0, T) \times \mathbb{T}^d),$$
where $\nabla u$ denotes the spatial weak gradient and $\partial_t u = (\partial_t u)^{\mathrm{ac}}\,\lambda + (\partial_t u)^{\mathrm{sing}}$ is a finite signed Radon measure on $(0, T) \times \mathbb{T}^d$.

The paper's proof graph (`paper_registry/analysis/GomesUcer2026-graph.md`) and `paper_registry/ROADMAP.md` consume the cylinder BV machinery across three stages:

1. **Standing BV setup and Weak MVI Definition (`standing:BV`, `main.tex:509–525`; `def.weak.sol`, `main.tex:328–345`; `def.strong.sol`, `main.tex:355–371`):**
   - Requires the anisotropic cylinder BV predicate (`HasAnisotropicBV`), its Lebesgue decomposition $\partial_t u = (\partial_t u)^{\mathrm{ac}}\,\lambda + (\partial_t u)^{\mathrm{sing}}$ with respect to `cylinderMeasure d T`, and spatial $L^1(\mathbb{T}^d)$ initial and terminal traces $u(0, \cdot), u(T, \cdot)$ (`HasTimeTraces`) entering the weak MVI boundary pairing
     $$\int_{\mathbb{T}^d} (u(T, x) - v(T, x))(u(T, x) - u_T(x))\,dx$$
     and the strong MVI terminal inequality $u(T, x) \le u_T(x)$ for $\mathrm{Haar}_{\mathbb{T}^d}$-a.e. $x \in \mathbb{T}^d$.

2. **Stage 4 — Existence of Weak Solutions (`weak.exists`, `main.tex:352–367`, proof at `main.tex:2042–2141`; `docs/GU_STAGE4_PLAN.md` Packets B and C):**
   - **Consumed first by Stage 4:**
     - **Sobolev-to-anisotropic-BV embedding and trace agreement (`sobolev_to_anisotropic`, B3.5):** embeds the regularized space-time Sobolev approximations $u_\varepsilon \in W^{1, p}((0, T) \times \mathbb{T}^d)$ (`SobolevGraph d T p`) into `HasAnisotropicBV` and identifies their BV time traces with `initialTrace` and `terminalTrace` from `AnalysisBase.Sobolev.CylinderTraceTheorem`.
     - **Anisotropic compactness and weak-$\ast$ derivative closure (`anisotropic_compactness`, `cylinder_l1_compactness`, `weakStar_derivative_limit`, B4.1–B4.4; `step:compactness`, `gap:bv-compactness`, `main.tex:2047–2068`):** from uniform bounds on $\|u_n\|_{L^1}$, $\|D_x u_n\|_{L^p}$ ($1 < p < \infty$), and $|\partial_t u_n|((0, T) \times \mathbb{T}^d) \le C$, extracts a subsequence with $u_{n_k} \to u$ strongly in $L^1((0, T) \times \mathbb{T}^d)$, $D_x u_{n_k} \rightharpoonup D_x u$ weakly in $L^p$, and $\partial_t u_{n_k} \stackrel{\ast}{\rightharpoonup} \partial_t u$ weakly-$\ast$ on interior cylinder tests, preserving `HasAnisotropicBV`.
     - **Radon–Nikodym sign preservation (`positive_density_of_domination`, B4.4b; `main.tex:2063–2068`):** deduces $0 \le \frac{d\nu}{d\lambda} - \frac{d\mu}{d\lambda}$ $\lambda$-a.e. when a positive finite measure $\nu$ dominates a signed measure $\mu$ on nonnegative interior cylinder test functions.
     - **BV time traces, temporal Green formula, and endpoint defect passage to the limit (`time_trace`, `time_green`, `bv_time_trace_green`, `endpoint_defect_limit`, B3.1–B3.3; `gap:bv-trace-green`, `main.tex:2082–2097`):** constructs $u(0, \cdot), u(T, \cdot) \in L^1(\mathbb{T}^d)$, proves the cylinder time integration-by-parts formula against all `φ : C1PeriodicTest d`, and decomposes the closed-cylinder defect limit measure into interior time derivative $\mu$ plus nonnegative boundary defect measures $\nu_0, \nu_T$ on $\{0\} \times \mathbb{T}^d$ and $\{T\} \times \mathbb{T}^d$.

3. **Stage 5 — Weak Solutions Are Strong (`weak.is.strong`, `main.tex:373–378`, proof at `main.tex:2144–2865`):**
   - Consumes **B3** (`time_trace`, `time_green`, `time_trace_mono`, and forward jump / trace inequality when $(\partial_t u)^{\mathrm{sing}} \ge 0$, `gap:bv-order-trace`, `main.tex:2728–2745`) together with **B6** (one-sided time extension and mollification on the cylinder, `gap:bv-extension`, `gap:bv-mollifier`, `main.tex:2291–2392`). Stage 5 does **not** need B4 or B7.

4. **Stage 6 — Existence of a Maximal Strong Subsolution (`maximal-u-exists`, item I, `main.tex:403–415`, proof at `main.tex:2866–3344`):**
   - Consumes **B7** and **B3.4**:
     - **Anisotropic maximum chain rule (`max_chain`, B7.2; `lem:bv-chain`, `cor:bv-chain`, `main.tex:1373–1439`; `max-of-subsolutions`, `main.tex:3204–3255`):** for $u, v$ satisfying `HasAnisotropicBV`, $\max(u, v)$ satisfies `HasAnisotropicBV` with a **common Borel density** $h : \mathbb{R} \times \mathbb{T}^d \to [0, 1]$ scaling both the spatial weak gradient and the time derivative measure, with $h = 1$ $\lambda$-a.e. on $\{u > v\}$ and $h = 0$ $\lambda$-a.e. on $\{u < v\}$.
     - **Locality of spatial weak gradient and absolutely continuous time derivative (`ac_derivative_locality`, B7.3; `gap:bv-locality`, `main.tex:3176–3183`, `3317–3324`):** on any measurable set $S$ where $u = v$ $\lambda$-a.e., $D_x u = D_x v$ and $(\partial_t u)^{\mathrm{ac}} = (\partial_t v)^{\mathrm{ac}}$ $\lambda$-a.e. on $S$.
     - **Product rule with a smooth time-dependent weight (`smooth_time_mul_anisotropic`, B7.4; `gap:bv-smooth-product`, `main.tex:3122–3124`).**
     - **Trace monotonicity and trace of a pointwise maximum (`time_trace_mono`, `max_time_traces`, B3.4; `gap:bv-order-trace`, `main.tex:3033`, `3086`, `3150`, `3249`).**

### 1.2 Gomes–Ricciardi (`GomesRicciardi2026`, `final_version.tex`, `paper_registry/analysis/GomesRicciardi2026-graph.md`, `paper_registry/ROADMAP.md`)

Gomes and Ricciardi study the variational dual and primal relaxed problems on bounded space-time cylinders $(0, T) \times \Omega \subset \mathbb{R}^{d+1}$ (with $\Omega = (0, 1)^d$ or a bounded Lipschitz domain):

1. **Section 4 (`duality`, `final_version.tex:1108`):** uses Fenchel–Rockafellar duality (`GR-FENCHEL-ROCKAFELLAR`) and signed Riesz representation (`GR-SIGNED-RIESZ`); needs **no BV**.
2. **Section 5 (`var3`, `final_version.tex:1300`; `thm:duality`, `final_version.tex:1334`; `lem:regularization`, `final_version.tex:1345`) and Section 6 (`pro:ex_relax`, `final_version.tex:1846`):**
   - Consumes the non-periodic Euclidean space-time anisotropic BV class `AnisotropicBV` (`HasBVGradient` + `HasSpatialDensity` on $\Omega_{\mathrm{cyl}} \subset \mathbb{R}^{d+1}$, `gap:BV`, `final_version.tex:780–818`, `1301–1313`), BV time traces at $t = 0, T$ and time integration by parts (`gap:BV-trace`, `final_version.tex:1313`, `1773–1779`, `1974–1977`), bounded-domain BV compactness (`gap:BV-compactness`, `final_version.tex:1935–1942`, B5), and cubic-boundary reflection plus mollification (`gap:extension`, `final_version.tex:1357–1428`, B8 + `BOX-REFLECTION`).
3. **Section 8 (`uniq_var3`, `final_version.tex:2276`; `u:max-subsolution`, `final_version.tex:2310–2325`):**
   - Consumes the BV maximum rule (`maximum_chain` / `max_chain`, B7.2, `gap:maximum`, `final_version.tex:2314–2325`) and trace order preservation (`time_trace_mono`, B3.4) to show that $\max(u_1, u_2)$ of two relaxed subsolutions remains a subsolution.

---

## 2. What Mathlib, `lean/`, and Read-Only Siblings Already Have

All declaration names and file locations below were confirmed by searching `.lake/packages/mathlib`, `lean/`, and `~/WorkLocal/lean4mfg/delegated/`.

### 2.1 Pinned Mathlib (`.lake/packages/mathlib`)

- **Vector and signed measures (`Mathlib/MeasureTheory/VectorMeasure/`):**
  - `MeasureTheory.VectorMeasure`, `MeasureTheory.SignedMeasure` (`Basic.lean:64, 73`).
  - `MeasureTheory.VectorMeasure.variation` (`Variation/Basic.lean:154`), `variation_add_le`, `variation_sub_le` (`Variation/Basic.lean:303, 311`), `norm_measure_le_variation` (`Variation/Basic.lean:245`), `norm_integral_le_of_norm_le_const` (`Integral.lean:774`).
  - `MeasureTheory.VectorMeasure.mapRange` (`Basic.lean:456`): pushes a `VectorMeasure α M` forward along a continuous additive homomorphism `M →+ N` (used to extract coordinate `SignedMeasure`s from `VectorMeasure (E d) (E d)`).
  - `MeasureTheory.Measure.withDensityᵥ` (`WithDensityVec.lean:81`): signed/vector measure with integrable density; `integral_withDensityᵥ` (`Integral.lean:511`), `variation_withDensityᵥ` (`WithDensityVec.lean:366`).
  - `MeasureTheory.SignedMeasure.toJordanDecomposition`, `JordanDecomposition.posPart`, `JordanDecomposition.negPart`, `totalVariation` (`Decomposition/Jordan.lean:66, 290, 298`).
  - `MeasureTheory.SignedMeasure.rnDeriv`, `singularPart`, `integrable_rnDeriv`, `singularPart_add_withDensity_rnDeriv_eq`, `mutuallySingular_singularPart`, `eq_singularPart`, `eq_rnDeriv` (`Decomposition/Lebesgue.lean:142, 173, 187, 293, 360`).
- **One-dimensional BV (`Mathlib/Analysis/BoundedVariation.lean`):**
  - `eVariationOn`, `BoundedVariationOn`, `LocallyBoundedVariationOn` (`BoundedVariation.lean:76, 174, 180`).
  - `BoundedVariationOn.ae_differentiableAt` (`Mathlib/MeasureTheory/Function/LocallyIntegrable.lean`).

### 2.2 Reviewed Specifications and Production Modules in `lean/`

- **Periodic torus domain (`lean/AnalysisBase/Spec/Domains/Torus.lean`, namespace `AnalysisBase.Domains`):**
  - `torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d))` (`Spec/Domains/Torus.lean:24`).
  - `torusQuotient (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d)` (`Spec/Domains/Torus.lean:47`).
  - `torusSection (d : ℕ) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d)` (`Spec/Domains/Torus.lean:51`).
- **Cylinder Sobolev specification (`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`, namespace `AnalysisBase.Sobolev.Cylinder`, Decision D3):**
  - `cylinderMeasure (d : ℕ) (T : ℝ) : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Ioo 0 T)).prod (torusMeasure d)` (line 26).
  - `CylinderLp (d : ℕ) (T : ℝ) (p : ℝ≥0∞) := Lp ℝ p (cylinderMeasure d T)` (line 30).
  - `C1PeriodicTest (d : ℕ)` (line 34), with coercion to `ℝ × EuclideanSpace ℝ (Fin d) → ℝ`, quotient descent `φ.toCylinder : ℝ × UnitAddTorus (Fin d) → ℝ` (line 69), derivatives `φ.timeDeriv` (line 80) and `φ.spaceDeriv (i : Fin d)` (line 91), and time-support predicates `φ.VanishesAt (s : ℝ)` (line 103) and `φ.InteriorTime (T : ℝ)` (line 108).
  - `HasWeakTimeDeriv {d : ℕ} {T : ℝ} (f g : ℝ × UnitAddTorus (Fin d) → ℝ) : Prop` (line 115).
  - `HasWeakSpaceDeriv {d : ℕ} {T : ℝ} (i : Fin d) (f g : ℝ × UnitAddTorus (Fin d) → ℝ) : Prop` (line 125).
  - `Jet`, `weakGraph`, `SobolevGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞)` (lines 135–176).
- **Cylinder Sobolev trace and lattice modules (`lean/AnalysisBase/Sobolev/`):**
  - `SpatialLp (d : ℕ) (p : ℝ≥0∞) := Lp ℝ p (torusMeasure d)` and `IsTimeRepresentative` (`CylinderTrace.lean:45, 50`).
  - `sobolevTimeRep`, `isTimeRepresentative_sobolevTimeRep`, `sliceTrace`, `terminalTrace`, `initialTrace`, `sliceTrace_ae_eq`, `terminalTrace_ae_eq`, `initialTrace_ae_eq`, and Sobolev Green formulas (`CylinderTraceTheorem.lean:58–235, 420–643`).
  - `hasWeakSpaceDeriv_posPart`, `hasWeakSpaceDeriv_abs`, `hasWeakSpaceDeriv_max`, `hasWeakSpaceDeriv_min`, `hasWeakTimeDeriv_max` (`TorusLattice.lean`).
- **Euclidean BV specification and examples (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`, `lean/AnalysisBase/BoundedVariation/Examples.lean`, namespace `AnalysisBase.BoundedVariation`, Decision D4):**
  - `E (d : ℕ) := EuclideanSpace ℝ (Fin d)` (line 23).
  - `coordDeriv`, `div`, `ScalarTest d Ω`, `UnitField d Ω` (lines 26–46).
  - `variation {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : ℝ≥0∞` (line 49).
  - `MemBV {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop` (line 53).
  - `HasBVGradient {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) (D : VectorMeasure (E d) (E d)) : Prop` (line 57) — note that Decision D4 uses `D : VectorMeasure (E d) (E d)` rather than the earlier `Fin d → SignedMeasure (E d)` draft in `docs/BV_PLAN.md`.
  - Concrete Euclidean examples proved in `BoundedVariation/Examples.lean`: `hasBVGradient_const`, `hasBVGradient_linear`, `hasBVGradient_stepInterval`, `not_memBV_inv_Ioo`, `hasBVGradient_congr_ae`.

### 2.3 Read-Only Sibling Branches (`~/WorkLocal/lean4mfg/delegated/`)

- **`BV-B0` (`lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean`, `docs/proposals/BV-B0.md`):**
  - Proves all 12 derivative-interface theorems on `Spec/BoundedVariation/Basic.lean`: `memBV_iff_gradient`, `variation_le_gradient_mass`, `memBV_of_hasBVGradient`, `gradient_unique_mass`, `gradient_unique`, `variation_congr_ae`, `memBV_congr_ae`, `hasBVGradient_congr_ae`, `signedMeasure_decomposition`, `signedMeasure_decomposition_unique`, `signedMeasure_decomposition_null`, and `HasBVGradient.coord_decomposition`.
  - In particular, `HasBVGradient.coord_decomposition` extracts the $i$-th coordinate signed measure of `D : VectorMeasure (E d) (E d)` via `D.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous`.
- **`BV-B1` (`lean/AnalysisBase/BoundedVariation/VariationDensity.lean`, `docs/proposals/BV-B1.md`):**
  - Proves `variation_lowerSemicontinuous`, `variation_le_lintegral_fderiv`, and `smooth_L1_approximation`; states `smooth_strict_approximation` and `variation_eq_lintegral_fderiv`.
- **`BV-B2` (`lean/AnalysisBase/BoundedVariation/OneDimSlice.lean`, `docs/proposals/BV-B2.md`):**
  - Proves the 1D interval BV bridge (`interval_derivative_of_monotone_rightContinuous`, `hasBVGradient_Ioo_of_locallyBoundedVariationOn_rightContinuous`, `interval_variation_le_eVariationOn`, `hasBVGradient_Ioo_of_deriv`, `memBV_Ioo_of_deriv`) and states the 1D characterization `interval_derivative_iff_normalized` and cylinder Fubini slice decomposition `spatial_weakDeriv_sections`, `time_measure_sections`.
- **`BOX-REFLECTION` (`lean/AnalysisBase/Sobolev/BoxReflection.lean`):**
  - Proves the 1D and $d$-dimensional unit-cube reflection operator `reflectCube`, its measure-preserving Jacobian bound (`measure_preimage_reflectCube_le`), $L^p$ boundedness (`eLpNorm_comp_reflectCube_le`, `integrable_comp_reflectCube`), and $C^1$ chain-rule preservation on strip neighborhoods (`hasFDerivAt_comp_reflectCube`, `contDiffOn_comp_reflectCube`).
- **`GU-STAGE4-PLAN` (`docs/GU_STAGE4_PLAN.md`):**
  - Restates the Stage 4 consumers in `namespace AnalysisBase.Papers.GomesUcer2026.Stage4Plan` (`GUStage4Limit`), defining `openCylinder`, `closedCylinder`, `HasAnisotropicBV`, and `HasTimeTraces` directly against `Spec/Sobolev/Cylinder.lean`, and specifying Packets B (`sobolev_to_anisotropic`, `bv_time_trace_green`, `endpoint_defect_limit`) and C (`anisotropic_compactness`, `positive_density_of_domination`).

---

## 3. Proposed Exact Lean 4 Statements

### 3.1 Definition Approval Order for the Owner

To unblock Batches B3–B8 and the paper proof graphs in dependency order, the owner's review and approval are needed in the following sequence:

1. **Step 1 — Review Decision D4 (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`):**
   - `Spec/BoundedVariation/Basic.lean` is already in `lean/AnalysisBase/Spec/` (`E`, `coordDeriv`, `div`, `ScalarTest`, `UnitField`, `variation`, `MemBV`, `HasBVGradient`), and `BoundedVariation/Examples.lean` + `BV-B0` validate its behaviour. Recording its vault notes and owner review unblocks landing `BV-B0`, `BV-B1`, `BV-B2`, and the Euclidean maximum rule in B7.
2. **Step 2 — Promote Decision L1 (`SpatialLp`, `IsTimeRepresentative`, `sobolevTimeRep`, `sliceTrace`, `initialTrace`, `terminalTrace`) to `Spec/` or `Interface/`:**
   - These definitions and their behaviour checks are already proved without `sorry` in `lean/AnalysisBase/Sobolev/CylinderTrace.lean` and `CylinderTraceTheorem.lean`. Exposing `SpatialLp`, `initialTrace`, and `terminalTrace` in `Spec/Sobolev/CylinderTrace.lean` (or `Interface/Sobolev.lean`) is required before the Sobolev-to-BV trace agreement theorem `sobolev_to_anisotropic` (B3.5) can be stated as a challenge on `main`.
3. **Step 3 — Approve Decision L2 (`lean/AnalysisBase/Spec/BoundedVariation/Cylinder.lean`):**
   - Add the anisotropic cylinder BV specification file `lean/AnalysisBase/Spec/BoundedVariation/Cylinder.lean` containing:
     - **Core periodic cylinder predicates (needed immediately by B3, B4, B6, B7 and Gomes–Üçer Stages 4–6):** `openCylinder`, `closedCylinder`, `HasAnisotropicBV`, `HasTimeTraces`, and `scaleSigned`.
     - **Euclidean cell and non-periodic space-time bridges (connecting L2 to D4 as a subclass of space-time BV, and needed by Gomes–Ricciardi Sections 5–8):** `coordSignedMeasure`, `euclideanCylinderCell`, `cellLift`, `HasSpatialDensity`, and `AnisotropicBV`.
   - Approve together with the concrete behaviour check examples in §3.3 below (`lean/AnalysisBase/BoundedVariation/CylinderExamples.lean`).

*(Note: `LipschitzBoundary` from `docs/BV_PLAN.md` §2.5 is **not** needed for B3, B4, B6, B7, or Gomes–Üçer; it is only needed if general Lipschitz-domain Euclidean compactness in B5 is scheduled outside the unit cube $(0, 1)^d$.)*

---

### 3.2 Restated Anisotropic Cylinder Definitions (`Spec/BoundedVariation/Cylinder.lean`)

All declarations below compile in the following context:

```lean
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Interface.Domains
import AnalysisBase.Sobolev.CylinderTraceTheorem
import AnalysisBase.Sobolev.TorusLattice

open MeasureTheory Set Filter
open AnalysisBase.Domains
open AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTrace
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation.Cylinder

noncomputable section
```

#### Mathematical description of the restated definitions

- **`openCylinder d T` and `closedCylinder d T`:** the open cylinder $(0, T) \times \mathbb{T}^d$ and closed cylinder $[0, T] \times \mathbb{T}^d$ inside $\mathbb{R} \times \mathbb{T}^d$.
- **`HasAnisotropicBV T u g μ`:** on $(0, T) \times \mathbb{T}^d$ ($T > 0$), $u \in L^1(\lambda)$ and $g \in L^1(\lambda; \mathbb{R}^d)$ with $\lambda = \text{cylinderMeasure } d\ T$, $\mu$ is a finite signed Radon measure on $\mathbb{R} \times \mathbb{T}^d$ with zero total variation outside $(0, T) \times \mathbb{T}^d$ (`μ.variation (openCylinder d T)ᶜ = 0`), $\mu$ represents $\partial_t u$ against every interior periodic test $\varphi \in C^1_c((0, T) \times \mathbb{T}^d)$ (`φ : C1PeriodicTest d` with `φ.InteriorTime T`), and each spatial coordinate $g_i$ is the weak spatial derivative $\partial_{x_i} u$ in the exact sense of `Spec.Sobolev.Cylinder.HasWeakSpaceDeriv (T := T) i u (fun z => g z i)`.
  - Reusing `HasWeakSpaceDeriv` from `Spec/Sobolev/Cylinder.lean` makes the spatial derivative interface identical between `SobolevGraph` and `HasAnisotropicBV`, and matches `GUStage4Limit.HasAnisotropicBV` in `docs/GU_STAGE4_PLAN.md` §5.3 character-for-character.
- **`HasTimeTraces T u u0 uT`:** $T > 0$, $u_0, u_T \in L^1(\mathbb{T}^d)$, and the short-time slice averages of $|u(t, x) - u_0(x)|\,|\varphi(t, x)|$ on $(0, h) \times \mathbb{T}^d$ (for $\varphi$ vanishing for $t \ge T$) and of $|u(t, x) - u_T(x)|\,|\varphi(t, x)|$ on $(T - h, T) \times \mathbb{T}^d$ (for $\varphi$ vanishing for $t \le 0$) converge to $0$ as $h \to 0^+$.
- **`scaleSigned μ h`:** scales a signed measure $\mu$ by a Borel function $h$ via its Jordan decomposition $\mu^+.\text{withDensityᵥ } h - \mu^-.\text{withDensityᵥ } h$.
- **`coordSignedMeasure D i`, `euclideanCylinderCell d T`, `cellLift u`, `HasSpatialDensity Ω D g`, `AnisotropicBV Ω u`:** express anisotropic cylinder BV as a subclass of ordinary Euclidean space-time BV (`Spec/BoundedVariation/Basic.HasBVGradient`), both on the lifted periodic cell $(0, T) \times (0, 1)^d \subset \mathbb{R}^{d+1}$ and on general open subsets $\Omega \subset \mathbb{R}^{d+1}$ for Gomes–Ricciardi.

```lean
/-- The open time-periodic cylinder `(0, T) × 𝕋^d` inside `ℝ × 𝕋^d`. -/
def openCylinder (d : ℕ) (T : ℝ) : Set (ℝ × UnitAddTorus (Fin d)) :=
  Ioo 0 T ×ˢ univ

/-- The closed time-periodic cylinder `[0, T] × 𝕋^d` inside `ℝ × 𝕋^d`. -/
def closedCylinder (d : ℕ) (T : ℝ) : Set (ℝ × UnitAddTorus (Fin d)) :=
  Icc 0 T ×ˢ univ

/-- Anisotropic cylinder BV regularity on `(0, T) × 𝕋^d`:
`u ∈ L¹((0, T) × 𝕋^d)` has integrable spatial weak gradient `g ∈ L¹((0, T) × 𝕋^d; ℝ^d)` in the
sense of `Spec.Sobolev.Cylinder.HasWeakSpaceDeriv` and finite Radon time derivative measure `μ`
concentrated on `openCylinder d T`. -/
def HasAnisotropicBV {d : ℕ} (T : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) : Prop :=
  0 < T ∧ Integrable u (cylinderMeasure d T) ∧
    Integrable g (cylinderMeasure d T) ∧ μ.variation (openCylinder d T)ᶜ = 0 ∧
    (∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      μ.Integrable φ.toCylinder ∧
      Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
      (∫ᵛ z, φ.toCylinder z ∂•μ) =
        -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) ∧
    ∀ i : Fin d, HasWeakSpaceDeriv (T := T) i u (fun z => g z i)

/-- Initial and terminal spatial traces `u0, uT ∈ L¹(𝕋^d)` for a cylinder function `u`, defined
by testing against smooth time-periodic functions vanishing near the opposite time boundary,
matching `docs/BV_PLAN.md` §7.2 and `docs/GU_STAGE4_PLAN.md` §5.3. -/
def HasTimeTraces {d : ℕ} (T : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ)
    (u0 uT : UnitAddTorus (Fin d) → ℝ) : Prop :=
  0 < T ∧ Integrable u0 (torusMeasure d) ∧ Integrable uT (torusMeasure d) ∧
    (∀ φ : C1PeriodicTest d,
      (∀ t ≥ T, ∀ x, φ (t, x) = 0) →
        Filter.Tendsto
          (fun h : ℝ =>
            h⁻¹ * ∫ z in Ioo 0 h ×ˢ (univ : Set (UnitAddTorus (Fin d))),
              |u z - u0 z.2| * |φ.toCylinder z| ∂cylinderMeasure d T)
          (𝓝[>] 0) (𝓝 0)) ∧
    (∀ φ : C1PeriodicTest d,
      (∀ t ≤ 0, ∀ x, φ (t, x) = 0) →
        Filter.Tendsto
          (fun h : ℝ =>
            h⁻¹ * ∫ z in Ioo (T - h) T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
              |u z - uT z.2| * |φ.toCylinder z| ∂cylinderMeasure d T)
          (𝓝[>] 0) (𝓝 0))

/-- Scaling a signed measure `μ` by a measurable function `h` via its Jordan decomposition,
matching `CylinderPlan.scaleSigned` in `docs/BV_PLAN.md` §7.2. -/
def scaleSigned {α : Type*} [MeasurableSpace α]
    (μ : SignedMeasure α) (h : α → ℝ) : SignedMeasure α :=
  μ.toJordanDecomposition.posPart.withDensityᵥ h -
    μ.toJordanDecomposition.negPart.withDensityᵥ h

/-- The `i`-th coordinate signed measure of a Euclidean vector measure `D`, matching
`HasBVGradient.coord_decomposition` in `BV-B0`. -/
def coordSignedMeasure {d : ℕ} (D : VectorMeasure (E d) (E d)) (i : Fin d) :
    SignedMeasure (E d) :=
  D.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous

/-- The open Euclidean space-time fundamental cell `(0, T) × (0, 1)^d ⊆ ℝ^(d + 1)`, indexed with
time at coordinate `0 : Fin (d + 1)` and space at `Fin.succ i`. -/
def euclideanCylinderCell (d : ℕ) (T : ℝ) : Set (E (d + 1)) :=
  {x | x 0 ∈ Ioo 0 T ∧ ∀ i : Fin d, x i.succ ∈ Ioo (0 : ℝ) 1}

/-- Lift of a function on `ℝ × 𝕋^d` to Euclidean space-time `E (d + 1)` via `torusQuotient`. -/
def cellLift {d : ℕ} (u : ℝ × UnitAddTorus (Fin d) → ℝ) (x : E (d + 1)) : ℝ :=
  u (x 0, torusQuotient d ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x i.succ)))

/-- Non-periodic Euclidean space-time specialization of `Spec.BoundedVariation.HasBVGradient`:
on `Ω ⊆ E (d + 1)`, the spatial components `i.succ` of the vector-valued distributional gradient
`D` are absolutely continuous with respect to Lebesgue measure with density `g`. -/
def HasSpatialDensity {d : ℕ} (Ω : Set (E (d + 1)))
    (D : VectorMeasure (E (d + 1)) (E (d + 1)))
    (g : E (d + 1) → E d) : Prop :=
  IntegrableOn g Ω volume ∧
    ∀ i : Fin d,
      coordSignedMeasure D i.succ = (volume.restrict Ω).withDensityᵥ (fun x => g x i)

/-- Non-periodic anisotropic BV predicate on an open subset `Ω ⊆ E (d + 1)` (used in
Gomes–Ricciardi): `u` belongs to Euclidean `BV(Ω)` with integrable spatial gradient density `g`
and Radon time derivative measure `coordSignedMeasure D 0`. -/
def AnisotropicBV {d : ℕ} (Ω : Set (E (d + 1))) (u : E (d + 1) → ℝ) : Prop :=
  ∃ (D : VectorMeasure (E (d + 1)) (E (d + 1))) (g : E (d + 1) → E d),
    HasBVGradient Ω u D ∧ HasSpatialDensity Ω D g
```

---

### 3.3 Concrete Lean Behaviour Check Examples (§2.4 of `docs/BV_PLAN.md`)

Section 2.4 of `docs/BV_PLAN.md` requires proving concrete sanity checks before building B3–B8 on top of `HasAnisotropicBV` and `HasTimeTraces` (following the pattern of `lean/AnalysisBase/BoundedVariation/Examples.lean`):

1. **Zero function (`hasAnisotropicBV_zero`, `hasTimeTraces_zero`):** $u = 0$ on $(0, T) \times \mathbb{T}^d$ ($T > 0$) has spatial gradient $g = 0$, time derivative measure $\mu = 0$, and traces $u_0 = 0, u_T = 0$.
2. **Pure time ramp and normalization (`cylinderMeasure_univ`, `hasAnisotropicBV_time`, `hasTimeTraces_time`):** $\lambda(\mathbb{R} \times \mathbb{T}^d) = T$, and $u(t, x) = t$ on $(0, T) \times \mathbb{T}^d$ ($T > 0$) has $g = 0$, $\mu = \lambda.\text{withDensityᵥ } 1$, initial trace $0$, and terminal trace $T$.
3. **Temporal step function (`hasAnisotropicBV_timeStep`, `hasTimeTraces_timeStep`):** $u(t, x) = \mathbf{1}_{(c, \infty)}(t)$ for $0 < c < T$ has $g = 0$, time derivative measure $(\delta_c \otimes \mathrm{Haar}_{\mathbb{T}^d}).\text{withDensityᵥ } 1$, initial trace $0$, and terminal trace $1$.
4. **Almost-everywhere invariance (`hasAnisotropicBV_congr_ae`, `hasTimeTraces_congr_ae`):** modifying $u$ or $g$ on a $\lambda$-null set (in particular at $t = 0$, $t = T$, or a single interior time slice $\{c\} \times \mathbb{T}^d$) preserves `HasAnisotropicBV` and `HasTimeTraces`; modifying $u_0, u_T$ on a $\mathrm{Haar}_{\mathbb{T}^d}$-null set preserves `HasTimeTraces`.
5. **Derivative uniqueness (`anisotropic_grad_time_unique`):** if `HasAnisotropicBV T u g₁ μ₁` and `HasAnisotropicBV T u g₂ μ₂`, then $g_1 = g_2$ $\lambda$-a.e. and $\mu_1 = \mu_2$ globally on $\mathbb{R} \times \mathbb{T}^d$ (confirming that `μ.variation (openCylinder d T)ᶜ = 0` rules out boundary/exterior atoms).
6. **Smooth periodic functions have no spatial seam jump (`hasAnisotropicBV_c1PeriodicTest`, `hasTimeTraces_c1PeriodicTest`):** any $\varphi \in \text{C1PeriodicTest } d$ satisfies `HasAnisotropicBV` with classical spatial gradient $\nabla_x \varphi$ and time derivative $\partial_t \varphi\,\lambda$, and has traces $\varphi(0, \cdot)$ and $\varphi(T, \cdot)$.
7. **Subclass bridge to D4 Euclidean `MemBV` (`anisotropic_memBV_cell`) and unweighted slice-average characterization (`hasTimeTraces_iff_sliceAverage`):** every `HasAnisotropicBV` function lifts via `cellLift` to a Euclidean `MemBV` function on the open cell $(0, T) \times (0, 1)^d$ with variation bounded by $|\mu|(\mathrm{univ}) + \int \|g\|\,d\lambda$; and `HasTimeTraces` is equivalent to unweighted $L^1(\mathbb{T}^d)$ slice-average convergence at $t = 0^+$ and $t = T^-$.

```lean
/-- Equivalence of `HasTimeTraces` with unweighted `L¹(𝕋^d)` slice-average convergence at `t = 0⁺`
and `t = T⁻` (since spatially constant time cutoffs belong to `C1PeriodicTest d`). -/
theorem hasTimeTraces_iff_sliceAverage {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {u0 uT : UnitAddTorus (Fin d) → ℝ} :
    HasTimeTraces T u u0 uT ↔
      0 < T ∧ Integrable u0 (torusMeasure d) ∧ Integrable uT (torusMeasure d) ∧
      Filter.Tendsto
        (fun h : ℝ =>
          h⁻¹ * ∫ z in Ioo 0 h ×ˢ (univ : Set (UnitAddTorus (Fin d))),
            |u z - u0 z.2| ∂cylinderMeasure d T)
        (𝓝[>] 0) (𝓝 0) ∧
      Filter.Tendsto
        (fun h : ℝ =>
          h⁻¹ * ∫ z in Ioo (T - h) T ×ˢ (univ : Set (UnitAddTorus (Fin d))),
            |u z - uT z.2| ∂cylinderMeasure d T)
        (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- Behaviour check 1a: `u = 0` on `(0, T) × 𝕋^d` satisfies `HasAnisotropicBV` with `g = 0`
and `μ = 0`. -/
theorem hasAnisotropicBV_zero {d : ℕ} {T : ℝ} (hT : 0 < T) :
    HasAnisotropicBV (d := d) T 0 0 0 := by
  sorry

/-- Behaviour check 1b: `u = 0` on `(0, T) × 𝕋^d` satisfies `HasTimeTraces` with `u0 = 0`
and `uT = 0`. -/
theorem hasTimeTraces_zero {d : ℕ} {T : ℝ} (hT : 0 < T) :
    HasTimeTraces (d := d) T 0 0 0 := by
  sorry

/-- Behaviour check 2a: the cylinder measure of `ℝ × 𝕋^d` is `ENNReal.ofReal T`. -/
theorem cylinderMeasure_univ (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    cylinderMeasure d T univ = ENNReal.ofReal T := by
  sorry

/-- Behaviour check 2b: `u(t, x) = t` on `(0, T) × 𝕋^d` satisfies `HasAnisotropicBV` with `g = 0`
and `μ = (cylinderMeasure d T).withDensityᵥ 1`. -/
theorem hasAnisotropicBV_time {d : ℕ} {T : ℝ} (hT : 0 < T) :
    HasAnisotropicBV (d := d) T (fun z => z.1) 0
      ((cylinderMeasure d T).withDensityᵥ (fun _ => (1 : ℝ))) := by
  sorry

/-- Behaviour check 2c: `u(t, x) = t` on `(0, T) × 𝕋^d` has initial trace `0` and terminal
trace `T`. -/
theorem hasTimeTraces_time {d : ℕ} {T : ℝ} (hT : 0 < T) :
    HasTimeTraces (d := d) T (fun z => z.1) (fun _ => 0) (fun _ => T) := by
  sorry

/-- Behaviour check 3a: a temporal Heaviside step `u(t, x) = if c < t then 1 else 0` (`0 < c < T`)
satisfies `HasAnisotropicBV` with `g = 0` and time derivative measure `(δ_c × torusMeasure d)`. -/
theorem hasAnisotropicBV_timeStep {d : ℕ} {T c : ℝ} (hc0 : 0 < c) (hcT : c < T) :
    HasAnisotropicBV (d := d) T (fun z => if c < z.1 then (1 : ℝ) else 0) 0
      (((Measure.dirac c).prod (torusMeasure d)).withDensityᵥ (fun _ => (1 : ℝ))) := by
  sorry

/-- Behaviour check 3b: the temporal step `u(t, x) = if c < t then 1 else 0` (`0 < c < T`) has
initial trace `0` and terminal trace `1`. -/
theorem hasTimeTraces_timeStep {d : ℕ} {T c : ℝ} (hc0 : 0 < c) (hcT : c < T) :
    HasTimeTraces (d := d) T (fun z => if c < z.1 then (1 : ℝ) else 0)
      (fun _ => 0) (fun _ => 1) := by
  sorry

/-- Behaviour check 4a: `HasAnisotropicBV` is invariant under `cylinderMeasure d T`-almost
everywhere modification of `u` and `g` (e.g., changing `u` at `t = 0`, `t = T`, or a single
interior time slice). -/
theorem hasAnisotropicBV_congr_ae {d : ℕ} {T : ℝ}
    {u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : u₁ =ᵐ[cylinderMeasure d T] u₂) (hg : g₁ =ᵐ[cylinderMeasure d T] g₂)
    (h₁ : HasAnisotropicBV T u₁ g₁ μ) :
    HasAnisotropicBV T u₂ g₂ μ := by
  sorry

/-- Behaviour check 4b: `HasTimeTraces` is invariant under `cylinderMeasure d T`-almost everywhere
modification of `u` and `torusMeasure d`-almost everywhere modification of `u0, uT`. -/
theorem hasTimeTraces_congr_ae {d : ℕ} {T : ℝ}
    {u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    {u0₁ u0₂ uT₁ uT₂ : UnitAddTorus (Fin d) → ℝ}
    (hu : u₁ =ᵐ[cylinderMeasure d T] u₂)
    (hu0 : u0₁ =ᵐ[torusMeasure d] u0₂) (huT : uT₁ =ᵐ[torusMeasure d] uT₂)
    (h₁ : HasTimeTraces T u₁ u0₁ uT₁) :
    HasTimeTraces T u₂ u0₂ uT₂ := by
  sorry

/-- Behaviour check 5: uniqueness of the spatial weak gradient `g` (up to `cylinderMeasure d T`-a.e.)
and the time derivative measure `μ` (rejected boundary/exterior atoms via
`μ.variation (openCylinder d T)ᶜ = 0`). -/
theorem anisotropic_grad_time_unique {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ₁ μ₂ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (h₁ : HasAnisotropicBV T u g₁ μ₁) (h₂ : HasAnisotropicBV T u g₂ μ₂) :
    g₁ =ᵐ[cylinderMeasure d T] g₂ ∧ μ₁ = μ₂ := by
  sorry

/-- Behaviour check 6a: a smooth periodic test function `φ : C1PeriodicTest d` has no spatial
seam jump across the fundamental domain boundary and satisfies `HasAnisotropicBV` with classical
spatial gradient and absolutely continuous time derivative measure. -/
theorem hasAnisotropicBV_c1PeriodicTest {d : ℕ} {T : ℝ} (hT : 0 < T) (φ : C1PeriodicTest d) :
    HasAnisotropicBV T φ.toCylinder
      (fun z => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => φ.spaceDeriv i z))
      ((cylinderMeasure d T).withDensityᵥ φ.timeDeriv) := by
  sorry

/-- Behaviour check 6b: a smooth periodic test function `φ : C1PeriodicTest d` has classical
initial and terminal traces `φ(0, ·)` and `φ(T, ·)`. -/
theorem hasTimeTraces_c1PeriodicTest {d : ℕ} {T : ℝ} (hT : 0 < T) (φ : C1PeriodicTest d) :
    HasTimeTraces T φ.toCylinder
      (fun x => φ.toCylinder (0, x)) (fun x => φ.toCylinder (T, x)) := by
  sorry

/-- Behaviour check 7: any `HasAnisotropicBV` function on the periodic cylinder lifts to a
Euclidean `MemBV` function on the open fundamental cell `(0, T) × (0, 1)^d`, with variation bounded
by the time total variation plus the `L¹` norm of the spatial gradient. -/
theorem anisotropic_memBV_cell {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ) :
    MemBV (euclideanCylinderCell d T) (cellLift u) ∧
      variation (euclideanCylinderCell d T) (cellLift u) ≤
        μ.variation univ + ENNReal.ofReal (∫ z, ‖g z‖ ∂cylinderMeasure d T) := by
  sorry
```

---

### 3.4 Restated Batch B3: Time Traces and Green Formula on the Cylinder

Batch B3 establishes existence, uniqueness, linearity, order/lattice compatibility, the cylinder temporal Green formula, endpoint defect decomposition, and agreement with Sobolev cylinder traces (`SobolevGraph d T p`).

#### Mathematical summary of B3 statements

- **`time_trace` (B3.1):** If `HasAnisotropicBV T u g μ`, then $u$ admits initial and terminal traces $a, b \in L^1(\mathbb{T}^d)$ satisfying `HasTimeTraces T u a b` and the trace norm bound
  $$\|a\|_{L^1(\mathbb{T}^d)} + \|b\|_{L^1(\mathbb{T}^d)} \le \frac{2}{T}\|u\|_{L^1((0, T) \times \mathbb{T}^d)} + 2\,|\mu|(\mathbb{R} \times \mathbb{T}^d).$$
- **`time_trace_unique`, `time_trace_add`, `time_trace_smul` (B3.2):** Initial and terminal traces are unique up to `torusMeasure d`-a.e. equality and are linear in $u$.
- **`time_green`, `bv_time_trace_green`, and `endpoint_defect_limit` (B3.3 + GU Stage 4 Packet B):** For every `φ : C1PeriodicTest d` (without requiring `φ.InteriorTime T`),
  $$\int_{(0, T) \times \mathbb{T}^d} \varphi\,d\mu + \int_{(0, T) \times \mathbb{T}^d} u\,\partial_t \varphi\,d\lambda = \int_{\mathbb{T}^d} b(x)\varphi(T, x)\,dx - \int_{\mathbb{T}^d} a(x)\varphi(0, x)\,dx.$$
  Moreover, when a positive finite measure $\nu$ on the closed cylinder $[0, T] \times \mathbb{T}^d$ dominates the boundary defect plus interior time derivative pairing against nonnegative tests $\varphi \ge 0$, the endpoint defects $(u_0^{\text{data}} - u_0)$ and $(u_T - u_T^{\text{data}})$ are represented by nonnegative finite measures $\nu_0, \nu_T$ on $\mathbb{T}^d$ with $\nu_0(\mathbb{T}^d) + \nu_T(\mathbb{T}^d) + |\mu|((0, T) \times \mathbb{T}^d) \le \nu([0, T] \times \mathbb{T}^d)$.
- **`time_trace_mono` and `max_time_traces` (B3.4):** If $u \le v$ $\lambda$-a.e., then $u_0 \le v_0$ and $u_T \le v_T$ $\mathrm{Haar}_{\mathbb{T}^d}$-a.e.; and the traces of $\max(u, v)$ are $\max(u_0, v_0)$ and $\max(u_T, v_T)$.
- **`sobolev_to_anisotropic` (B3.5):** Every $u \in \text{SobolevGraph } d\ T\ p$ ($1 \le p \le \infty$, $T > 0$) satisfies `HasAnisotropicBV` with its weak spatial gradient and absolutely continuous time derivative $(\partial_t u)\,\lambda$, and satisfies `HasTimeTraces` with `initialTrace hT p u` and `terminalTrace hT p u`.

```lean
/-- B3.1: Existence and `L¹(𝕋^d)` norm estimate of initial and terminal traces for any
anisotropic cylinder BV function. -/
theorem time_trace {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ) :
    ∃ a b : UnitAddTorus (Fin d) → ℝ,
      HasTimeTraces T u a b ∧
      (∫ x, |a x| ∂torusMeasure d) + (∫ x, |b x| ∂torusMeasure d) ≤
        2 / T * (∫ z, |u z| ∂cylinderMeasure d T) + 2 * (μ.variation univ).toReal := by
  sorry

/-- B3.2a: Uniqueness of initial and terminal traces up to `torusMeasure d`-almost everywhere
equality. -/
theorem time_trace_unique {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {a₁ b₁ a₂ b₂ : UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasTimeTraces T u a₁ b₁) (h₂ : HasTimeTraces T u a₂ b₂) :
    a₁ =ᵐ[torusMeasure d] a₂ ∧ b₁ =ᵐ[torusMeasure d] b₂ := by
  sorry

/-- B3.2b: Additivity of `HasTimeTraces`. -/
theorem time_trace_add {d : ℕ} {T : ℝ}
    {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
    {u0 uT v0 vT : UnitAddTorus (Fin d) → ℝ}
    (hu : HasTimeTraces T u u0 uT) (hv : HasTimeTraces T v v0 vT) :
    HasTimeTraces T (u + v) (u0 + v0) (uT + vT) := by
  sorry

/-- B3.2c: Scalar-multiplication compatibility of `HasTimeTraces`. -/
theorem time_trace_smul {d : ℕ} {T : ℝ} (c : ℝ)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {u0 uT : UnitAddTorus (Fin d) → ℝ}
    (hu : HasTimeTraces T u u0 uT) :
    HasTimeTraces T (c • u) (c • u0) (c • uT) := by
  sorry

/-- B3.3a: Temporal Green / integration-by-parts formula on `[0, T] × 𝕋^d` against every
`φ : C1PeriodicTest d`. -/
theorem time_green {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {a b : UnitAddTorus (Fin d) → ℝ}
    (hu : HasAnisotropicBV T u g μ) (htr : HasTimeTraces T u a b)
    (φ : C1PeriodicTest d) :
    μ.Integrable φ.toCylinder ∧
    Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
    Integrable (fun x => b x * φ.toCylinder (T, x)) (torusMeasure d) ∧
    Integrable (fun x => a x * φ.toCylinder (0, x)) (torusMeasure d) ∧
    (∫ᵛ z, φ.toCylinder z ∂•μ) + (∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T) =
      (∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d) -
        (∫ x, a x * φ.toCylinder (0, x) ∂torusMeasure d) := by
  sorry

/-- B3.3b (GU Stage 4 Packet B combined consumer): existence of traces together with the temporal
Green formula. -/
theorem bv_time_trace_green {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ) :
    ∃ u0 uT : UnitAddTorus (Fin d) → ℝ,
      HasTimeTraces T u u0 uT ∧
      ∀ φ : C1PeriodicTest d,
        μ.Integrable φ.toCylinder ∧
        Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
        (∫ᵛ z, φ.toCylinder z ∂•μ) + (∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T) =
          (∫ x, uT x * φ.toCylinder (T, x) ∂torusMeasure d) -
            (∫ x, u0 x * φ.toCylinder (0, x) ∂torusMeasure d) := by
  sorry

/-- B3.3c (GU Stage 4 Packet B endpoint defect limit): when the signed time derivative measures on
the open cylinder are dominated by measures whose extensions to the closed cylinder converge
weakly-* with total mass bounded by `C`, the endpoint trace defects `(u_T - uT_data)` and
`(u0_data - u_0)` are dominated by nonnegative boundary defect measures of total mass at most `C`. -/
theorem endpoint_defect_limit {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    {u0 uT u0_data uT_data : UnitAddTorus (Fin d) → ℝ}
    (hu : HasAnisotropicBV T u g μ) (htr : HasTimeTraces T u u0 uT)
    (hu0_int : Integrable u0_data (torusMeasure d))
    (huT_int : Integrable uT_data (torusMeasure d))
    (ν : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure ν]
    (hν_supp : ν (closedCylinder d T)ᶜ = 0)
    (h_closed_le : ∀ φ : C1PeriodicTest d, (∀ z ∈ closedCylinder d T, 0 ≤ φ.toCylinder z) →
      (∫ x, (uT x - uT_data x) * φ.toCylinder (T, x) ∂torusMeasure d) +
        (∫ x, (u0_data x - u0 x) * φ.toCylinder (0, x) ∂torusMeasure d) -
        (∫ᵛ z, φ.toCylinder z ∂•μ) ≤
        ∫ z, φ.toCylinder z ∂ν) :
    ∃ ν0 νT : Measure (UnitAddTorus (Fin d)),
      IsFiniteMeasure ν0 ∧ IsFiniteMeasure νT ∧
      (∀ ψ : C1PeriodicTest d,
        (∫ x, (u0_data x - u0 x) * ψ.toCylinder (0, x) ∂torusMeasure d) =
          ∫ x, ψ.toCylinder (0, x) ∂ν0) ∧
      (∀ ψ : C1PeriodicTest d,
        (∫ x, (uT x - uT_data x) * ψ.toCylinder (T, x) ∂torusMeasure d) =
          ∫ x, ψ.toCylinder (T, x) ∂νT) ∧
      ν0 univ + νT univ + μ.variation (openCylinder d T) ≤ ν (closedCylinder d T) := by
  sorry

/-- B3.4a: Order preservation of initial and terminal traces. -/
theorem time_trace_mono {d : ℕ} {T : ℝ}
    {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
    {u0 uT v0 vT : UnitAddTorus (Fin d) → ℝ}
    (hu : HasTimeTraces T u u0 uT) (hv : HasTimeTraces T v v0 vT)
    (huv : u ≤ᵐ[cylinderMeasure d T] v) :
    u0 ≤ᵐ[torusMeasure d] v0 ∧ uT ≤ᵐ[torusMeasure d] vT := by
  sorry

/-- B3.4b: Compatibility of `HasTimeTraces` with pointwise `max`. -/
theorem max_time_traces {d : ℕ} {T : ℝ}
    {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
    {u0 uT v0 vT : UnitAddTorus (Fin d) → ℝ}
    (hu : HasTimeTraces T u u0 uT) (hv : HasTimeTraces T v v0 vT) :
    HasTimeTraces T (fun z => max (u z) (v z))
      (fun x => max (u0 x) (v0 x)) (fun x => max (uT x) (vT x)) := by
  sorry

/-- B3.5: Agreement of `HasAnisotropicBV` and `HasTimeTraces` with the Sobolev cylinder graph
`SobolevGraph d T p` (`1 ≤ p ≤ ∞`) and its continuous slice traces `initialTrace` and
`terminalTrace` from `AnalysisBase.Sobolev.CylinderTraceTheorem`. -/
theorem sobolev_to_anisotropic {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : SobolevGraph d T p) :
    HasAnisotropicBV T (u.1 none)
      (fun z => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => u.1 (some (some i)) z))
      ((cylinderMeasure d T).withDensityᵥ (u.1 (some none))) ∧
    HasTimeTraces T (u.1 none)
      (initialTrace hT p u) (terminalTrace hT p u) := by
  sorry
```

---

### 3.5 Restated Batch B4: Cylinder Compactness and Weak-$\ast$ Derivative Limits

Batch B4 proves $L^1$ precompactness on the periodic cylinder $(0, T) \times \mathbb{T}^d$ via translation estimates and mollification, weak-$\ast$ compactness of the time derivative measures, and closure of `HasAnisotropicBV` under reflexive $L^p$ spatial gradient bounds (`GU-STAGE4-PLAN` Packet C).

#### Mathematical summary of B4 statements

- **`spatial_translation_bound` and `time_translation_bound` (B4.1):** For `HasAnisotropicBV T u g μ`,
  $$\int_{(0, T) \times \mathbb{T}^d} |u(t, x + [y]) - u(t, x)|\,d\lambda(t, x) \le \|y\|\int_{(0, T) \times \mathbb{T}^d} \|g\|\,d\lambda,$$
  and for $0 < h < T$,
  $$\int_{(0, T - h) \times \mathbb{T}^d} |u(t + h, x) - u(t, x)|\,d\lambda(t, x) \le h\,|\mu|(\mathbb{R} \times \mathbb{T}^d).$$
- **`cylinder_l1_compactness` (B4.2):** A sequence $(u_n, g_n, \mu_n)$ satisfying `HasAnisotropicBV T (u n) (g n) (μ n)` with uniformly bounded $\|u_n\|_{L^1(\lambda)}$, $\|g_n\|_{L^1(\lambda)}$, and $|\mu_n|(\mathrm{univ})$ admits a subsequence converging strongly in $L^1(\lambda)$ to an integrable limit $u_{\lim}$.
- **`weakStar_derivative_limit` (B4.3):** If $u_n \to u_{\lim}$ strongly in $L^1(\lambda)$, $g_n \rightharpoonup g_{\lim}$ weakly against interior periodic tests, and $|\mu_n|(\mathrm{univ}) \le C$, then along a subsequence $\mu_{n_k} \stackrel{\ast}{\rightharpoonup} \mu_{\lim}$ on interior periodic tests with $|\mu_{\lim}|(\mathrm{univ}) \le C$ and `HasAnisotropicBV T u_lim g_lim μ_lim`.
- **`anisotropic_compactness` and `positive_density_of_domination` (B4.4 + GU Stage 4 Packet C):** Combining B4.2, B4.3, and reflexive $L^p$ weak sequential compactness (`AnalysisBase.Lp.WeakCompactness`) for $1 < p < \infty$ yields the exact `GUStage4Limit.anisotropic_compactness` consumer needed by Gomes–Üçer Stage 4 (`step:compactness`, `main.tex:2047–2068`), together with the Radon–Nikodym sign lemma `positive_density_of_domination`.

```lean
/-- B4.1a: Spatial translation difference bound in `L¹` on the cylinder controlled by the `L¹`
norm of the weak spatial gradient `g`. -/
theorem spatial_translation_bound {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ) (y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, |u (z.1, z.2 + torusQuotient d y) - u z| ∂cylinderMeasure d T) ≤
      ‖y‖ * ∫ z, ‖g z‖ ∂cylinderMeasure d T := by
  sorry

/-- B4.1b: Interior time translation difference bound in `L¹` controlled by the total variation of
the time derivative measure `μ`. -/
theorem time_translation_bound {d : ℕ} {T h : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ) (hh0 : 0 < h) (hhT : h < T) :
    (∫ z in Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))),
        |u (z.1 + h, z.2) - u z| ∂cylinderMeasure d T) ≤
      h * (μ.variation univ).toReal := by
  sorry

/-- B4.2: `L¹` subsequence compactness on the finite periodic cylinder `(0, T) × 𝕋^d` under uniform
bounds on `‖u_n‖_{L¹}`, `‖g_n‖_{L¹}`, and `|μ_n|(univ)`. -/
theorem cylinder_l1_compactness {d : ℕ} {T : ℝ} (hT : 0 < T)
    (u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℕ → ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (μ n))
    (C : ℝ)
    (h_u : ∀ n, (∫ z, |u n z| ∂cylinderMeasure d T) ≤ C)
    (h_g : ∀ n, (∫ z, ‖g n z‖ ∂cylinderMeasure d T) ≤ C)
    (h_μ : ∀ n, (μ n).variation univ ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ × UnitAddTorus (Fin d) → ℝ),
      StrictMono φ ∧ Integrable u_lim (cylinderMeasure d T) ∧
      Filter.Tendsto
        (fun k => ∫ z, |u (φ k) z - u_lim z| ∂cylinderMeasure d T)
        Filter.atTop (𝓝 0) := by
  sorry

/-- B4.3: Weak-* compactness of the time derivative measures `μ_n` and identification of the limit
time derivative measure and weak spatial gradient along an `L¹`-convergent sequence. -/
theorem weakStar_derivative_limit {d : ℕ} {T : ℝ}
    (u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℕ → ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (u_lim : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g_lim : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hBV : ∀ n, HasAnisotropicBV T (u n) (g n) (μ n))
    (hu_int : Integrable u_lim (cylinderMeasure d T))
    (hg_int : Integrable g_lim (cylinderMeasure d T))
    (hu_conv : Filter.Tendsto
      (fun n => ∫ z, |u n z - u_lim z| ∂cylinderMeasure d T)
      Filter.atTop (𝓝 0))
    (hg_weak : ∀ (i : Fin d) (φ : C1PeriodicTest d), φ.InteriorTime T →
      Filter.Tendsto
        (fun n => ∫ z, g n z i * φ.toCylinder z ∂cylinderMeasure d T)
        Filter.atTop
        (𝓝 (∫ z, g_lim z i * φ.toCylinder z ∂cylinderMeasure d T)))
    (C : ℝ) (hC : 0 ≤ C) (h_μ : ∀ n, (μ n).variation univ ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (μ_lim : SignedMeasure (ℝ × UnitAddTorus (Fin d))),
      StrictMono φ ∧
      HasAnisotropicBV T u_lim g_lim μ_lim ∧
      μ_lim.variation univ ≤ ENNReal.ofReal C ∧
      (∀ ψ : C1PeriodicTest d, ψ.InteriorTime T →
        Filter.Tendsto (fun k => ∫ᵛ z, ψ.toCylinder z ∂•(μ (φ k)))
          Filter.atTop (𝓝 (∫ᵛ z, ψ.toCylinder z ∂•μ_lim))) := by
  sorry

/-- B4.4a (GU Stage 4 Packet C main theorem): anisotropic compactness with reflexive `L^p`
(`1 < p < ∞`) spatial gradient bound. -/
theorem anisotropic_compactness {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    (hT : 0 < T) (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℕ → Fin d → CylinderLp d T p)
    (μ : ℕ → SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hBV : ∀ n, HasAnisotropicBV T (u n)
      (fun z => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => g n i z)) (μ n))
    (C : ℝ) (hC : 0 ≤ C)
    (h_u : ∀ n, (∫ z, |u n z| ∂cylinderMeasure d T) ≤ C)
    (h_g : ∀ n i, ‖g n i‖ ≤ C)
    (h_μ : ∀ n, (μ n).variation univ ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ)
      (u_lim : ℝ × UnitAddTorus (Fin d) → ℝ)
      (g_lim : Fin d → CylinderLp d T p)
      (μ_lim : SignedMeasure (ℝ × UnitAddTorus (Fin d))),
      StrictMono φ ∧
      HasAnisotropicBV T u_lim
        (fun z => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => g_lim i z)) μ_lim ∧
      (∀ i, ‖g_lim i‖ ≤ C) ∧
      μ_lim.variation univ ≤ ENNReal.ofReal C ∧
      Filter.Tendsto
        (fun k => ∫ z, |u (φ k) z - u_lim z| ∂cylinderMeasure d T)
        Filter.atTop (𝓝 0) ∧
      (∀ (i : Fin d) (ψ : C1PeriodicTest d),
        Filter.Tendsto
          (fun k => ∫ z, (g (φ k) i : ℝ × UnitAddTorus (Fin d) → ℝ) z *
            ψ.toCylinder z ∂cylinderMeasure d T)
          Filter.atTop
          (𝓝 (∫ z, (g_lim i : ℝ × UnitAddTorus (Fin d) → ℝ) z *
            ψ.toCylinder z ∂cylinderMeasure d T))) ∧
      (∀ ψ : C1PeriodicTest d, ψ.InteriorTime T →
        Filter.Tendsto (fun k => ∫ᵛ z, ψ.toCylinder z ∂•(μ (φ k)))
          Filter.atTop (𝓝 (∫ᵛ z, ψ.toCylinder z ∂•μ_lim))) := by
  sorry

/-- B4.4b (GU Stage 4 Packet C Radon–Nikodym sign lemma): if a finite measure `ν` dominates a
signed measure `μ` on all nonnegative interior cylinder test functions, then `ν - μ` has
nonnegative Radon–Nikodym derivative `cylinderMeasure d T`-almost everywhere. -/
theorem positive_density_of_domination {d : ℕ} {T : ℝ}
    (μ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (ν : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure ν]
    (h_dom : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      (∀ z ∈ openCylinder d T, 0 ≤ φ.toCylinder z) →
      (∫ᵛ z, φ.toCylinder z ∂•μ) ≤ ∫ z, φ.toCylinder z ∂ν) :
    ∀ᵐ z ∂cylinderMeasure d T,
      0 ≤ (ν.rnDeriv (cylinderMeasure d T) z).toReal -
        μ.rnDeriv (cylinderMeasure d T) z := by
  sorry
```

---

### 3.6 Restated Batch B7: Maximum Calculus, Derivative Locality, and Smooth Time Products

Batch B7 provides the BV lattice calculus and locality rules consumed by Gomes–Üçer Stage 6 (`lem:bv-chain`, `cor:bv-chain`, `max-of-subsolutions`, `gap:bv-locality`, `gap:bv-smooth-product`) and Gomes–Ricciardi Section 8 (`u:max-subsolution`, `gap:maximum`).

#### Mathematical summary of B7 statements

- **`posPart_chain_anisotropic` and `abs_chain_anisotropic` (B7.1):** If `HasAnisotropicBV T u g μ`, there exist Borel functions $h : \mathbb{R} \times \mathbb{T}^d \to [0, 1]$ (with $h = 1$ $\lambda$-a.e. on $\{u > 0\}$ and $h = 0$ $\lambda$-a.e. on $\{u < 0\}$) and $s : \mathbb{R} \times \mathbb{T}^d \to [-1, 1]$ (with $s = \pm 1$ $\lambda$-a.e. on $\{\pm u > 0\}$) such that $u^+ = \max(u, 0)$ has spatial weak gradient $h g$ and time derivative measure `scaleSigned μ h`, and $|u|$ has spatial weak gradient $s g$ and time derivative measure `scaleSigned μ s`.
- **`maximum_chain` and `max_chain` (B7.2):** From $\max(u, v) = \frac{1}{2}(u + v + |u - v|)$ (or $v + (u - v)^+$), for two BV functions $u, v$ there exists a **common Borel measurable weight** $h \in [0, 1]$ (with $h = 1$ a.e. on $\{u > v\}$ and $h = 0$ a.e. on $\{u < v\}$) such that the derivative of $\max(u, v)$ is the convex combination $h\,Du + (1 - h)\,Dv$ across all coordinates simultaneously — in particular, on the cylinder, $\nabla_x \max(u, v) = h g_u + (1 - h) g_v$ and $\partial_t \max(u, v) = \text{scaleSigned }\mu_u\ h + \text{scaleSigned }\mu_v\ (1 - h)$ with the **same** $h$.
- **`ac_derivative_locality` (B7.3):** If `HasAnisotropicBV T u gu μu` and `HasAnisotropicBV T v gv μv` agree $\lambda$-a.e. on a measurable set $S \subseteq \mathbb{R} \times \mathbb{T}^d$, then $g_u = g_v$ $\lambda$-a.e. on $S$ and $\frac{d\mu_u}{d\lambda} = \frac{d\mu_v}{d\lambda}$ $\lambda$-a.e. on $S$.
- **`smooth_time_mul_anisotropic` (B7.4):** Multiplying `HasAnisotropicBV T u g μ` by a $C^1$ time-dependent function $\psi : \mathbb{R} \to \mathbb{R}$ preserves `HasAnisotropicBV` with spatial gradient $\psi(t) g(t, x)$ and time derivative measure $\text{scaleSigned }\mu\ \psi + (\psi'(t) u(t, x))\,\lambda$.

```lean
/-- B7.1a: Positive-part chain rule for `HasAnisotropicBV`, producing a common Borel density
`h : ℝ × 𝕋^d → [0, 1]` that scales both the spatial weak gradient `g` and the time derivative
measure `μ`. -/
theorem posPart_chain_anisotropic {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ) :
    ∃ h : ℝ × UnitAddTorus (Fin d) → ℝ,
      Measurable h ∧ (∀ z, h z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ z ∂cylinderMeasure d T, 0 < u z → h z = 1) ∧
      (∀ᵐ z ∂cylinderMeasure d T, u z < 0 → h z = 0) ∧
      HasAnisotropicBV T (fun z => max (u z) 0)
        (fun z => h z • g z) (scaleSigned μ h) := by
  sorry

/-- B7.1b: Absolute-value chain rule for `HasAnisotropicBV`. -/
theorem abs_chain_anisotropic {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ) :
    ∃ s : ℝ × UnitAddTorus (Fin d) → ℝ,
      Measurable s ∧ (∀ z, s z ∈ Icc (-1 : ℝ) 1) ∧
      (∀ᵐ z ∂cylinderMeasure d T, 0 < u z → s z = 1) ∧
      (∀ᵐ z ∂cylinderMeasure d T, u z < 0 → s z = -1) ∧
      HasAnisotropicBV T (fun z => |u z|)
        (fun z => s z • g z) (scaleSigned μ s) := by
  sorry

/-- B7.2a: Euclidean BV maximum chain rule on an open set `Ω ⊆ E d` (`Spec/BoundedVariation/Basic`),
restated against `D : VectorMeasure (E d) (E d)` and `coordSignedMeasure`. -/
theorem maximum_chain {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u v : E d → ℝ}
    {Du Dv : VectorMeasure (E d) (E d)}
    (hu : HasBVGradient Ω u Du) (hv : HasBVGradient Ω v Dv) :
    ∃ (h : E d → ℝ) (Dmax : VectorMeasure (E d) (E d)),
      Measurable h ∧ (∀ x, h x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂volume.restrict Ω, v x < u x → h x = 1) ∧
      (∀ᵐ x ∂volume.restrict Ω, u x < v x → h x = 0) ∧
      HasBVGradient Ω (fun x => max (u x) (v x)) Dmax ∧
      ∀ i : Fin d,
        coordSignedMeasure Dmax i =
          scaleSigned (coordSignedMeasure Du i) h +
            scaleSigned (coordSignedMeasure Dv i) (fun x => 1 - h x) := by
  sorry

/-- B7.2b: Anisotropic cylinder maximum rule (`lem:bv-chain`, `cor:bv-chain` in Gomes–Üçer;
`gap:maximum` in Gomes–Ricciardi), with a common Borel weight `h : ℝ × 𝕋^d → [0, 1]` scaling
both the spatial weak gradient and the time derivative measure, together with the partition
identities `h = 1` on `{u > v}` and `h = 0` on `{u < v}`. -/
theorem max_chain {d : ℕ} {T : ℝ}
    {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
    {gu gv : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μu μv : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u gu μu) (hv : HasAnisotropicBV T v gv μv) :
    ∃ h : ℝ × UnitAddTorus (Fin d) → ℝ,
      Measurable h ∧ (∀ z, h z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ z ∂cylinderMeasure d T, v z < u z → h z = 1) ∧
      (∀ᵐ z ∂cylinderMeasure d T, u z < v z → h z = 0) ∧
      HasAnisotropicBV T (fun z => max (u z) (v z))
        (fun z => h z • gu z + (1 - h z) • gv z)
        (scaleSigned μu h + scaleSigned μv (fun z => 1 - h z)) := by
  sorry

/-- B7.3: Locality of the spatial weak gradient and the absolutely continuous time derivative on
measurable sets where two anisotropic cylinder BV functions coincide (`gap:bv-locality`,
`main.tex:3176–3183`). -/
theorem ac_derivative_locality {d : ℕ} {T : ℝ}
    {u v : ℝ × UnitAddTorus (Fin d) → ℝ}
    {gu gv : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μu μv : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u gu μu) (hv : HasAnisotropicBV T v gv μv)
    {S : Set (ℝ × UnitAddTorus (Fin d))} (hS : MeasurableSet S)
    (h_eq : ∀ᵐ z ∂cylinderMeasure d T, z ∈ S → u z = v z) :
    (∀ᵐ z ∂cylinderMeasure d T, z ∈ S → gu z = gv z) ∧
      (∀ᵐ z ∂cylinderMeasure d T, z ∈ S →
        μu.rnDeriv (cylinderMeasure d T) z = μv.rnDeriv (cylinderMeasure d T) z) := by
  sorry

/-- B7.4: Product rule for an anisotropic cylinder BV function multiplied by a `C¹` time-dependent
weight `ψ : ℝ → ℝ` (`gap:bv-smooth-product`, `main.tex:3122–3124`). -/
theorem smooth_time_mul_anisotropic {d : ℕ} {T : ℝ}
    {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hu : HasAnisotropicBV T u g μ)
    {ψ ψ' : ℝ → ℝ} (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (hderiv : ∀ t, HasDerivAt ψ (ψ' t) t) :
    HasAnisotropicBV T (fun z => ψ z.1 * u z)
      (fun z => ψ z.1 • g z)
      (scaleSigned μ (fun z => ψ z.1) +
        (cylinderMeasure d T).withDensityᵥ (fun z => ψ' z.1 * u z)) := by
  sorry
```

---

## 4. Deliverable Groups and Consumption Order

All deliverable groups below belong to chapter `AnalysisBase/BoundedVariation` in `book/structure.toml` (`title = "Functions of Bounded Variation"`), and are ordered smallest-useful-first according to what the paper proof graphs consume first.

### 4.1 Which Results the Paper Proof Graphs Consume First

1. **First consumer — Gomes–Üçer Stage 4 (`weak.exists`, `main.tex:352–367`, `docs/GU_STAGE4_PLAN.md`):**
   - Consumes **Group C0** (`Spec/BoundedVariation/Cylinder.lean` + behaviour checks), **Group B3-A** (`sobolev_to_anisotropic`, `time_trace`, `time_trace_unique`), **Group B3-B** (`time_green`, `bv_time_trace_green`, `endpoint_defect_limit`), **Group B4-A** (`spatial_translation_bound`, `time_translation_bound`, `cylinder_l1_compactness`), and **Group B4-B** (`weakStar_derivative_limit`, `anisotropic_compactness`, `positive_density_of_domination`).
   - Does **not** need B3-C (`time_trace_mono`, `max_time_traces`) or B7.
2. **Second consumer — Gomes–Üçer Stage 6 (`maximal-u-exists`, `main.tex:403–415`) and Gomes–Ricciardi Section 8 (`uniq_var3`, `final_version.tex:2276`):**
   - Consumes **Group B3-C** (`time_trace_mono`, `max_time_traces`), **Group B7-A** (`posPart_chain_anisotropic`, `abs_chain_anisotropic`, `max_chain`, `maximum_chain`), and **Group B7-B** (`ac_derivative_locality`, `smooth_time_mul_anisotropic`).
3. **Third consumer — Gomes–Üçer Stage 5 (`weak.is.strong`, `main.tex:373–378`) and Gomes–Ricciardi Sections 5–6 (`var3`, `pro:ex_relax`):**
   - Consumes **B3-A/B/C** together with **B6** (one-sided cylinder mollification) and, for Gomes–Ricciardi, `AnisotropicBV` on $\Omega \subset \mathbb{R}^{d+1}$ plus **B5**/**B8**.

### 4.2 Deliverable Groups (2 to 6 Results Each, Chapter `AnalysisBase/BoundedVariation`)

| Group | Target File | Declarations (2–6 results) | Prerequisites | First Consumer |
|---|---|---|---|---|
| **C0-A** | `lean/AnalysisBase/BoundedVariation/CylinderExamples.lean` | `hasAnisotropicBV_zero`, `hasTimeTraces_zero`, `cylinderMeasure_univ`, `hasAnisotropicBV_time`, `hasTimeTraces_time`, `hasAnisotropicBV_congr_ae` (6) | Decision L2 (`Spec/BoundedVariation/Cylinder.lean`) | Spec validation (§2.4 of `BV_PLAN.md`) |
| **C0-B** | `lean/AnalysisBase/BoundedVariation/CylinderExamples.lean` | `hasAnisotropicBV_timeStep`, `hasTimeTraces_timeStep`, `hasTimeTraces_congr_ae`, `anisotropic_grad_time_unique`, `hasAnisotropicBV_c1PeriodicTest`, `hasTimeTraces_c1PeriodicTest` (6) | C0-A | Spec validation (§2.4 of `BV_PLAN.md`), GU Stage 4 |
| **C0-C** | `lean/AnalysisBase/BoundedVariation/CylinderExamples.lean` | `hasTimeTraces_iff_sliceAverage`, `anisotropic_memBV_cell` (2) | C0-A, D4 (`Spec/BoundedVariation/Basic.lean`) | Spec validation, B3-A, B4-A |
| **B3-A** | `lean/AnalysisBase/BoundedVariation/CylinderTrace.lean` | `sobolev_to_anisotropic`, `time_trace`, `time_trace_unique`, `time_trace_add`, `time_trace_smul` (5) | L1, L2, C0-C, `BV-B2` | GU Stage 4 (`GU-STAGE4-PLAN` Packet B), GR §5 |
| **B3-B** | `lean/AnalysisBase/BoundedVariation/CylinderGreen.lean` | `time_green`, `bv_time_trace_green`, `endpoint_defect_limit` (3) | B3-A | GU Stage 4 (`gap:bv-trace-green`, Packet B), GR §§5–6 |
| **B3-C** | `lean/AnalysisBase/BoundedVariation/CylinderTraceOrder.lean` | `time_trace_mono`, `max_time_traces` (2) | B3-A, C0-C | GU Stages 5 & 6 (`gap:bv-order-trace`), GR §8 |
| **B4-A** | `lean/AnalysisBase/BoundedVariation/CylinderCompactness.lean` | `spatial_translation_bound`, `time_translation_bound`, `cylinder_l1_compactness` (3) | L2, C0-B, `BV-B1` | GU Stage 4 (`step:compactness`, Packet C) |
| **B4-B** | `lean/AnalysisBase/BoundedVariation/CylinderCompactness.lean` | `weakStar_derivative_limit`, `anisotropic_compactness`, `positive_density_of_domination` (3) | B4-A, `Lp/WeakCompactness` | GU Stage 4 (`gap:bv-compactness`, Packet C) |
| **B7-A** | `lean/AnalysisBase/BoundedVariation/MaximumCalculus.lean` | `posPart_chain_anisotropic`, `abs_chain_anisotropic`, `max_chain`, `maximum_chain` (4) | L2, `BV-B0`, ` BV-B1`, `TorusLattice` | GU Stage 6 (`lem:bv-chain`, `cor:bv-chain`), GR §8 (`gap:maximum`) |
| **B7-B** | `lean/AnalysisBase/BoundedVariation/MaximumCalculus.lean` | `ac_derivative_locality`, `smooth_time_mul_anisotropic` (2) | B7-A, `BV-B0` | GU Stage 6 (`gap:bv-locality`, `gap:bv-smooth-product`) |

---

## 5. Imprecisions and Structural Mismatches Noted for the Owner

1. **VectorMeasure vs. coordinate `SignedMeasure` in Decision D4 (`Spec/BoundedVariation/Basic.lean`):**
   - `docs/BV_PLAN.md` (§2.1 and §7.1) was drafted before Decision D4 was finalized and represented the Euclidean BV derivative as a coordinate family `D : Fin d → SignedMeasure (E d)`. The approved `Spec/BoundedVariation/Basic.lean` represents the Euclidean BV gradient as a single vector measure `D : VectorMeasure (E d) (E d)` (`HasBVGradient Ω u D`).
   - In Section 3 above, `maximum_chain` (B7.2a), `HasSpatialDensity`, and `AnisotropicBV` are restated against `D : VectorMeasure (E d) (E d)` using `coordSignedMeasure D i := D.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous` (matching `HasBVGradient.coord_decomposition` already proved in `BV-B0`).
   - Meanwhile, on the periodic cylinder `(0, T) × 𝕋^d`, keeping `HasAnisotropicBV T u g μ` parameterized directly by `g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)` and `μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))` is much simpler and matches `Spec/Sobolev/Cylinder.lean` (`HasWeakSpaceDeriv`) and `docs/GU_STAGE4_PLAN.md` directly.

2. **Pointwise vs. measurable-partition statement of the BV maximum rule (`lem:bv-chain`, `main.tex:1373–1439`; `gap:maximum`, `final_version.tex:2314–2325`):**
   - Both papers use the Ambrosio–Dal Maso / Vol'pert maximum formula $D(\max(u, v)) = \tilde{\chi}_A\,Du + (1 - \tilde{\chi}_A)\,Dv$ with a Borel density $h = \tilde{\chi}_A : \Omega \to [0, 1]$, and in subsequent steps (`main.tex:3225–3255`, `final_version.tex:2318–2325`) use that $h = 1$ a.e. on $\{u > v\}$ and $h = 0$ a.e. on $\{u < v\}$, together with locality of the spatial gradient and absolutely continuous time derivative on $\{u = v\}$.
   - The earlier candidate `CylinderPlan.max_chain` in `docs/BV_PLAN.md` §7.2 asserted only `∃ h, Measurable h ∧ (∀ z, h z ∈ Icc 0 1) ∧ HasAnisotropicBV ...`, omitting the partition properties $h = 1$ a.e. on $\{u > v\}$ and $h = 0$ a.e. on $\{u < v\}$. Without those two clauses, `max_chain` would be satisfied vacuously on $\{u \neq v\}$ if $u = v$, or would not identify which branch is active on $\{u > v\}$ and $\{u < v\}$ when verifying that $\max(u_1, u_2)$ is a subsolution.
   - In `posPart_chain_anisotropic`, `abs_chain_anisotropic`, `maximum_chain`, and `max_chain` above (§3.6), both almost-everywhere partition clauses `(∀ᵐ z ∂cylinderMeasure d T, v z < u z → h z = 1)` and `(∀ᵐ z ∂cylinderMeasure d T, u z < v z → h z = 0)` are included explicitly, alongside `ac_derivative_locality` (B7.3) for $\{u = v\}$.

3. **Closed-cylinder vs. open-cylinder weak-$\ast$ convergence in Gomes–Üçer Stage 4 (`main.tex:2058–2097`):**
   - In `main.tex:2082–2097`, the authors pass to the limit in the time integration-by-parts formula on $[0, T] \times \mathbb{T}^d$ by treating the nonnegative defect measures $\mu_\varepsilon \ge 0$ on the compact closed cylinder $[0, T] \times \mathbb{T}^d$. Any mass of $\mu_\varepsilon$ that concentrates at $t = 0$ or $t = T$ as $\varepsilon \to 0$ becomes a nonnegative boundary defect measure $\nu_0$ or $\nu_T$, while the restriction to the open cylinder $(0, T) \times \mathbb{T}^d$ governs the interior BV time derivative $\partial_t u$.
   - Because `HasAnisotropicBV T u g μ` normalizes $\mu$ by `μ.variation (openCylinder d T)ᶜ = 0` (to guarantee uniqueness of $\mu$ in `anisotropic_grad_time_unique`), interior weak-$\ast$ convergence (`weakStar_derivative_limit`, `anisotropic_compactness`) is stated against `ψ.InteriorTime T`, while boundary mass concentration at $t = 0, T$ is separated cleanly into `endpoint_defect_limit` (B3.3c), matching `docs/GU_STAGE4_PLAN.md` Packet B.
