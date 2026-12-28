# Task Report: `BV-CYLINDER-SPEC-PLAN`

## Summary of Completed Work

1. **Restated Anisotropic Cylinder BV Definitions (`docs/BV_CYLINDER_SPEC_PLAN.md`, §3.2):**
   - Restated `openCylinder`, `closedCylinder`, `HasAnisotropicBV`, `HasTimeTraces`, and `scaleSigned` on `(0, T) × 𝕋^d` directly against `AnalysisBase.Spec.Sobolev.Cylinder` (Decision D3: `cylinderMeasure`, `C1PeriodicTest`, `InteriorTime`, `toCylinder`, `timeDeriv`, `HasWeakSpaceDeriv`) and `AnalysisBase.Spec.Domains.Torus` (Decision D1: `torusMeasure`, `torusQuotient`).
   - Restated the Euclidean cell bridge (`euclideanCylinderCell`, `cellLift`) and the non-periodic Euclidean space-time specialization (`coordSignedMeasure`, `HasSpatialDensity`, `AnisotropicBV`) directly against `AnalysisBase.Spec.BoundedVariation.Basic` (Decision D4: `E`, `variation`, `MemBV`, `HasBVGradient` with `D : VectorMeasure (E d) (E d)`).
   - Specified the concrete behaviour check examples from §2.4 of `docs/BV_PLAN.md` (`hasAnisotropicBV_zero`, `hasTimeTraces_zero`, `cylinderMeasure_univ`, `hasAnisotropicBV_time`, `hasTimeTraces_time`, `hasAnisotropicBV_timeStep`, `hasTimeTraces_timeStep`, `hasAnisotropicBV_congr_ae`, `hasTimeTraces_congr_ae`, `anisotropic_grad_time_unique`, `hasAnisotropicBV_c1PeriodicTest`, `hasTimeTraces_c1PeriodicTest`, `anisotropic_memBV_cell`, and `hasTimeTraces_iff_sliceAverage`).

2. **Restated Batches B3, B4, and B7 (`docs/BV_CYLINDER_SPEC_PLAN.md`, §§3.4–3.6):**
   - **Batch B3 (Time Traces and Green Formula):** `time_trace`, `time_trace_unique`, `time_trace_add`, `time_trace_smul`, `time_green`, `bv_time_trace_green`, `endpoint_defect_limit`, `time_trace_mono`, `max_time_traces`, and `sobolev_to_anisotropic` (connecting `SobolevGraph d T p`, `initialTrace`, and `terminalTrace` from `AnalysisBase.Sobolev.CylinderTraceTheorem`).
   - **Batch B4 (Cylinder Compactness and Weak-$\ast$ Derivative Limits):** `spatial_translation_bound`, `time_translation_bound`, `cylinder_l1_compactness`, `weakStar_derivative_limit`, `anisotropic_compactness`, and `positive_density_of_domination` (aligned with `GU-STAGE4-PLAN` Packet C).
   - **Batch B7 (Maximum Calculus, Locality, and Smooth Time Products):** `posPart_chain_anisotropic`, `abs_chain_anisotropic`, `maximum_chain`, `max_chain` (including explicit almost-everywhere partition clauses on `{u > v}` and `{u < v}`), `ac_derivative_locality`, and `smooth_time_mul_anisotropic`.

3. **Approval Order and Paper Consumption Order (`docs/BV_CYLINDER_SPEC_PLAN.md`, §§3.1, 4):**
   - Documented the exact owner review/approval order: (1) Decision D4 (`Spec/BoundedVariation/Basic.lean`), (2) Decision L1 (`SpatialLp`, `initialTrace`, `terminalTrace` from `Sobolev/CylinderTrace*.lean`), and (3) Decision L2 (`Spec/BoundedVariation/Cylinder.lean` + behaviour checks).
   - Organized the results into 10 deliverable groups of 2–6 results each in chapter `AnalysisBase/BoundedVariation` (`book/structure.toml`), ordered by what Gomes–Üçer (Stage 4 first, then Stage 6 and Stage 5) and Gomes–Ricciardi (Sections 5–6 and Section 8) consume first.

## Verification

- All 9 definitions and 35 theorem statements were elaborated and verified with `lake env lean` in an external scratch file (`~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/BVCylinderSpecPlan.lean`), exiting with code 0.
- Confirmed that only `docs/BV_CYLINDER_SPEC_PLAN.md` and `delegated/BV-CYLINDER-SPEC-PLAN/REPORT.md` were created/modified in `~/WorkLocal/lean4mfg/delegated/BV-CYLINDER-SPEC-PLAN`.
