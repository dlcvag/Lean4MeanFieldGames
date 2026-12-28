# Fidelity comparison: Banach-Adjoint-Is-Closed

Auditor: codex. Date: 2026-11-24.

## Source premises, recorded before reading the note body or Lean

Brezis, local `literature/books/foundations/Brezis2011.pdf`, Proposition 2.17, printed p. 45, with definitions on pp. 43–44. Universally quantify real Banach spaces E,F, a subspace D(A) of E and linear A:D(A)→F; assume D(A) is dense. The domain of A* is all v∈F* for which v∘A is bounded in the ambient E norm; A*v is its unique continuous extension. Then G(A*) is norm closed in F*×E*. A itself need not be closed or bounded. There are no existential constants in the conclusion and no reflexivity assumption.

The citation metadata alone was used to locate these sources. This source reconstruction was written before opening the note body, solution, or challenge.

## Binder and field inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe levels | typing | Universe polymorphism has no mathematical restriction. |
| E : Type* | source | The domain vector space. |
| F : Type* | source | The codomain vector space. |
| [NormedAddCommGroup E] | ruled | plan.md section 14: real normed spaces suffice; proof below justifies dropping source completeness. |
| [NormedSpace ℝ E] | standing | Real scalar convention of Brezis. |
| [NormedAddCommGroup F] | ruled | plan.md section 14: real normed spaces suffice; proof below. |
| [NormedSpace ℝ F] | standing | Real scalar convention. |
| A : E →ₗ.[ℝ] F | source | An arbitrary partially defined linear operator. |
| A.domain | source | The linear subspace D(A). |
| A.toFun | source | The linear map D(A)→F, including its additive and scalar laws. |
| hA / hA_dense : Dense A.domain | source | Densely defined, with the ambient E topology. |
| banachAdjoint A: domain.carrier | source | All v∈F* for which v∘A is continuous on the subspace with the E norm; equivalent to the source bound. |
| banachAdjoint A: domain.zero_mem' | typing | Proof that zero satisfies that domain condition, not an extra assumption. |
| banachAdjoint A: domain.add_mem' | typing | Closure under addition, proved from continuity. |
| banachAdjoint A: domain.smul_mem' | typing | Closure under scalar multiplication, proved from continuity. |
| banachAdjoint A: toFun.toFun | source | Unique continuous extension of v∘A; the dense-domain hypothesis selects this branch. |
| banachAdjoint A: toFun.map_add' | typing | Linearity follows by uniqueness of the continuous extension. |
| banachAdjoint A: toFun.map_smul' | typing | Same uniqueness argument for scalar multiplication. |

## Source → note → Lean

`lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean:239` assumes only the structures and dense domain stated by the note and concludes `(banachAdjoint A).IsClosed`. Mathlib's `LinearPMap.IsClosed` is literally closedness of the full graph in the product topology. The note accurately discloses dropping completeness. There is no hidden premise that A is closed, bounded, or closable, and no declared challenge.

Independent proof of the plan.md section 14 generalization: by the graph characterization, G(A*) is the intersection, over u∈D(A), of the kernels of the continuous functionals (v,f)↦−f(u)+v(Au). Each kernel is closed. Scalar completeness constructs the unique extensions, whereas completeness of E and F is irrelevant. The normed formulation therefore proves the complete source claim and is useful in the adjoint library.

No output witness or constant depends on additional data: the assertion concerns the graph uniquely determined by A.

## Definition checks

The project definition is in `lean/AnalysisBase/Spec/FunctionalAnalysis/UnboundedAdjoint.lean:119`. **Body: PASS** under the displayed dense-domain premise: its domain is precisely the continuous functionals v for which v∘A is continuous in the induced E norm, and its value is the continuous extension to E. For a linear functional this is equivalent to existence of c≥0 with |v(Au)|≤c‖u‖, not continuity in a graph norm. **Carrier/type: PASS:** a partial linear map F*⇀E*, with full continuous duals. **Representative independence: PASS:** domain elements are subtypes, not quotient representatives; proof arguments do not affect values. **Characterization: PASS:** every such bounded composition has the extension, and every graph pair satisfying the duality equation gives this same extension by density. **Choice/junk: PASS for these theorems:** the definition has an explicit `else 0` when D(A) is not dense. Each audited use has density, so that branch is inaccessible. The extension is unique, so classical construction choices have no mathematical effect. The field inventory includes all fields of the project's returned `LinearPMap`, its submodule and its linear map.

The notes' explanation that this definition is outside `Spec/` is stale: `docs/SPEC_CHANGES.md`, entry recording the owner-approved 23 November 2026 move, places it in `Spec/` without a body change. This affects the explanation for the absent challenge, not the theorem's premises or conclusion.
## Vacuity, readability and target strength

Take the zero operator on the whole domain E. Its adjoint is zero on all of F*, whose graph is closed. To test that the theorem does not secretly require A closed, one can restrict the zero operator on ℓ² to the dense proper subspace of finitely supported vectors; A is not closed, but A* is the everywhere-defined zero map and is closed. There are no integrals, derivatives or divisions. The L∞, L¹ and support traps do not arise; duals remain full continuous duals. The target is exactly closedness of A*, not a weaker sequential necessary condition.

Verdict: PASS

The note, source and Lean agree, with a justified omission of unused completeness assumptions.

## Mechanical warnings and audit scope

The parent ran `python3 tools/mfg.py coherence` without `--write`. It printed no warning specific to these declarations and no zero-argument `Prop` warning for them. Its exit status was 1 because generated book/status editions were stale; it also reported three unrelated GPSM task warnings and a global count of 388 undocumented upstream declarations. This is not a claim that the whole coherence gate passed. No build or audit-recording command was run. No other system's comparison or seeded-test answer was read.
