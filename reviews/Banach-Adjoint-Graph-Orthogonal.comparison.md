# Fidelity comparison: Banach-Adjoint-Graph-Orthogonal

Auditor: codex. Date: 2026-11-24.

## Source premises, recorded before reading the note body or Lean

Brezis, local `literature/books/foundations/Brezis2011.pdf`, section 2.6, printed pp. 43–45, orthogonality identity immediately after Proposition 2.17. Universally quantify real Banach spaces E,F, a subspace D(A)⊆E, a linear operator A:D(A)→F with dense domain. A* is defined by boundedness of u↦v(Au) in the E norm and unique continuous extension. For every v∈F*, f∈E*, (v,f)∈G(A*) iff f(u)=v(Au) for every u∈D(A). The invertible linear map I(v,f)=(-f,v) sends G(A*) onto the annihilator of G(A) under the full product duality. Closedness of A, reflexivity, and separability are not premises. Banach completeness is a standing setting in the source, rather than used in this argument.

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
| v : StrongDual ℝ F | source | Every continuous linear functional on F. |
| f : StrongDual ℝ E | source | Every continuous linear functional on E. |
| u : A.domain (inside ∀) | source | Every domain element, no out-of-domain evaluation. |
| banachAdjoint A: domain.carrier | source | All v∈F* for which v∘A is continuous on the subspace with the E norm; equivalent to the source bound. |
| banachAdjoint A: domain.zero_mem' | typing | Proof that zero satisfies that domain condition, not an extra assumption. |
| banachAdjoint A: domain.add_mem' | typing | Closure under addition, proved from continuity. |
| banachAdjoint A: domain.smul_mem' | typing | Closure under scalar multiplication, proved from continuity. |
| banachAdjoint A: toFun.toFun | source | Unique continuous extension of v∘A; the dense-domain hypothesis selects this branch. |
| banachAdjoint A: toFun.map_add' | typing | Linearity follows by uniqueness of the continuous extension. |
| banachAdjoint A: toFun.map_smul' | typing | Same uniqueness argument for scalar multiplication. |

## Source → note → Lean

The note states both the pointwise characterization and the full annihilator equality. The solutions at `lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean:167` and `:200` have exactly those quantifiers. The product-dual identification is `skewSwap` followed by `coprodEquiv`, sending (v,f) to ((u,y)↦−f(u)+v(y)); its sign and order agree with the source. `orthogonalBilin (topDualPairing ℝ (E×F)).flip` is the annihilator in the continuous dual, not Hilbert-space orthogonality. No challenge is declared.

The normed-space generalization is permitted by plan.md section 14 and serves the reusable duality theory. Independent proof: a pair in the adjoint graph satisfies the defining equality. Conversely, if f(u)=v(Au) on D(A), then v∘A is bounded by ‖f‖‖u‖, and density makes its extension exactly f. Decomposing every product functional as g(u)+v(y) proves the full annihilator equality. Only scalar completeness is used to construct the continuous extension; E and F need not be complete.

There are no existential constants or witnesses in the conclusions: the graph and annihilator are determined by A and the specified spaces.

## Definition checks

The project definition is in `lean/AnalysisBase/Spec/FunctionalAnalysis/UnboundedAdjoint.lean:119`. **Body: PASS** under the displayed dense-domain premise: its domain is precisely the continuous functionals v for which v∘A is continuous in the induced E norm, and its value is the continuous extension to E. For a linear functional this is equivalent to existence of c≥0 with |v(Au)|≤c‖u‖, not continuity in a graph norm. **Carrier/type: PASS:** a partial linear map F*⇀E*, with full continuous duals. **Representative independence: PASS:** domain elements are subtypes, not quotient representatives; proof arguments do not affect values. **Characterization: PASS:** every such bounded composition has the extension, and every graph pair satisfying the duality equation gives this same extension by density. **Choice/junk: PASS for these theorems:** the definition has an explicit `else 0` when D(A) is not dense. Each audited use has density, so that branch is inaccessible. The extension is unique, so classical construction choices have no mathematical effect. The field inventory includes all fields of the project's returned `LinearPMap`, its submodule and its linear map.

The notes' explanation that this definition is outside `Spec/` is stale: `docs/SPEC_CHANGES.md`, entry recording the owner-approved 23 November 2026 move, places it in `Spec/` without a body change. This affects the explanation for the absent challenge, not the theorem's premises or conclusion.
## Vacuity, readability and target strength

A=0 on all of E is a witness for every real normed E,F; the adjoint graph is F*×{0} and the skew image is {0}×F*, the annihilator of E×{0}. Thus the sign convention is tested by a nonempty domain and arbitrary v. More generally every bounded everywhere-defined A satisfies density. No integral, derivative, division, L∞ identification, support, or L¹ compactness argument occurs. The full Banach dual is retained. Each premise has the ordinary interpretation of a densely defined linear operator between normed spaces. Both directions and equality of entire graphs are proved, rather than merely an inclusion.

Verdict: PASS

Both source identities are preserved, and the documented normed-space generalization is valid.

## Mechanical warnings and audit scope

The parent ran `python3 tools/mfg.py coherence` without `--write`. It printed no warning specific to these declarations and no zero-argument `Prop` warning for them. Its exit status was 1 because generated book/status editions were stale; it also reported three unrelated GPSM task warnings and a global count of 388 undocumented upstream declarations. This is not a claim that the whole coherence gate passed. No build or audit-recording command was run. No other system's comparison or seeded-test answer was read.
