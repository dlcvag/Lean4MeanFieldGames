# Fidelity comparison: Banach-Adjoint-Bidual-Reflexive

Auditor: codex. Date: 2026-11-24.

## Source premises, recorded before reading the note body or Lean

Brezis, Functional Analysis, Sobolev Spaces and PDEs (local `literature/books/foundations/Brezis2011.pdf`), Theorem 3.24, printed p. 72; standing definitions in section 2.6, pp. 43–45. Universally quantify real Banach spaces E,F, both reflexive, a linear subspace D(A) of E, and a linear map A:D(A)→F. Assume D(A) is dense and G(A) closed in E×F. The continuous dual is the full normed dual; A* has domain all v in F* for which u↦v(Au) is bounded for the ambient E norm, and A*v is its unique continuous extension to E. Conclusion: D(A*) is norm dense in F*. After canonical identifications E=E**, F=F**, A** and A have exactly the same domain and values. All spaces and A are arbitrary under these assumptions; no boundedness of A, separability, or finite dimension is imposed.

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
| hA_closed : A.IsClosed | source | Closed graph, required in Theorem 3.24. |
| hF : Surjective J_F | source | Reflexivity of F; the source Remark 15 and proof use F alone for domain density. |
| hE : Surjective J_E (graph and full identity only) | source | Reflexivity of E in the bidual identity. |
| [CompleteSpace E] (full identity only) | standing | The Banach setting of Theorem 3.24. |
| [CompleteSpace F] (full identity only) | standing | The Banach setting of Theorem 3.24. |
| u : E (domain-equivalence conclusion) | source | Every E element, before any domain membership is asserted. |
| u : A.domain (value conclusion) | source | Every u in D(A). |
| u'' : (banachAdjoint (banachAdjoint A)).domain | typing | Subtype packaging of the bidual input. |
| u'' = J_E u (value conclusion) | typing | Identifies the subtype input with the stated canonical image, not an extra analytic condition. |
| banachAdjoint A: domain.carrier | source | All v∈F* for which v∘A is continuous on the subspace with the E norm; equivalent to the source bound. |
| banachAdjoint A: domain.zero_mem' | typing | Proof that zero satisfies that domain condition, not an extra assumption. |
| banachAdjoint A: domain.add_mem' | typing | Closure under addition, proved from continuity. |
| banachAdjoint A: domain.smul_mem' | typing | Closure under scalar multiplication, proved from continuity. |
| banachAdjoint A: toFun.toFun | source | Unique continuous extension of v∘A; the dense-domain hypothesis selects this branch. |
| banachAdjoint A: toFun.map_add' | typing | Linearity follows by uniqueness of the continuous extension. |
| banachAdjoint A: toFun.map_smul' | typing | Same uniqueness argument for scalar multiplication. |
| banachAdjoint (banachAdjoint A): domain.carrier | source | All Φ∈E** for which Φ∘A* is continuous on D(A*) with the induced F* norm; equivalently bounded in that norm. |
| banachAdjoint (banachAdjoint A): domain.zero_mem' | typing | Proof that zero satisfies that domain condition, not an extra assumption. |
| banachAdjoint (banachAdjoint A): domain.add_mem' | typing | Closure under addition, proved from continuity. |
| banachAdjoint (banachAdjoint A): domain.smul_mem' | typing | Closure under scalar multiplication, proved from continuity. |
| banachAdjoint (banachAdjoint A): toFun.toFun | source | Unique continuous extension of Φ∘A* from D(A*) to F*, an element of F**; proved density of D(A*) selects this branch. |
| banachAdjoint (banachAdjoint A): toFun.map_add' | typing | Linearity follows by uniqueness of the continuous extension. |
| banachAdjoint (banachAdjoint A): toFun.map_smul' | typing | Same uniqueness argument for scalar multiplication. |

## Source → note → Lean

All three signatures were checked in `lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjointReflexive.lean:42`, `:80`, and `:157`. The first assumes reflexivity only of F, as the source's Remark 15 explicitly allows; the second adds E reflexive and asserts equality of submodules under J_E×J_F; the third includes Banach instances and gives density, both directions of domain equality, and values. The explicit subtype equality in its final clause does not weaken the value identity: the domain-equivalence clause first supplies an input representing J_E u for every u∈D(A). No unmentioned hypothesis is needed to select that input. There is no challenge.

Independent proof of the plan.md section 14 normed formulation: if Φ∈F** vanishes on D(A*), write Φ=J_F y. Every product functional annihilating G(A) has the form (−A*v,v), so annihilates (0,y). Hahn–Banach separation for a closed linear subspace of a real normed space implies (0,y)∈G(A), whence y=0. Another separation argument gives norm density of D(A*). This uses no E completeness. For the bidual graph, surjectivity writes every bidual pair as (J_E u,J_F y); the adjoint equation says exactly that every functional annihilating G(A) also annihilates (u,y). Closedness yields (u,y)∈G(A). The reverse implication is direct duality. This proves the entire equality without extra completeness instances (surjective canonical embeddings themselves in fact imply completeness).

There is no arbitrary choice of an isomorphism in the result: J_E and J_F are fixed canonical maps. The density and graph assertions have no numerical witnesses; the subtype witness in the value clause is uniquely determined by J_E u.

## Definition checks

The project definition is in `lean/AnalysisBase/Spec/FunctionalAnalysis/UnboundedAdjoint.lean:119`. **Body: PASS** under the displayed dense-domain premise: its domain is precisely the continuous functionals v for which v∘A is continuous in the induced E norm, and its value is the continuous extension to E. For a linear functional this is equivalent to existence of c≥0 with |v(Au)|≤c‖u‖, not continuity in a graph norm. **Carrier/type: PASS:** a partial linear map F*⇀E*, with full continuous duals. **Representative independence: PASS:** domain elements are subtypes, not quotient representatives; proof arguments do not affect values. **Characterization: PASS:** every such bounded composition has the extension, and every graph pair satisfying the duality equation gives this same extension by density. **Choice/junk: PASS for these theorems:** the definition has an explicit `else 0` when D(A) is not dense. Each audited use has density, so that branch is inaccessible. The extension is unique, so classical construction choices have no mathematical effect. The field inventory includes all fields of the project's returned `LinearPMap`, its submodule and its linear map.

The notes' explanation that this definition is outside `Spec/` is stale: `docs/SPEC_CHANGES.md`, entry recording the owner-approved 23 November 2026 move, places it in `Spec/` without a body change. This affects the explanation for the absent challenge, not the theorem's premises or conclusion.
For the second adjoint the same five definition checks pass: the first theorem proves D(A*) dense before the graph argument uses A**, so its zero fallback is excluded as well. Reflexivity is surjectivity of the isometric canonical embedding, not the tautological existence of some map into the bidual.

## Vacuity, readability and target strength

On E=F=ℝ take A=id on the whole space, or take A=0; all density, closedness and reflexivity assumptions hold and both identities give the expected graph. Unbounded closed operators on reflexive spaces are also permitted, so this does not replace the theorem by a bounded case. `StrongDual` is the full continuous dual; no identification of (L∞)* with L¹ is made. Neither integrals, derivatives, divisions, support nor L¹ weak compactness occur. The output is full domain-and-value equality, not just agreement on D(A) or graph inclusion.

Verdict: PASS

The source's density and double-adjoint claims are preserved, and the normed-space variants are justified.

## Mechanical warnings and audit scope

The parent ran `python3 tools/mfg.py coherence` without `--write`. It printed no warning specific to these declarations and no zero-argument `Prop` warning for them. Its exit status was 1 because generated book/status editions were stale; it also reported three unrelated GPSM task warnings and a global count of 388 undocumented upstream declarations. This is not a claim that the whole coherence gate passed. No build or audit-recording command was run. No other system's comparison or seeded-test answer was read.
