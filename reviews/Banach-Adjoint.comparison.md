# Fidelity comparison — Banach-Adjoint

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Brezis2011.pdf, printed pp. 43–45, section 2.6, adjoint definition and Remarks 14,16. Local sources were inspected directly; no other comparison was read.

E,F are real Banach spaces in the section. A is linear on a linear subspace D(A)⊆E, with dense domain; A need not be bounded or closed. For each v∈F′, v∈D(A*) iff there exists c≥0 such that for every u∈D(A), |v(Au)|≤c‖u‖. Then A*v is the unique continuous linear functional on E whose value on every u∈D(A) is v(Au). The bound may depend on A and v, not u. Remark 14 uses extension into complete R, so completeness of E,F is unnecessary. For bounded everywhere-defined A, the adjoint is precomposition on all F′.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type u | typing |
| F : Type v | typing |
| [NormedAddCommGroup E], completeness omitted: plan.md section 14 | ruled |
| [NormedSpace ℝ E] | standing |
| [NormedAddCommGroup F], completeness omitted: plan.md section 14 | ruled |
| [NormedSpace ℝ F] | standing |
| A : E →ₗ.[ℝ] F (explicit in definition/domain theorem, implicit in uniqueness theorem) | source |
| v : StrongDual ℝ F in domain theorem | source |
| c : ℝ in domain characterization | source |
| 0 ≤ c | source |
| u : A.domain in bound | source |
| hA : Dense A.domain in uniqueness theorem | source |
| v : (banachAdjoint A).domain in uniqueness theorem | source |
| u : A.domain in value identity | source |
| f : StrongDual ℝ E in uniqueness conclusion | source |
| u : A.domain in competing-functional identity | source |
| ∀ u, f u = v (A u), premise for uniqueness | source |
| T : E →L[ℝ] F in bounded-transpose theorem | source |
| p : Submodule ℝ E in bounded-transpose theorem; dense restriction generalization, plan.md section 14 | ruled |
| hp : Dense p | source |
| Output domain.carrier: continuity of v ∘ A on D(A) | source |
| Output domain.zero_mem′ | typing |
| Output domain.add_mem′ | typing |
| Output domain.smul_mem′ | typing |
| Output toFun: continuous extension in dense case, disclosed zero otherwise | typing |
| Output toFun.map_add′ | typing |
| Output toFun.map_smul′ | typing |

## Comparison

Verdict: PASS

Source against note: the source requires density for the adjoint's values; the Statement now makes that condition explicit and disclaims the zero fallback as a source adjoint. Its domain description remains valid even without density. Completeness is correctly removed: Remark 14 only needs the scalar codomain R complete. The note includes domain characterization, the evaluation identity, uniqueness, and the bounded transpose with equality of operator norms.

Note against Lean: the Spec definition uses continuity of v∘A on the domain with its inherited norm. `mem_banachAdjoint_domain_iff` proves precisely the displayed bound, with one c chosen before all u. Unlike the value theorem, this domain theorem needs no density. `banachAdjoint_apply_eq_and_unique` explicitly assumes hA and quantifies over every competing continuous functional. `toPMap_banachAdjoint_eq_precomp` concludes equality of partial maps, including the entire dual as domain, and norm equality. All three were read in `FunctionalAnalysis/UnboundedAdjoint.lean:70–135`.

Independent proof of the generalizations (plan.md section 14): a bounded functional on a dense subspace extends uniquely into R by limits, without completeness of E or F. Linearity follows by limits; uniqueness follows by continuity and density. For T restricted to dense p, v∘T is already a continuous extension, so the adjoint equals precomposition everywhere. The bound ‖T*‖≤‖T‖ is immediate; Hahn–Banach provides unit dual functionals norming each Tx, giving the reverse inequality. This works for normed E,F. The use is the book's general unbounded-operator theory and dense-core restrictions.

Definition checks, separately:

- Body: PASS. Dense branch extends precisely v∘A; non-dense branch is zero as disclosed.
- Carrier/type: PASS. A partial linear map F′⇀E′ on exactly the bounded-composition domain. The output bundle fields are inventoried above. The input LinearPMap is upstream, with a submodule domain and linear map on it; it imposes no continuity or closedness on A.
- Representatives: PASS. Domain subtypes encode membership, not equivalence classes; proof irrelevance removes dependence on membership proofs.
- Characterization: PASS in the source regime. The two-way domain characterization and uniqueness theorem establish the actual adjoint, not merely a consistent identity.
- Arbitrary choice: PASS with the stated boundary. Dense extension is unique, so internal choice cannot alter it. The non-dense branch is an arbitrary convention, expressly excluded from the source claim.

Counterexample testing of the boundary: on E=R², D(A)=R×{0}, A(x,0)=x into F=R, v=id belongs to the declared adjoint domain. The fallback gives zero, which does not satisfy the adjoint identity at (1,0). The Statement explicitly says it is not an adjoint in this case, so this is not a counterexample to its qualified claim. Dense whole-domain A=id on R gives a non-vacuous genuine adjoint.

The constant c may depend on A,v but not u, as in Brezis. The unique output depends only on A,v; bounded-transpose norms are exact, with no hidden constants. No integral, derivative or division traps arise. No false L∞ duality, weak L¹ subsequence assertion or compact-support ambiguity occurs. This is an actual characterization, not a weaker auxiliary theorem.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 for stale built book/status editions. Its five task-status warnings concern other notes; it also reports 392 upstream declarations without notes in aggregate. No target-specific warning or zero-argument Prop warning was printed for this note. No generated files were rewritten. This audit checked source text, signatures and definition bodies; it did not rebuild Lean. No other comparison or seeded-test fixture was read.
