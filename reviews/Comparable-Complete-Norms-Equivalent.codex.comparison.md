# Independent codex fidelity comparison: Comparable-Complete-Norms-Equivalent

## Source-first reconstruction

Written on 2026-11-23 before opening the note, its Fidelity section, any relevant Lean or challenge, or any previous comparison. Source: `literature/books/foundations/Brezis2011.pdf`, canonical key `brezisFunctionalAnalysisSobolev2010`, Corollary 2.8, printed p. 35 / PDF p. 50. The real-vector-space convention is stated at the opening of Chapter 1, printed p. 1 / PDF p. 16.

Let E be a real vector space with two norms n1 and n2. Both normed spaces (E,n1) and (E,n2) are complete. Assume there exists a real C >= 0 such that, for every x in E, n2(x) <= C n1(x). Then there exists a real c > 0 such that, for every x in E, n1(x) <= c n2(x). Thus the norms are equivalent. The norms use the same addition and scalar multiplication; completeness is required separately in the two induced norm topologies, not in one common preselected topology. C may be zero on the zero space. The reverse-bound constant may depend on E, the two norms, and the given bound, but must be uniform in x. The source does not assume equivalence or continuity of the reverse identity in advance. Its proof applies the bounded inverse theorem to the identity from the first normed space to the second.


## Source against note

PASS. The note states the same real vector space, the same algebraic operations, two norms, completeness for both, a uniform one-sided norm bound, and a positive uniform reverse bound. The source writes C >= 0, whereas the note allows an arbitrary real C satisfying the bound. This is an equivalent formulation of the source's existence premise, not a new family of norm pairs: replace C by max(C,0), since n1(x)>=0. On a nonzero space the original inequality already forces C>0; on the zero space even a negative C causes no difficulty and any positive reverse constant works. Thus no case covered by Corollary 2.8 is removed and no extra assumption is introduced. The cited Banach/Sobolev use is within plan.md section 14.

## Note against Lean and challenge

PASS. Read `lean/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean:186` and the matching challenge at `Challenges/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean:43`. Their signatures agree. In particular, the explicit source declaration, unlike the compressed generated rendering, distinguishes `n₂.norm x <= C * n₁.norm x` from `n₁.norm x <= c * n₂.norm x`. The apparent identical norm symbols in the generated display do not mean that the actual theorem compares a norm with itself.

`hns₁` is a normed-space structure over `n₁.toSeminormedAddCommGroup`, and `hns₂` is over `n₂.toSeminormedAddCommGroup`. `hc₁` and `hc₂` refer to `n₁.toUniformSpace` and `n₂.toUniformSpace`, respectively. Thus neither compatibility nor completeness is accidentally checked only for the last installed instance. `hadd` identifies the additive-group structures and `hsmul` identifies the real scalar actions, precisely allowing the identity to be linear between the two normed realizations.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of E | typing | Carrier size only. |
| `{E : Type*}` | source | Carrier of the arbitrary source vector space; no dimension restriction. |
| `n₁ : NormedAddCommGroup E` | source | The first genuine norm and its induced metric/additive structure. |
| `n₂ : NormedAddCommGroup E` | source | The second genuine norm and its induced metric/additive structure. |
| `hadd : n₁.toAddCommGroup = n₂.toAddCommGroup` | source | Both norms are on one vector space, with the same addition. Equality of proof fields adds no condition by proof irrelevance. |
| `hns₁ : @NormedSpace ℝ E _ n₁.toSeminormedAddCommGroup` | source | The first norm is a norm on the real vector space, including scalar homogeneity. |
| `hns₂ : @NormedSpace ℝ E _ n₂.toSeminormedAddCommGroup` | source | The second norm is likewise compatible with the real vector-space operations. |
| `hsmul : hns₁.toSMul = hns₂.toSMul` | source | The source's two norms share one scalar multiplication. |
| `hc₁ : @CompleteSpace E n₁.toUniformSpace` | source | Completeness for the first norm. |
| `hc₂ : @CompleteSpace E n₂.toUniformSpace` | source | Completeness for the second norm. |
| `{C : ℝ}` | source | The witness for the source's one-sided bound; replacing it by max(C,0) recovers the printed nonnegative witness. |
| `hC : ∀ x, n₂.norm x <= C * n₁.norm x` | source | The assumed uniform comparison; it contains no reverse bound. |
| `x : E` inside `hC` | source | The assumed estimate is for every vector. |
| Existential `c : ℝ` | source | One reverse comparison constant, chosen before the vector. |
| Conclusion `0 < c` | source | The source requires strict positivity. |
| Universal `x : E` in the conclusion | source | The reverse estimate holds on all of E. |
| Conclusion `n₁.norm x <= c * n₂.norm x` | source | Exactly the source's reverse norm inequality. |

There are no project-defined structures or bundles in the theorem's signature, hence no hidden project fields to classify. `NormedAddCommGroup`, `NormedSpace`, and `CompleteSpace` are upstream structures, not ad hoc records carrying a desired conclusion. Their roles are mathematical assumptions, not merely typechecking conveniences.

## Definitions, witnesses, and adversarial checks

Definition bodies and carriers: PASS. Mathlib's `NormedAddCommGroup` supplies a genuine metric and `dist x y = norm(-x+y)`; `NormedSpace` extends `Module` with the scalar norm inequality, from which homogeneity follows. Both norms therefore characterize ordinary real norms rather than seminorms with invisible null vectors. The private proof-only `NormedCopy (E) := E` changes the type name so that two distinct norm instances can coexist; it adds no hypothesis or mathematical object to the public statement.

Representative independence and choice: PASS. There is no quotient or chosen representative. The underlying identity uses the two explicit algebra-compatibility hypotheses. The proof obtains a bounded inverse of that identity; any construction choice affects only the permitted existential constant, not the statement's meaning. Its concrete choice is the inverse operator norm plus one, so c remains positive even on the zero space.

Witness dependence: PASS. The result has `exists c > 0, forall x`, not `forall x, exists c`. The constant depends on the pair of Banach norms (and may be constructed using the bound C), never on the tested vector.

Vacuity and boundary cases: PASS. Take E=R, both structures the usual absolute-value norm, the same operations, C=1, and c=1. More generally equivalent norms on a Banach space satisfy the premises. The zero space is included; neither nontriviality nor C>0 is imposed. There is no missing finite-/infinite-dimensional endpoint, no restriction to a concrete Euclidean space, and no weakened “continuous identity” conclusion replacing the quantitative estimate.

Junk values and known traps: PASS. No `fderiv`, integral, `tsum`, division, or `finrank` occurs in the public statement. Operator norms in the proof are taken only on continuous linear maps. The scalar-duality, vector-valued-target, compact-support, and L1 weak-subsequence traps are inapplicable here. Readability is standard functional analysis; the explicit instance equalities implement “the same vector space” rather than additional mathematics.

Verdict: PASS


## Independence and mechanical scope

The note records `authored_by: ["antigravity"]`; this comparison is by codex. No earlier comparison or audit verdict was read. Only this comparison file was changed for this note. No build, audit/approve/review/object command, review-record update, commit, or push was performed.

The coordinating auditor supplied the result of a read-only coherence run: no warning specific to the requested notes and no zero-argument `Prop` warning. The global command exited 1 because of a stale generated book edition. It also reported three unrelated GPSM task-status warnings and an aggregate 331 upstream declarations missing notes. Those global findings do not certify these statements and are not silently treated as a clean global gate. This comparison independently inspected the mathematical statements and relevant definitions; it does not claim a fresh compilation or kernel replay. Existing generated “proof checked” labels were treated as status data, not as evidence of source fidelity.

Read-only `mfg.py fingerprint` result for this inspection: `723bfc65842b8a4ee35490491aa3c77bd792e10213b5ca34360a8bc8cfee1603`. No record was made against it. Read-only form validation returned one PASS verdict line and no binder-table problems.
