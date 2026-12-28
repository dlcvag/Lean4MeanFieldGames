# Fresh independent Codex fidelity comparison

Audit date: 2026-11-23. This report replaces prior text without reading it. The source-premises section below was written to this comparison file before opening any of the eight target notes (including metadata), challenge files, or production Lean. Source locations were supplied externally. No existing comparison or audit fixture was consulted. Rules read: plan.md sections 7 and 14.

## Source premises recorded first

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), local literature/books/foundations/Brezis2011.pdf, bibliography key brezisFunctionalAnalysisSobolev2010. Definitions printed p. 357 (PDF p. 372); Proposition 11.21 and its proof printed p. 360 (PDF p. 375). Scalar sequences are real (the complex-space discussion starts only in section 11.4). The index is the positive integers, a countably infinite discrete set. ell^1 consists of sequences whose sum of absolute values is finite, with the sum norm. ell^infinity consists of bounded sequences, with the sup norm. c consists of convergent real sequences, and c_0 of sequences tending to zero, both with the inherited sup norm. These are Banach spaces; c_0 is closed in c, and c is closed in ell^infinity.

The proposition has no contingent hypotheses: each of the four fixed spaces ell^1, ell^infinity, c, and c_0 is not reflexive. Reflexivity concerns surjectivity of the canonical map into the continuous bidual, not arbitrary vector-space isomorphism. The proof identifies c_0' with ell^1 and ell^1' with ell^infinity, so the canonical bidual embedding of c_0 misses the constant-one sequence; duality and closed-subspace inheritance give the remaining three. It does NOT identify (ell^infinity)' with ell^1. There are no quantitative constants or parameter-dependent witnesses in the proposition. Reindexing by the natural numbers including zero is harmless.

## Source, note, challenge, and production comparison

Inspected vault/AnalysisBase/Lp/Endpoint-Sequence-Spaces-Not-Reflexive.md, Challenges/AnalysisBase/Lp/SequenceSpaces.lean:36, and lean/AnalysisBase/Lp/SequenceSpaces.lean:287-461 after the source premises were written. The note's generated signature, independent challenge, and actual production declaration are the same closed conjunction. The author metadata is antigravity, so this OpenAI-family audit is independent.

The source proves FOUR spaces nonreflexive. This note's Statement explicitly enumerates THREE: ell^1, ell^infinity, and c_0. Its Fidelity section expressly says Brezis also includes c, which the Lean theorem omits. It therefore satisfies the three requirements of the owner's restricted-statement decision in plan.md section 7: its Statement names the covered spaces, is true as written, and Fidelity identifies the missing source case. The restriction is accepted as disclosed partial coverage; this comparison does not assert full coverage of Proposition 11.21. Neither p=1 nor p=infinity is lost. The title's endpoint terminology does not silently claim a theorem about every p or about c.

The nonreflexivity predicate is the right one: non-surjectivity of the canonical evaluation map J into the continuous bidual, where J(x)(phi)=phi(x). It is not the nonexistence of some abstract vector-space bijection. The carrier ell^1 is genuinely summable sequences; the ell^infinity carrier is genuinely bounded sequences. `ZeroAtInftyContinuousMap ℕ ℝ` is c_0: every map on discrete ℕ is continuous, compact subsets of ℕ are finite, and tending to zero along the cocompact filter is exactly sequence convergence to zero. All three carry their standard Banach norms.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| No free theorem binder or contingent hypothesis | typing | This is a closed conjunction of three facts, with no assumptions from which a contradiction can be inferred. |
| Fixed scalar ℝ | standing | Brezis's section 11.3 is over real scalars; complex spaces begin in section 11.4. |
| Fixed index ℕ | standing | A countably infinite sequence index; a shift identifies it with the book's indices 1,2,... . |
| Fixed space lp (fun _ : ℕ => ℝ) 1 | source | The source ell^1 carrier with sum norm. |
| Carrier membership Memℓp at 1 | source | Summability of the real sequence's norms, as required by ell^1. |
| Fixed space lp (fun _ : ℕ => ℝ) infinity | source | The source bounded-sequence carrier with sup norm. |
| Carrier membership Memℓp at infinity | source | Boundedness of the norms, as required by ell^infinity. |
| Fixed space ZeroAtInftyContinuousMap ℕ ℝ | source | Source c_0 with the inherited supremum norm. |
| Its upstream toFun field ℕ → ℝ | typing | Underlying sequence. |
| Its inherited continuity field | typing | Automatic for the discrete natural-number domain, imposing no restriction on sequences. |
| Its zero_at_infty' field | source | Convergence to zero, because cocompact ℕ equals the cofinite/atTop sequence filter. |
| Bidual functional and representing-vector quantifiers inside Surjective | source | For each continuous bidual functional, existence of a vector representing it is exactly the source's definition of reflexivity; each whole surjectivity assertion is negated. |
| Selection of the three displayed source spaces, omitting c | ruled | Owner's restricted-statement decision in plan.md section 7 (22 November 2026); the Statement and Fidelity explicitly disclose the omission. |

There is no project-defined bundle or field to expand. The upstream c_0 and lp membership fields have nevertheless been exposed above. `Function.Surjective` is a standard predicate on the concrete canonical map, not a zero-argument project Prop assumption.

## Own proof sketch and definitions

Using the standard identifications c_0'=ell^1 and ell^1'=ell^infinity, the sum functional on ell^1 defines a continuous bidual functional on c_0 that evaluates each coordinate functional at 1. Any representing vector would therefore be identically 1, contradicting membership in c_0. This proves c_0 nonreflexive. Since c_0 is a closed isometric subspace of ell^infinity, reflexivity of ell^infinity would force reflexivity of c_0. To see ell^1 nonreflexive directly, its unit coordinate sequence is bounded. Under a hypothetical reflexivity assumption it has a weakly convergent subsequence indexed by a strictly increasing phi. Pairing against the bounded sequence which is 1 on phi(2k) and 0 elsewhere gives alternate values 1 and 0 along that subsequence, contradicting weak convergence. This proves precisely the three claimed results. The production proof follows these three arguments.

Definition body PASS: lp at 1 and infinity uses the usual finite-norm carrier (Mathlib/Analysis/Normed/Lp/lpSpace.lean:77,89,371), and c_0 has the vanishing-at-infinity field (Mathlib/Topology/ContinuousMap/ZeroAtInfty.lean:45). Carrier/type PASS: standard real Banach sequence spaces with norm-continuous duals. Representative independence PASS: actual sequences are used; equivalence modulo counting-measure null sets would also be pointwise equality. Characterization PASS: the displayed non-surjectivity is exactly failure of reflexivity for these complete spaces. Choice PASS: the canonical map is fixed and no arbitrary isomorphism is used to define reflexivity.

## Witnesses, nonvacuity, and traps

There are no input-dependent constants and no existential output binder in the displayed conjunction. Each negated surjectivity entails a missing bidual element; the proof may construct it from the fixed space and standard duality. The zero sequence and every coordinate unit sequence inhabit all three spaces, so no empty carrier is involved. The constant-one sequence inhabits ell^infinity but not c_0, giving the decisive obstruction. No numerical, measure-zero, or empty-index trick is used.

No Bochner integral or fderiv appears in the public target. Series used internally have summability proofs from ell^1 membership, so no nonsummable-tsum zero convention supplies the contradiction. The proof correctly uses c_0'=ell^1, not the false claim (ell^infinity)'=ell^1. The bounded ell^1 sequence is assigned a weakly convergent subsequence only under the temporary reflexivity hypothesis being contradicted; it is not inferred from L¹ boundedness alone. Other compact-support and vector-valued target traps do not apply. This is a substantive, disclosed restricted theorem and not an auxiliary statement passed off as the full Proposition 11.21.

Mechanical evidence: the root's read-only coherence run reported no warning for this target and no zero-argument Prop warning; its exit 1 came solely from the generated book being out of date. No fresh build, kernel replay, audit/approval/review recording, or Git write was performed by this audit.

Verdict: PASS
