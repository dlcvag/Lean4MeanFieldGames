# Fidelity comparison: Reflexive-Quotient

Auditor: codex. Source-first reconstruction recorded before reading the note body, Lean declaration, or challenge.

## Source premises and quantifiers

Brezis (2011), §11.2, Proposition 11.11, p.355. For every real reflexive Banach space E and every closed linear subspace M⊆E, the quotient Banach space E/M, with its usual cosets and quotient norm inf_{m∈M}‖x−m‖, is reflexive. Reflexivity is surjectivity of the canonical embedding of E/M into its bidual. Each representing quotient vector may depend on the bidual functional. No complementedness, finite codimension, or separability is assumed. The source proof identifies (E/M)′ canonically with M⊥⊆E′ and uses reflexivity of closed subspaces and the dual reflexivity equivalence.

Source inspected: `literature/books/foundations/Brezis2011.pdf`; citation key `brezisFunctionalAnalysisSobolev2010` resolves in `bibliography/mfgv10_nn.bib` to this 2011 book (the key is unchanged).


## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `E` | typing | Lean universe bookkeeping. |
| `{E : Type*}` | source | The arbitrary space E of Proposition 11.11. |
| `[NormedAddCommGroup E]` | standing | The source's normed additive structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention and norm compatibility. |
| `hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` | source | Reflexivity in the source's canonical sense. |
| `ξ : E′′` in hE | source | Every continuous bidual functional. |
| `x : E` witnessing hE at ξ | source | Representation by a vector, depending on ξ. |
| `M : Submodule ℝ E` | source | Arbitrary linear subspace M. |
| `hM : IsClosed (M : Set E)` | source | Explicit closedness in Proposition 11.11. |
| `Φ : (E/M)′′` in the conclusion | source | Every quotient bidual functional. |
| `q : E/M` witnessing the conclusion at Φ | source | Representing coset may depend on Φ. |

No project-defined bundle is used. `Submodule` encodes precisely a subset containing zero and closed under addition and real scalar multiplication; `StrongDual` means continuous linear scalar functionals. Neither is a bundle of hidden reflexivity assumptions.

## Source, note, and Lean

The note identifies Proposition 11.11 at printed p.355 correctly. Its Statement defines reflexivity by canonical surjectivity and explicitly says real normed E; its Fidelity explains the absent completeness typeclass. This does not enlarge the mathematical class of reflexive spaces: J_E is an isometry by Hahn–Banach, and surjectivity identifies E isometrically with the Banach space E′′, which implies E is complete. Thus the source's Banach premise already follows from hE. There is no missing hypothesis or unsupported generalization.

The theorem in `lean/AnalysisBase/FunctionalAnalysis/Quotients.lean:222` and independent target in `Challenges/AnalysisBase/FunctionalAnalysis/Quotients.lean:48` have the same assumptions and conclude surjectivity of the actual canonical embedding of the quotient. They do not merely assert that the quotient has some bidual isomorphism. They do not assume M complemented or finite-codimensional.

Independent proof sketch (also verifies omission of completeness does not mask a proof gap): let A:(E/M)′→M⊥ be the canonical linear isometric equivalence f↦f∘π. Given Φ∈(E/M)′′, transport it to Φ∘A⁻¹ on M⊥⊆E′. Hahn–Banach extends it to Ψ∈E′′. By hE, Ψ(g)=g(x) for some x∈E. Then for every f∈(E/M)′, Φ(f)=Ψ(Af)=(Af)(x)=f([x]). Hence Φ=J_{E/M}([x]). This uses no completeness theorem and proves the full conclusion. The extension and x can depend on Φ; their possibly noncanonical choices disappear because the resulting evaluation coset is determined by Φ. No uniform representative is promised and no constants occur.

## Definitions, vacuity, junk values, and traps

Definition-body check: PASS. The quotient is by x−y∈M and the dual embeddings are evaluation. Carrier/type check: PASS. The quotient norm is the usual infimum distance to M, separated because M is closed. Representative independence: PASS. Every quotient functional f has f([x]) unchanged on cosets; the proof identifies evaluation at the coset, not at an arbitrary ambient representative. Characterization check: PASS. Canonical surjectivity is exactly source reflexivity. Arbitrary-choice check: PASS. The public theorem is a proposition about a canonical map; it contains neither a chosen complement nor a fallback representative.

For concrete non-vacuity, E=ℝ² and M a coordinate axis give a reflexive one-dimensional quotient. M=0 yields E, while M=E yields the zero space, and both satisfy the conclusion. More generally closed subspaces of ℓ² need not be finite-dimensional, and the statement includes their quotients. Submodule 0∈M and the existence of representatives ensure quotient infima have nonempty competitor sets; the distance values are bounded below. No junk integral, derivative or zero division enters. No claimed identification of an L∞ dual with L¹ appears. No L¹ weak-subsequence, restricted compact-support, or vector-valued regularity assumption is being smuggled in. This is an ordinary, useful quotient-reflexivity theorem and is not a weak substitute.

## Mechanical warnings

The root auditor ran read-only `python3 tools/mfg.py coherence` for this batch. It exited 1 because the built book edition is out of date. Its only open-task warnings concerned unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters; it also summarized 331 upstream declarations without notes. It emitted no statement-specific warning for this note and no zero-argument `Prop` warning for its statement closure. These unrelated repository findings do not supply a premise or alter this statement. No build or ledger write was performed for this comparison.

Verdict: PASS — The canonical quotient reflexivity statement matches Proposition 11.11; the omitted completeness assumption is logically implied by the retained reflexivity assumption.
