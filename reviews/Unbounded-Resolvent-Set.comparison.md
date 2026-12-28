# Fidelity comparison: Unbounded-Resolvent-Set

Auditor: codex (OpenAI). Date: 2026-11-29.

## Source premises and quantifiers

Evans, §7.4.1 opening and §7.4.1c, printed pp. 434 and 437, checked in literature/books/foundations/Evans2010.pdf. X is a real Banach space, D(A) a linear subspace, and A:D(A)→X linear and closed. For each real λ, λ∈ρ(A) iff λI−A:D(A)→X is one-to-one and onto. For such λ, Rλ is its inverse viewed as a bounded linear map X→X, with range in D(A); boundedness follows from the closed graph theorem. The inverse is unique, so depends only on A and λ, and satisfies A Rλ u=Rλ A u for every u∈D(A). Density of D(A), though proved for generators earlier, is not required in this independent definition. Neither nonclosed operators nor arbitrary fallback values are source resolvent operators.

This source reconstruction was written before opening the implementation or challenge. Citation-discovery searches had exposed excerpts of note prose; the mathematical reconstruction above is based on the source passages themselves. No other comparison or seeded fixture was read.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X | ruled | plan.md section 14 functional-analysis setting; the algebraic set can be formed in a normed space, with Banach completeness added for the bounded inverse. |
| [NormedAddCommGroup X] | typing | Real normed-space structure. |
| [NormedSpace ℝ X] | typing | Real scalar field as in Evans. |
| [CompleteSpace X], operator and spec only | standing | Source Banach assumption needed for the closed graph theorem. |
| A | source | Partially defined linear operator. |
| A.domain | source | Linear subspace D(A); upstream LinearPMap field, inspected explicitly. |
| A.toFun | source | Linear map from D(A) to X; upstream LinearPMap field. |
| A.domain zero closure | typing | Submodule representation of the linear domain. |
| A.domain add closure | typing | Submodule representation of the linear domain. |
| A.domain scalar closure | typing | Submodule representation of the linear domain. |
| A.toFun additivity | source | Linearity of A. |
| A.toFun scalar compatibility | source | Linearity of A. |
| l, or λ in set comprehension | source | Real spectral parameter. |
| hA in spec | source | Closed graph, indispensable to boundedness. |
| hl in spec | source | Bijectivity of λI−A. |
| u:X in first conjunct | source | Every right-hand side. |
| hu in first conjunct | typing | Proof that Rλu is in the domain, allowing A to be applied. |
| u:A.domain in second conjunct | source | Every domain vector for the left inverse. |
| u:A.domain in third conjunct | source | Every domain vector for commutation. |
| hu in third conjunct | typing | Domain membership proof for A(Rλu). |

## Comparison and adversarial checks

Inspected Spec/TimeSpaces/Semigroup.lean:117 and TimeSpaces/SemigroupGenerator.lean:258–335. There is no challenge for this definition note. The map used in the set comprehension is precisely u↦λu−Au on the subtype D(A), and Function.Bijective asks both injectivity and surjectivity. LinearPMap is upstream, not a project structure; its two fields are nevertheless expanded in the table. IsClosed means the graph is closed. No density premise is hidden.

Separate definition verdicts:
- Body: PASS. Membership is algebraic invertibility; the operator uses the inverse of the same linear map and includes its values back into X.
- Carrier/type: PASS with the explicit distinction in the Statement. The algebraic set is defined for any real normed X and any partial linear A. Evans's usual resolvent setting is the closed Banach case. The bounded operator definition adds CompleteSpace and tests closedness and membership; the note does not assert bounded inversion outside that case.
- Representative independence: PASS. There is no quotient representative; subtype domain-membership proofs are irrelevant to the value of A. Different proofs of bijectivity select the same inverse by uniqueness.
- Characterization: PASS on the advertised closed Banach locus. Surjectivity supplies inverse values; injectivity supplies uniqueness. The spec records both inverse directions, range membership, and commutation, not just compatibility with a single identity.
- Arbitrary choice: PASS on that locus. LinearEquiv.ofBijective uses classical choice, but its value is forced uniquely. Outside it the implementation explicitly returns zero; this is a documented totalization, not a claimed inverse.

Independent justification of the functional-analysis extension (plan.md section 14): the algebraic set needs no completeness or closedness just to express bijectivity. If A is closed and X Banach, the graph of R is the preimage of graph(A) under (x,y)↦(y,λy−x), hence closed; the closed graph theorem gives a bounded linear map X→X. Algebraically R(λu−Au)=u implies RAu=λRu−u=ARu for u∈D(A). Thus the unique operator depends only on A,λ; membership witnesses may depend on u but have no mathematical choice.

Adversarial fallback check: A=0 on all of X=ℝ, λ=0 is outside the resolvent and gives the fallback zero, which is not an inverse of the zero map. This does not contradict the note: hl fails there. At λ=1 the operator is the identity and every spec clause is inhabited and nontrivial. For a nonclosed A, algebraic membership must not be described as bounded resolvent membership; the Statement explicitly calls it bijectivity, and only asserts boundedness after the closed/Banach hypotheses. No integral, differential, or scalar-division convention enters. The definition is readable and does not conceal an existence theorem as a hypothesis.

Verdict: PASS — the algebraic set and guarded bounded inverse match the note; the fallback is excluded from every asserted inverse identity.

Mechanical check: `python3 tools/mfg.py coherence` completed with 989 notes and 0 problems. Its five task-status warnings concerned other notes; the aggregate notice of 388 undocumented upstream declarations was not a statement-specific warning. No nullary-Prop warning was printed for this statement. This is a fidelity audit, not a fresh compilation or kernel replay.

Known traps: no assertion here identifies the dual of L∞ with L¹, extracts weak subsequences from mere L¹ boundedness, or mistakes support on a restricted measure for compact support inside an open domain. Target-space and derivative/integral issues are addressed above.
