# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis Theorem 3.18, p. 69: for every reflexive Banach space E and every norm-bounded sequence (x_n), there exist x∈E and a strictly increasing subsequence index map k:ℕ→ℕ for which x_{k(n)} converges weakly to x. Neither separability of E nor a prescribed limit is assumed. The proof passes to the separable closed linear span of the sequence. Theorem 3.19 on p. 70 is the converse; the forward statement must not claim to formalize that converse.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter(s) | typing | Type universes do not restrict the mathematical spaces. |
| X : Type* | standing | Real normed carrier; completeness follows from surjective canonical isometry. |
| [NormedAddCommGroup X] | standing | The normed additive group underlying the Banach space. |
| [NormedSpace ℝ X] | standing | Real scalar convention. |
| hX : Surjective (inclusionInDoubleDual ℝ X) | source | Reflexivity by the canonical bidual map, not by some arbitrary embedding. |
| u : ℕ → X | source | Arbitrary sequence in X. |
| hu : IsBounded (range u) | source | Norm boundedness of the whole sequence. |
| x : X, existential conclusion | source | The weak limit is found after the sequence is supplied. |
| φ : ℕ → ℕ, existential conclusion | source | One subsequence extraction shared by all functionals. |
| StrictMono φ | source | Strictly increasing indices; no repetition masquerading as a subsequence. |
| f : StrongDual ℝ X, universal conclusion | source | All continuous real linear functionals after choosing x and φ. |
| n : ℕ, convergence map | standing | The subsequence parameter. |

Verdict: PASS

## Source against note; note against Lean

The Fidelity section correctly cites Theorem 3.18 and expressly disclaims the full Eberlein–Šmulian equivalence. Production `ReflexiveGeneral.lean` and the independent challenge agree. The quantifier order is ∀u bounded, ∃x,∃φ, StrictMono φ and ∀f, convergence; in particular φ cannot depend on f. No separable-dual assumption leaked from the helper theorem into the target.

Completeness has not really been dropped: `inclusionInDoubleDual ℝ X` is the canonical evaluation map, whose norm-preserving version is inspected in Mathlib `Analysis/Normed/Module/DoubleDual.lean`. It is an isometry by Hahn–Banach. Its surjectivity identifies X isometrically with the Banach bidual, so X is complete. The source and Lean settings are therefore equivalent, without an extra ruling.

## Independent mathematical check and witness dependencies

Pass to M, the closed linear span of the range of u. It is separable and reflexive. Its dual is separable because M is reflexive and separable. A norm-bounded sequence in M then admits a weakly convergent subsequence; restriction of any X-functional to M proves the required convergence in X. The limit and subsequence may depend on u and X, but not on the later test functional. There is no uniform rate or bound claimed for the limit beyond what follows from weak lower semicontinuity.

## Definitions, non-vacuity and known traps

There is no project-defined bundle. The full continuous dual and canonical evaluation are used; the conclusion is weak convergence, not just weak-star convergence in the bidual. For X=ℝ and u_n=0, x=0 and φ(n)=n witness satisfiability. Zero-dimensional spaces cause no problem. `Bornology.IsBounded` on a normed space is ordinary norm boundedness. No derivative, integral, quotient representative or division appears in the target. The result does not apply to arbitrary bounded L1 sequences: reflexivity is essential. A constant index map is excluded by StrictMono. This is the full promised forward compactness result, rather than a finite-dimensional or separable special case.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
