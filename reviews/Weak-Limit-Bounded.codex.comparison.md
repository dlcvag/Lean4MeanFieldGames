# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis Proposition 3.5(iii), p. 58: for every sequence x_n weakly converging to x in E, the sequence of norms is bounded (and the proposition also states ||x||≤liminf ||x_n||). The bound may depend on the sequence; it is uniform only in n. The proof uses uniform boundedness on E', applied to evaluation at x_n. Since E' is complete even if E is not, the boundedness component has a natural normed-space extension, to be justified in the comparison if needed.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter(s) | typing | Type universes do not restrict the mathematical spaces. |
| E : Type* | ruled | Real normed ambient space; plan.md section 14 permits the completeness-free extension proved below. |
| [NormedAddCommGroup E] | standing | Genuine normed additive group, not a seminorm with an unidentified kernel. |
| [NormedSpace ℝ E] | standing | Real vector space with a compatible norm. |
| u : ℕ → E | source | The arbitrary sequence. |
| x : E | source | The prescribed weak limit. |
| hweak | source | Convergence against every continuous real linear functional. |
| f : StrongDual ℝ E, inside hweak | standing | The full continuous dual, as in Brezis §3.2. |
| n : ℕ, inside the convergence maps | standing | Sequence index; zero-based reindexing is harmless. |

Verdict: PASS

## Source against note; note against Lean

Brezis Proposition 3.5(iii) asserts boundedness and weak lower semicontinuity of the norm. This note expressly isolates boundedness; its title does not claim the other conjunct. It explains the removal of completeness. The production theorem in `WeakConvergence.lean` and its challenge have matching signatures. `Bornology.IsBounded (Set.range u)` is norm boundedness of the full range, including finitely many early terms, not just boundedness of scalar pairings or eventual boundedness.

## Independent proof of the allowed generalization

Let J:E→E'' be the evaluation isometry. The space E' is Banach for every real normed E. For each f∈E', convergence of f(u_n) makes the scalar sequence bounded. Apply uniform boundedness to the continuous functionals J(u_n) on the Banach space E'. This gives a common finite bound on their operator norms. Hahn–Banach gives ||J(u_n)||=||u_n||, so the range is bounded. No completeness of E is needed. This is the normed setting authorized by plan.md section 14, with an identified use in the weak convergence chain.

## Definitions, witnesses and traps

There is no project-defined bundle or fixed Prop assumption. `StrongDual` is the continuous real dual, `atTop` is the nontrivial natural-number filter, and E carries its norm topology. The implicit bound can depend on the entire sequence, with no claim that it depends only on the weak limit. For example a sequence starting at an arbitrarily large vector and then zero has weak limit zero; the statement correctly allows its bound to be arbitrarily large.

The constant zero sequence in ℝ witnesses satisfiability. No derivative, integral, division or liminf is used in this target. This does not reverse the implication: the unit vectors in ℓ1 are bounded but have no weakly convergent subsequence (Schur's property, or a separating bounded scalar sequence for any proposed subsequence). It does not confuse weak with weak-star convergence, where incompleteness of the predual can matter. The scalar continuous-dual tests are valid for arbitrary real normed E; no unsupported vector-valued Lp duality is asserted.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
