# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis Exercise 3.4(1), p. 80, following Corollary 3.8, p. 61: for every weakly convergent sequence x_n⇀x, there exists y_n→x strongly with y_n∈conv{x_i:i≥n} for every n. Convex hull means finite convex combinations, even of an infinite tail. The choice for each n may use the whole tail and the limit. No uniform bound on the size of its support or convergence rate is asserted.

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
| y : ℕ → E, existential conclusion | source | One chosen sequence of finite convex combinations. |
| n : ℕ, membership for every n | source | Every approximant uses only indices at least n. |

Verdict: PASS

## Source against note; note against Lean

The source is precisely Exercise 3.4(1), not just the weaker Corollary 3.8. The note acknowledges the Banach-to-normed extension. `exists_tendsto_convexHull_tail_of_weakly_tendsto` in `lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean` and its namesake challenge have identical binders and conclusions. `u '' Set.Ici n` is exactly the image of the indices i≥n, and the existential sequence lies in the convex hull, not merely its closure. `Tendsto y atTop (nhds x)` uses the norm topology on E. Weak convergence is tested against the full dual.

## Independent proof of the allowed generalization

For each n the weak closure of the tail contains x. Hahn–Banach separation in a real normed space implies that a convex set has the same weak and norm closure: a point outside its norm closure can be strictly separated from that closed convex set by a continuous functional. Thus x belongs to the norm closure of each tail's convex hull. Choose y_n in that hull within 1/(n+1) of x. This proves strong convergence without completing E. This setting serves normed functional analysis and the later existence arguments, as permitted by plan.md section 14.

## Definitions, witnesses and traps

There is no project-defined bundle in the statement. Mathlib's `convexHull ℝ` is the ordinary finite-convex-combination hull; an infinite generating set does not authorize infinite series. The witness y may depend on u and x; each y_n and its finite support may depend on n, with no uniform bound on support size or rate required by the statement. Classical choice in the proof only selects approximants satisfying those conditions and does not alter the asserted set.

For non-vacuity take E=ℝ and u_n=x=0, with y_n=0. Every tail is nonempty, including n=0. There are no derivatives, Bochner integrals, extended-real coercions or denominator fallbacks in the statement; the illustrative proof's denominator n+1 is positive. No compact-support, vector-valued duality or L1 subsequence inference is involved. The conclusion is the full tail theorem, and all hypotheses have standard mathematical meanings.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
