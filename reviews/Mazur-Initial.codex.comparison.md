# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis Exercise 3.4(2), p. 80, following Corollary 3.8, p. 61: for every weakly convergent sequence x_n⇀x, there exists z_n→x strongly with z_n∈conv{x_1,…,x_n} for every positive integer n. Zero-based indexing corresponds to conv{u_0,…,u_n}. Coefficients, finite supports and z_n may depend on the sequence, its limit, and n; no rate or fixed coefficients are prescribed.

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
| z : ℕ → E, existential conclusion | source | One sequence chosen in the successive finite convex hulls. |
| n : ℕ, membership for every n | source | Initial segment includes indices 0 through n. |

Verdict: PASS

## Source against note; note against Lean

Exercise 3.4(2) uses positive indices 1,…,n. The note explicitly shifts to 0,…,n, which is exactly `u '' Set.Iic n` in the production theorem and independent challenge. Their signatures agree. In particular n=0 gives the singleton {u_0}, rather than an empty convex hull. The conclusion is norm convergence of a single approximating sequence, with membership at every index. The source's Banach hypothesis is explicitly relaxed in the note.

## Independent proof of the allowed generalization

In a real normed space, Hahn–Banach separation identifies weak and strong closures of convex sets. Hence x is in the norm closure of the convex hull of the sequence. Put C_n=conv{u_0,…,u_n}. These sets increase and their union is the convex hull of the whole sequence, because every convex combination has finite support. Each C_n is nonempty and compact: it is the continuous image of the finite-dimensional compact probability simplex. Choose z_n minimizing distance to x in C_n. Given ε>0, some finite convex combination w has distance less than ε; it belongs to C_N for some N. For all n≥N the minimizing choice gives distance(z_n,x)≤distance(w,x)<ε. Completeness of E was never used. This proves the section 14 generalization independently.

## Definitions, witnesses and traps

No project-defined structure is hidden in the statement. The witness z depends on the whole sequence and its limit; the source imposes no causal algorithm or uniform coefficients. The conclusion does not mean that the arithmetic means necessarily converge, which would be a different claim. All convex combinations are finite; no quotient representative is chosen.

Take E=ℝ, u_n=x=0, z_n=0 for non-vacuity. The zero space is allowed too. There is no totalized derivative, integral, division or limsup in the statement. The compact-support and dual-identification traps do not arise; boundedness in L1 is not used to infer a weak subsequence. The exact initial-segment theorem, not a weaker closure-only statement, is formalized.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
