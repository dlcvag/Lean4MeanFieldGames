# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis Proposition 3.32, p. 78: in any uniformly convex Banach space E, for every sequence x_n and x∈E, weak convergence x_n⇀x and limsup ||x_n||≤||x|| imply norm convergence to x. The norm bound is asymptotic, not a bound ||x_n||≤||x|| at every n. Weak lower semicontinuity supplies the complementary liminf bound. No rate or uniform modulus in the conclusion is asserted.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter(s) | typing | Type universes do not restrict the mathematical spaces. |
| E : Type* | ruled | Real normed ambient space; plan.md section 14 permits the completeness-free extension proved below. |
| [NormedAddCommGroup E] | standing | Genuine normed additive group, not a seminorm with an unidentified kernel. |
| [NormedSpace ℝ E] | standing | Real vector space with a compatible norm. |
| [UniformConvexSpace E] | source | Uniform convexity, in the equivalent sphere formulation. |
| u : ℕ → E | source | The arbitrary sequence. |
| x : E | source | The prescribed weak limit. |
| hweak | source | Convergence against every continuous real linear functional. |
| f : StrongDual ℝ E, inside hweak | standing | The full continuous dual, as in Brezis §3.2. |
| n : ℕ, inside the convergence maps | standing | Sequence index; zero-based reindexing is harmless. |
| hnorm | source | The source limsup upper bound, expressed without totalized limsup. |
| ε : ℝ, inside hnorm | source | For every positive real tolerance. |
| 0 < ε, inside hnorm | source | Only positive tolerances are used. |
| eventually n, inside hnorm | source | The index threshold may depend on ε; it is not a bound at every n. |

Verdict: PASS

## Source against note; note against Lean

The normed-space extension is disclosed in the Fidelity section. The production and challenge signatures agree, and implement exactly the note's weak convergence plus asymptotic norm upper bound. Every ε>0 has an eventual bound ||u_n||≤||x||+ε. A weakly convergent sequence is bounded, so this is equivalent to the ordinary real limsup inequality. There is no unchecked `Filter.limsup` fallback. The conclusion uses norm neighborhoods of x.

## Independent proof of the allowed generalization

If x=0, the eventual norm upper bounds immediately give strong convergence. Otherwise set a=||x||>0 and λ_n=max(||u_n||,a). Hahn–Banach weak lower semicontinuity and the upper bound imply λ_n→a. Put v_n=u_n/λ_n and v=x/a; then ||v_n||≤1, ||v||=1 and v_n⇀v. Weak lower semicontinuity gives liminf ||(v_n+v)/2||≥1, whereas the triangle inequality gives an upper bound 1. Uniform convexity therefore forces ||v_n-v||→0, and rescaling proves u_n→x. All denominators are at least a>0. Completeness is unused; plan.md section 14 permits this normed-space theorem.

## Definitions, witnesses and traps

The inspected Mathlib `UniformConvexSpace.uniform_convex` quantifies ε>0, then δ>0, then two unit vectors separated by at least ε, and bounds their sum by 2-δ. The closed-ball version follows by normalization (also provided immediately below the class in `Analysis/Convex/Uniform.lean`); it is equivalent to Brezis's midpoint convention. This is an upstream class, not an opaque project bundle. Its modulus depends on E and ε, not on the two vectors. There are no other project-defined fields in this statement.

The theorem asserts convergence, not a rate uniform in u or x. Both the weak-convergence threshold and the eventual norm threshold may depend on the requested accuracy; this matches the source. The constant zero sequence in ℝ supplies non-vacuity. Uniform convexity is essential: in a non-uniformly-convex space norm convergence does not follow merely from weak convergence and convergence of norms. No integration or differentiation occurs. The theorem uses genuine weak convergence, makes no L-infinity dual identification, and does not claim that arbitrary bounded L1 sequences have weakly convergent subsequences.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
