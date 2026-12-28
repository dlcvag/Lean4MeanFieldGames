# Independent fidelity comparison (codex, 2026-11-27)

## Source reconstruction, recorded before reading the note body or Lean

Only citation metadata was consulted to locate sources. No other system's comparison or seeded-test answer was read. Bibliography keys were checked against `bibliography/mfgv10_nn.bib`; the Brezis key ending in 2010 identifies the 2011 Springer book in `literature/books/foundations/Brezis2011.pdf`.

Standing conventions: real scalars; continuous linear dual E'; weak convergence means convergence against every member of that dual, not weak-star convergence. Norm convergence uses the original norm. Chapter 3 works with Banach spaces unless explicitly stated otherwise. Brezis Proposition 3.32, p. 78, applied using §4.3, Theorem 4.10 and Remark 3 (pp. 95-97): scalar Lp is uniformly convex for every 1<p<∞. For every such p, every sequence f_n and f in Lp, weak convergence and convergence of ||f_n||p to ||f||p imply strong Lp convergence. Chapter 4 begins with a measure space, takes real-valued functions modulo a.e. equality, and assumes sigma-finiteness while explicitly noting it is not essential (p. 89). The endpoints 1 and infinity are not supplied by uniform convexity. No rate is given; no identification of the dual of L-infinity with L1 is permitted. General measures or vector values require a separate justification of any generalization.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter(s) | typing | Type universes do not restrict the mathematical spaces. |
| α : Type* | source | Underlying measure-space carrier. |
| MeasurableSpace α | source | The sigma algebra in the source measure space. |
| μ : Measure α | ruled | Arbitrary measure rather than the source standing sigma-finite measure; plan.md section 14, proof below. |
| p : ENNReal | typing | Encoding of the exponent; hp and hp_top enforce a finite real exponent. |
| [Fact (1 ≤ p)] | typing | Needed to synthesize the normed-space instance; follows from hp. |
| hp : 1 < p | source | Strict lower endpoint of uniform convexity. |
| hp_top : p ≠ top | source | With hp this is exactly p<infinity. |
| u : ℕ → Lp ℝ p μ | source | Arbitrary sequence of scalar real Lp elements. |
| u₀ : Lp ℝ p μ | source | Specified weak limit in the same space. |
| hweak | source | Convergence against the full continuous dual of Lp. |
| g : StrongDual ℝ (Lp ℝ p μ), inside hweak | standing | Every continuous linear functional, not merely integral test functions. |
| n : ℕ, inside both convergence maps | standing | Sequence index. |
| hnorm | source | Convergence of the norms to the norm of u₀; equivalent to the source upper bound under weak convergence. |

Verdict: PASS

## Source against note; note against Lean

This is the stated scalar Lp consequence of Proposition 3.32, not a vector-valued theorem. The production and challenge binders agree. The explicit `Fact (1 ≤ p)` is entailed by hp and has only an instance-synthesis role; it imposes no independent restriction. `p ≠ top` and `1 < p` encode precisely 1<p<∞. The conclusion is convergence in the norm topology, equivalent to ||u_n-u₀||p→0.

The citation to Theorem 4.10 should be read together with its proof and Remark 3 on p. 97: the displayed theorem is about reflexivity, while the following argument and Clarkson discussion establish uniform convexity. The note describes the result accurately and explicitly discloses the general-measure setting. Its norm-convergence assumption loses nothing relative to the limsup formulation for weakly convergent sequences, by weak lower semicontinuity.

## Independent proof of the allowed generalization

Scalar Clarkson inequalities are pointwise inequalities followed by integration, using only finite p-norms, and hold for arbitrary measures. They yield a positive uniform convexity modulus for Lp for 1<p<∞, independent of the measure space and of the two unit vectors. Applying the uniformly convex normed-space argument in the previous source proposition proves this result. Alternatively, all the countably many functions u_n and u₀ are supported, modulo null sets, on the union of their level sets where their absolute value exceeds 1/k; each such set has finite measure. Thus their countable union is sigma-finite. The isometric extension-by-zero subspace has the same weak convergence by Hahn–Banach extension of its functionals. Either argument justifies the general-measure extension under plan.md section 14. No vector-valued generalization is being silently made.

## Endpoints, definitions and junk values

The upper endpoint counterexample in the note is sound, but requires the full-dual explanation: any bounded functional on L-infinity restricts to a bounded functional on C([0,1]), hence a finite signed measure. The disjoint continuous tents f_n tend pointwise to zero and are uniformly bounded, so their integrals against each such measure tend to zero. Consequently they are weakly null in L-infinity. For u₀=1_[0,1/2] and disjoint tents to its right, u_n=u₀+f_n has norm 1 and distance 1 from u₀. This avoids the false identification (L-infinity)'=L1. Non-uniform convexity alone would not be a proof of endpoint failure; the supplied example is.

The lower endpoint also fails in general: on [0,1], the Rademacher functions r_n are weakly null in L1 (bounded test functions belong to L2 and their orthonormal coefficients tend to zero). Then u_n=1+r_n≥0 has L1 norm 1, weak limit 1, and L1 distance 1 from that limit. Thus neither excluded endpoint is being needlessly lost.

Mathlib `Lp ℝ p μ` is the subgroup of a.e.-equivalence classes of a.e. strongly measurable functions with finite eLpNorm, inspected in `MeasureTheory/Function/LpSpace/Basic.lean`. At these exponents its norm is the genuine finite Lp norm. There is no use of the integral's nonintegrable zero fallback, of an unguarded infinity-to-real coercion, or of a chosen representative in the statement. μ=0 and empty carriers legitimately give the zero space; μ on a singleton with u_n=u₀=0 also supplies an ordinary nonempty witness. No rate or uniform constant is concluded. There are no project-defined bundles in this signature, and no claim about bounded L1 sequences yielding weak subsequences.

## Mechanical warnings and audit limits

`python3 tools/mfg.py coherence` completed with no warning naming this statement and no zero-argument Prop warning for its closure. It exited 1 because the built book edition and `docs/ledger.csv` are out of date. The three task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; the aggregate notice reported 388 upstream declarations without notes. Those are not hidden hypotheses of this theorem. Nothing was regenerated. This is a fidelity audit, not a new kernel replay or proof approval; the actual production and challenge texts were inspected. No other comparison was read.

Final mechanical cross-check: the production and challenge declaration signatures are textually identical after whitespace normalization. The repository's `comparison_verdict` and `comparison_table_problems` validators accept this report's single verdict and binder table. These are read-only checks, not audit-recording commands.
