# Independent fidelity comparison: Lp-Intermediate-Convergence-Sub

## Source reconstruction recorded before note or Lean inspection

Auditor: codex. Date: 2026-11-23. This comparison is a fresh reconstruction; no earlier comparison or seeded audit fixture was read.

Source: Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), Chapter 4 pp. 89–91, Exercise 4.5(3) p. 119, and interpolation Exercise 4.4(2) pp. 118–119. I read the local book extraction before any note or target. The chapter starts with a measure space (Omega,M,mu), assumes sigma-finiteness while explicitly saying it is inessential, uses real-valued measurable functions, and identifies functions equal almost everywhere.

Exercise 4.5 fixes 1 <= p < infinity and 1 <= q <= infinity. For every sequence f_n in Lp intersect Lq and every f in Lp, if f_n converges to f in Lp and there is one finite constant C with norm_q(f_n) <= C for all n, then f is in Lr and f_n converges to f in Lr for every r between p and q other than q. The printed r-not-equal-q glyph is damaged in text extraction but the exclusion follows both the exercise and its mathematical content. The p endpoint is already the premise. No ordering p < q is imposed by the source. The infinity endpoint can be the bounded q endpoint. Exercise 4.4(2) gives norm_r(h) <= norm_p(h)^alpha norm_q(h)^(1-alpha) when 1/r=alpha/p+(1-alpha)/q and alpha in [0,1].

The uniform C depends on the entire input sequence and q, not on n. The interpolation exponent depends only on p,q,r. The conclusion is whole-sequence convergence, not merely existence of a convergent subsequence. Membership of the limit at q follows from a.e. subsequence extraction and Fatou (or essential supremum); no finite-total-measure premise is needed. General measures are permitted by plan.md section 14: the subsequence/Fatou/interpolation argument uses only the measure axioms, so the same proof works without sigma-finiteness. These are useful for restricted Lebesgue measures and periodic cells.

## Source against note and note against Lean

Inspected the note, `Challenges/AnalysisBase/Lp/IntermediateConvergence.lean:28`, and `lean/AnalysisBase/Lp/IntermediateConvergence.lean:38`. Their signatures agree. The note deliberately states a difference-bound project lemma rather than the full exercise: it needs no integrability assumption on g alone and treats the ordering p <= q < r. Its title and Statement name this scope, its Fidelity section calls it a project lemma, and its front matter has `project-lemma`. The decision of 22 November 2026 in plan.md section 7 permits this disclosed auxiliary result with the proof below. It must not count as the entire exercise. The phrase “Brezis's exponents are p < r < q” describes the relevant ordering only: the book itself allows the reverse ordering too, as my source reconstruction records. This is a minor attribution imprecision rather than an undisclosed restriction in this explicitly scoped project lemma. Subsequent inspection of the image of printed p.119 confirmed the extracted exclusion is r != q.

The arbitrary measure and normed abelian group are allowed by plan.md section 14. The proof applies scalar interpolation to the nonnegative measurable function x -> norm(f_n(x)-g(x)); no scalar multiplication in E, completeness, finite dimension, sigma-finiteness, or finite total measure is used. Normed abelian groups are a readable minimal setting for the difference estimate, serving the note's stated higher-integrability applications to vector-valued PDE data.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe for alpha | typing | universe parameter only |
| alpha : Type | standing | carrier of the measure space |
| MeasurableSpace alpha | standing | source sigma-algebra |
| mu : Measure alpha | ruled | plan.md section 14, general measures; source sigma-finiteness is unnecessary by the interpolation proof below |
| Universe for E | typing | universe parameter only |
| E : Type | ruled | plan.md section 14, normed targets; the scalar-norm proof below establishes the generalization |
| NormedAddCommGroup E | ruled | plan.md section 14, normed targets; subtraction and the scalar norm suffice in the proof below |
| p : ENNReal | source | convergence exponent, renamed consistently |
| q : ENNReal | source | intermediate exponent, the source's r in this ordering |
| r : ENNReal | source | bounded exponent, the source's q in this ordering |
| C : ENNReal | source | one nonnegative uniform bound |
| hp : 1 <= p | source | lower exponent bound |
| hpq : p <= q | ruled | decision of 22 November 2026 in plan.md section 7, explicitly scoped project lemma with this ordering; proof below |
| hqr : q < r | ruled | decision of 22 November 2026 in plan.md section 7, explicitly scoped project lemma with this ordering; the excluded bounded endpoint can fail, as checked below |
| hC : C != infinity | source | finiteness of the uniform bound |
| f : Nat -> alpha -> E | ruled | decision of 22 November 2026 in plan.md section 7, difference-bound project lemma; only the differences are relevant, as proved below |
| g : alpha -> E | ruled | decision of 22 November 2026 in plan.md section 7, difference-bound project lemma with no separate assumption on g; proof below |
| hconv : norm_p(f_n-g) tends to zero | source | norm convergence applied to the differences |
| n : Nat in hconv | typing | sequence parameter in the limit |
| hbdd : forall n, norm_r(f_n-g) <= C | ruled | decision of 22 November 2026 in plan.md section 7, explicitly disclosed difference-bound project lemma; interpolation proof below |
| n : Nat in hbdd | source | the bound is uniform for every sequence index |
| n : Nat in the conclusion | typing | whole-sequence convergence parameter |

No project-defined predicate or structure occurs in the target closure, so there are no hidden project bundle fields. Upstream notation is discussed below.

## Independent proof and endpoint checks

Put d_n=f_n-g. Finite r-seminorm forces d_n to be a.e. strongly measurable under the pinned definition. If p=q, use the premise. If p<q<r, choose theta in (0,1) with 1/q=theta/p+(1-theta)/r, taking 1/infinity=0. Scalar Holder interpolation yields norm_q(d_n) <= norm_p(d_n)^theta C^(1-theta). The right side tends to zero. This uses no normed scalar action on E and works on every measure space. C=0 causes no problem: both powers have positive exponents in the nontrivial case. The norm limit at zero also ensures that norm_p(d_n) is eventually finite; it is not necessary to demand membership for every finitely many initial terms.

p=1, p=q, and r=infinity are included. q=infinity cannot lie strictly below r in the selected ordering; this is not a finite-exponent restriction inserted into a valid same-range endpoint. Allowing q=r is genuinely false: on (0,1), for finite p<r take d_n=(n+1)^(1/r) times the indicator of (0,1/(n+1)). Its r-norm is one and its p-norm tends to zero. For r=infinity take just those indicators. Neither sequence converges in the bounded endpoint norm. The reverse ordering in the source is outside this disclosed project lemma, not silently claimed.

## Definitions, junk values, witnesses, and readability

I read Mathlib's `LpSeminorm/Defs.lean:69–161`: `eLpNorm` returns infinity for functions that are not a.e. strongly measurable; at a positive finite exponent it is the usual nonnegative integral power, and at infinity the essential supremum. `aestronglyMeasurable_of_eLpNorm_ne_top` verifies the note's measurability assertion. `AEStronglyMeasurable` means existence of a strongly measurable representative equal a.e.; its body was inspected. The finite hbdd therefore excludes a spurious nonmeasurable zero norm. p=0 is excluded. No total Bochner integral, derivative, real infimum, or division by zero is in the statement. ENNReal convergence agrees with ordinary finite seminorm convergence in the neighborhood of zero.

The objects are raw functions with conclusions invariant under a.e. modification. No arbitrary representative is fixed by the statement and there is no chosen constant or subsequence hidden in the conclusion. The only bound C is an input uniform in n; interpolation weights depend just on p,q,r. The hypotheses have examples: f_n=g=0, C=0 and any allowed exponents work on any measure space. The statement is readable standard interpolation mathematics, has the claimed whole-sequence conclusion, and does not assert compactness, vector duality, or strong convergence from L1 boundedness.

The root's read-only coherence run reported no nullary-Prop warning for this statement. No compilation or audit-record mutation was performed by this auditor; this is a fidelity comparison, not fresh build evidence. The unrelated aggregate coherence warnings do not supply evidence against this statement.

The reviewed target is true, transparently scoped as a project lemma, has all relevant endpoints in its stated range, and matches its challenge.

Verdict: PASS
