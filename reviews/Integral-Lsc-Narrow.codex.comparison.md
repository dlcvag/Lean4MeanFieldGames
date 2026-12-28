# Fidelity comparison: Integral-Lsc-Narrow

Auditor: codex.

Source premises reconstructed before opening the Lean or challenge

Local source: literature/books/foundations/Bog07-Vol2.pdf and its text transcription; bibliography key Bog07 checked. Corollary 8.2.5 (p. 185) fixes a completely regular space and a weakly convergent net of Borel probability measures whose limit is tau-additive (e.g. Radon). For every bounded real lower semicontinuous function, its integral at the limit is at most the liminf of the integrals. Proposition 8.9.8 (pp. 215–216) treats bounded Baire/Borel functions and, for nonnegative lower semicontinuous functions on completely regular spaces, lower semicontinuity of integration against the positive and negative variations and total variation on tau-additive/tight measures. These printed results do not themselves assert an unbounded extended-real functional on all metric-space probability measures.

Theorem 8.9.3(i) (p. 213) says that on a compact space the probability-measure spaces P-sigma=P-tight and P-tau=P-Radon are weakly compact. The setting uses the source's topological measure conventions; on compact metric spaces every Borel probability measure is Radon, so there is no distinction among these classes. The proof uses Banach–Alaoglu and Riesz. Neither tightness on an arbitrary noncompact space nor mere L1 boundedness is the assertion.


## Binder and hypothesis classification

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| [MetricSpace X] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| [MeasurableSpace X] | typing |
| [BorelSpace X] | standing |
| f : X → EReal | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hf : LowerSemicontinuous f | source |
| hbdd : ∃ c : ℝ, ∀ x, (c:EReal)≤f x | ruled (plan.md section 7, Restricted statements and project lemmas) |
| c : real witness in hbdd | ruled (plan.md section 7, Restricted statements and project lemmas) |
| x : every point in the lower-bound assertion | source |
| μ : every ProbabilityMeasure X in the functional | source |
| x : integration variable | typing |

Verdict: PASS

The note correctly marks this as a project lemma and describes both extensions beyond the bounded-source statements: extended-real costs bounded below by a finite real constant, and all Borel probability measures on arbitrary metric X. `lean/AnalysisBase/Transport/NarrowConvergence.lean:305` and the challenge agree, including the explicit real type of the lower-bound witness and the EReal coercions before subtraction. No compactness, separability or completeness hypothesis has been added or silently assumed.

Independent proof valid at this generality: for every open U in a metric space, there are increasing bounded continuous functions converging pointwise to 1_U (use min(1,n dist(x,X\U)); handle U=X separately). Monotone convergence implies μ(U) is the supremum of their continuous narrow integral functionals, hence is lower semicontinuous even without Radon or separable-support assumptions. For nonnegative lower semicontinuous g, the dyadic approximants

    2^(−n) Σ_{k=1}^{n*2^n} 1_{g>k*2^(−n)}

increase to g; all their level sets are open. Each integral is lower semicontinuous as a finite positive sum of open-set mass functionals; their supremum is lower semicontinuous by monotone convergence. For the given f choose C=max(−c,0), put g=f+C≥0, and subtract C from its integral. This equals the displayed positive-part-minus-negative-part functional and preserves lower semicontinuity in EReal. This proof establishes the exact metric generality rather than assuming the source's tau-additivity premise is automatic on arbitrary spaces.

Definition body: PASS, EReal.toENNReal is the nonnegative part, and applying it to −f gives the negative part. Carrier/type: PASS, lower Lebesgue integrals in ENNReal are embedded into EReal before subtraction. Representative independence: PASS, integration is insensitive to almost-everywhere changes for each fixed measure; the hypothesis itself intentionally concerns a pointwise lower semicontinuous representative. Characterization: PASS, the result is the usual extended Lebesgue integral on the stated class. Arbitrary choice: PASS, the integral does not depend on which finite lower bound c is chosen. The lower bound implies f never equals −∞ and f⁻≤max(−c,0). Since μ has mass one, its negative integral is finite. Therefore neither infinity-minus-infinity nor a Bochner zero fallback can occur. f≡+∞ correctly yields +∞; f≡−2 yields −2, rather than zero.

Quantifiers: the same f and its uniform bound apply to every μ. The proof's C may depend on f and its lower-bound witness, but is absent from the conclusion; no measure-dependent bound is required. Nonvacuity holds with X=ℝ and f=0 or f(x)=x², and the theorem also allows genuinely infinite positive integrals. Empty X gives the legitimately empty probability-measure space. The topology was checked in Mathlib's ProbabilityMeasure definition: it is induced from narrow convergence of finite measures, not total variation. There are no project bundles in this signature. Readability and strength match the transport application; there is no false inference from L1 boundedness or a claim of weak compactness, and the other listed compact-support and duality traps do not occur.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. No closure or argument-free Prop warning was emitted for this statement. The command exited 1 for stale built book and status editions; five warnings concerned unrelated paper tasks, and 422 upstream declarations without notes were reported in aggregate. None is an extra hypothesis here. No generated output was rewritten. This is a fidelity review, not a new compilation or kernel replay. No other comparison or seeded expected verdict was read.
