# Fidelity comparison: Exists-Strong-VI-Of-Regularized-Strong-VI

Auditor: codex (OpenAI), 2026-12-05.

## Premises and quantifiers

The note has `sources: []` and explicitly says no source prints this result. There are therefore no external source premises or standing conventions to reconstruct; this is a project lemma under plan.md section 7, Restricted statements and project lemmas.

For every real normed space X with surjective canonical double-dual inclusion, closed convex K, monotone total dual-valued A,B on K, additionally hemicontinuous A on K, positive real sequence epsilon tending to zero, and sequence u in K with one common real norm bound C, suppose every u_n solves the strong VI for A+epsilon_n B against every v in K. There must exist one point u0 in K and one strictly increasing subsequence map phi, working simultaneously for every continuous linear functional, with weak convergence and the strong VI <A(u0),v-u0> >= 0 for every v in K.

Process limitation: the initial full note read exposed its generated Lean signature before this premises reconstruction was written. This reconstruction precedes inspection of the actual implementation and challenge, but is not a pristine blind source-first audit. No other system's comparison or seeded fixture was read.

## Binder and hypothesis inventory

Mathematical parameters of these explicitly source-free project lemmas are classified under the section 7 ruling, not attributed to a nonexistent printed source. Expanded predicate rows apply at every occurrence, including the conclusion.

| Binder or hypothesis | Classification |
|---|---|
| X : Type u; arbitrary real normed-space carrier | ruled (plan.md section 7, project-lemma ruling) |
| [NormedAddCommGroup X] | ruled (plan.md section 7, project-lemma ruling) |
| [NormedSpace ℝ X] | ruled (plan.md section 7, project-lemma ruling) |
| Universe u | typing |
| hX : surjectivity of the canonical inclusion X → X double dual | ruled (plan.md section 7, project-lemma ruling) |
| hX expansion: every ξ in X double dual has some x : X with J(x)=ξ | ruled (plan.md section 7, project-lemma ruling) |
| K : Set X | ruled (plan.md section 7, project-lemma ruling) |
| hK : Convex ℝ K (all endpoints and nonnegative coefficients with sum 1) | ruled (plan.md section 7, project-lemma ruling) |
| hK_closed : IsClosed K in the norm topology | ruled (plan.md section 7, project-lemma ruling) |
| A : X → StrongDual ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| B : X → StrongDual ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| hA : IsMonotoneOperator K A | ruled (plan.md section 7, project-lemma ruling) |
| hB : IsMonotoneOperator K B | ruled (plan.md section 7, project-lemma ruling) |
| ε : ℕ → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hε_pos : ∀ n : ℕ, 0 < ε n | ruled (plan.md section 7, project-lemma ruling) |
| hε : Tendsto ε atTop (nhds 0) | ruled (plan.md section 7, project-lemma ruling) |
| u : ℕ → X | ruled (plan.md section 7, project-lemma ruling) |
| hu : ∀ n : ℕ, u n ∈ K | ruled (plan.md section 7, project-lemma ruling) |
| hvi: n : ℕ, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| hvi: v : X, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| hvi: v ∈ K | ruled (plan.md section 7, project-lemma ruling) |
| hvi: 0 ≤ ((A + ε n • B)(u n))(v − u n) | ruled (plan.md section 7, project-lemma ruling) |
| C : ℝ, a single bound for the entire sequence | ruled (plan.md section 7, project-lemma ruling) |
| hbound : ∀ n : ℕ, ‖u n‖ ≤ C | ruled (plan.md section 7, project-lemma ruling) |
| IsMonotoneOperator: v₁ : X, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| IsMonotoneOperator: v₁ ∈ D (or K) | ruled (plan.md section 7, project-lemma ruling) |
| IsMonotoneOperator: v₂ : X, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| IsMonotoneOperator: v₂ ∈ D (or K) | ruled (plan.md section 7, project-lemma ruling) |
| IsMonotoneOperator: 0 ≤ (A v₁ − A v₂)(v₁ − v₂), likewise B | ruled (plan.md section 7, project-lemma ruling) |
| Conclusion: ∃ u₀ : X | ruled (plan.md section 7, project-lemma ruling) |
| Conclusion: ∃ φ : ℕ → ℕ | ruled (plan.md section 7, project-lemma ruling) |
| Conclusion: u₀ ∈ K | ruled (plan.md section 7, project-lemma ruling) |
| Conclusion: StrictMono φ (∀ m < n, φ m < φ n) | ruled (plan.md section 7, project-lemma ruling) |
| Conclusion: ∀ f : StrongDual ℝ X, weak scalar convergence along φ | ruled (plan.md section 7, project-lemma ruling) |
| Convergence sequence index n : ℕ | ruled (plan.md section 7, project-lemma ruling) |
| Conclusion VI: ∀ v : X with v ∈ K | ruled (plan.md section 7, project-lemma ruling) |
| hA_hemi : IsHemicontinuousOperator K A | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: u : X, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: u ∈ D (or K) | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: v : X, universally quantified | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: v ∈ D (or K) | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: w : X, arbitrary duality test direction | ruled (plan.md section 7, project-lemma ruling) |
| IsHemicontinuousOperator: t : ℝ and continuity on the closed interval [0,1] | ruled (plan.md section 7, project-lemma ruling) |
| Conclusion VI: 0 ≤ (A u₀)(v − u₀) | ruled (plan.md section 7, project-lemma ruling) |

## Source, note and Lean comparison

This is explicitly tagged as a project lemma and makes no source-theorem claim. The statement in `lean/AnalysisBase/Monotone/VanishingRegularization.lean` agrees with its same-named challenge in `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean` and with the note, including every binder in the table. The order is one existential u₀ and one subsequence φ before the universal dual test f and VI test v. The bound C is common to all n, not chosen separately for each term. K is closed in the norm topology and convex. No explicit completeness instance or separability hypothesis is silently imposed. The real strong dual here is the actual continuous dual; “strong” in StrongDual does not mean norm convergence of the sequence.

The definitions in `lean/AnalysisBase/Spec/Monotone/Basic.lean` are ordinary predicates, not opaque bundles. Monotonicity means nonnegativity of the pairing of differences at every pair of domain points. Coercivity means existence of a domain base point and divergence of that difference pairing divided by the norm at infinity within the domain. Hemicontinuity tests every direction along each endpoint segment on [0,1]. Only the predicates used in this statement are relevant; no additional fields are hidden.

For these supporting definitions: body PASS; carrier/type PASS (total maps into the actual continuous real dual); representative independence PASS (no quotient representatives involved); characterization PASS for the explicitly stated project conventions; arbitrary-choice independence PASS (no fallback or `Classical.choose` in their bodies). Coercivity has an existential witness, not a definition that chooses one.

As an additional provenance check, the linked definition notes cite `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition `def:prelim`, lines 784–795. It assumes a reflexive Banach space and a convex operator domain; (a) quantifies all pairs of domain points, (b) chooses one domain base point for the norm-at-infinity limit, and (c) quantifies both domain endpoints and every direction in X. The project predicates retain those formulas, extend to total operators, and omit reflexivity/convexity where unnecessary. Section 14 permits the normed-space setting; the proof below works there without those assumptions. On nonconvex sets hemicontinuity deliberately controls values on the entire segment, as the current target note explicitly explains. These observations check dependency semantics, not a claim that the paper prints the present project lemma.

## Independent proof sketch

The canonical inclusion J into the double dual is an isometry by real Hahn–Banach. Its surjectivity makes X isometric to the complete double dual, so completeness follows without an extra hypothesis. Boundedness gives weak relative sequential compactness in this reflexive space by Eberlein–Šmulian. In particular there is one subsequence working for all dual tests, not a family of subsequences depending on f. A closed convex set is weakly closed by separation, so the extracted limit u₀ lies in K. Equivalently Mazur convex combinations of tails remain in K and converge in norm.

For fixed v in K, monotonicity and ε_n ≥ 0 turn the regularized strong VI into
`0 ≤ (A v)(v − u_n) + ε_n (B v)(v − u_n)`.
Along the selected subsequence, weak convergence tested at the fixed continuous functionals A(v) and B(v) sends these two evaluations to their corresponding evaluations at u₀. The second evaluation converges to a finite number, so multiplying it by ε along the subsequence tends to zero. Strict increase of φ ensures φ(n) tends to infinity and ε_{φ(n)} still tends to zero. The limit therefore gives `0 ≤ (A v)(v − u₀)` for every v in K. No estimate for B(u_n) and no continuity of B as an operator is needed.

For the strong conclusion, fix v in K and test the weak VI at w_t=u₀+t(v−u₀), 0<t≤1. Convexity puts w_t in K. Dividing by the strictly positive t yields `(A w_t)(v−u₀) ≥ 0`. Hemicontinuity of A for endpoints u₀,v and direction v−u₀ permits t to decrease to zero and yields `(A u₀)(v−u₀) ≥ 0`. This is the claimed strong VI, not strong convergence of the subsequence. The actual proof calls the weak existence result and the matching Minty lemma.

## Witness dependence, vacuity and known traps

The witnesses u₀ and φ may depend on the given sequence and problem data; they must not depend on the later choices of f or v, and the Lean quantifier order enforces this. There is no asserted universal convergence rate, uniqueness, or bound independent of the input C. A simple satisfiable model is X=ℝ, K=ℝ, A=B=0, u_n=0, C=0 and ε_n=1/(n+1). All assumptions hold and u₀=0, φ=id work. Nonemptiness of K and nonnegativity of C follow from hu and hbound at n=0, so separate assumptions would be redundant. Empty K or negative C cannot secretly make the intended theorem vacuous in every case.

Strict positivity of ε is stronger than necessary, but the note explicitly identifies this restriction and the challenge states it consistently. Zero regularization is not an omitted exponent endpoint of section 14; section 7 permits this clearly labelled project helper. The argument above also works for nonnegative ε, as the note acknowledges. The result assumes the approximate solutions and their bound; it does not claim to construct them. Those are genuine inputs of the announced compactness/limit step, not the unregularized conclusion hidden as an assumption.

No derivative, integral, or zero-denominator expression occurs in the target or its operator predicates. The auxiliary Minty division, when used, has t>0. There is no inference that an arbitrary bounded L¹ sequence has a weakly convergent subsequence: reflexivity is an explicit essential premise. Nor is (L∞)* identified with L¹. The operator values are continuous scalar linear functionals, and X has the required real normed-space structure and reflexivity for compactness. Compact support and boundary support traps do not occur. All hypotheses have ordinary functional-analytic meanings and the abstraction serves the stated regularization scheme.


## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 for three global freshness problems: built book edition, built status edition, and docs/ledger.csv. It also warned about five unrelated open paper tasks (FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters), and reported 422 upstream declarations without notes. None was a warning for this statement. No zero-argument Prop warning was printed for its closure. The relevant local definitions were also inspected directly; none hides an assumed fixed theorem. This is a statement/fidelity review, not a fresh compilation or kernel replay. No generated record was changed.

Verdict: PASS

The mathematical statement, note and inspected Lean agree under the declared project conventions; the proof sketch establishes the project lemma. This verdict has the source-first process limitation disclosed above.
