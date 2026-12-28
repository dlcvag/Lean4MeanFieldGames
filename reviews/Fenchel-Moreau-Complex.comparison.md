# Fidelity comparison — Fenchel–Moreau over complex normed spaces

Auditor: codex. Date: 2026-11-24.

## Source premises reconstructed before reading the note or Lean

This reconstruction was written to `/tmp/fenchel-moreau-complex-source-first-codex.md` before opening the note body, formal statement, or any earlier comparison of this note. It uses the actual local `literature/books/foundations/Brezis2011.pdf`, printed §11.4 pp.361–363 (PDF pages 376–378), particularly Proposition 11.25 on p.363. The proposition's PDF page was inspected visually because text extraction loses the negation in “not identically +infinity”. The real antecedent is Theorem 1.11, §1.4 p.13; §1.4 p.11 states the standing normed-space setting and real convexity convention.

E is a complex normed vector space. Its realification E_R has the same points, addition, norm and topology, with only scalar multiplication restricted to the real scalars. E* is the space of continuous COMPLEX-linear functionals E→C. Pairing is evaluation, and the conjugate uses its REAL PART, not a complex order or conjugate-linear functional. Proposition 11.22 identifies E* with the real continuous dual by L↦Re L; the inverse of a real functional ell is L(x)=ell(x)-i ell(ix). No completeness or reflexivity of E is needed for this statement: §11.4 transfers the Chapter 1 normed-space results.

For every function phi:E→(-infinity,+infinity], assume: (1) phi is convex under REAL convex combinations, equivalently its epigraph in E_R×R is convex; (2) phi is lower semicontinuous in the norm topology; (3) phi is not identically +infinity, equivalently there exists x0 with finite phi(x0). The codomain also forbids -infinity at every point. Define phi*(L)=sup_(x∈E)(Re L(x)-phi(x)). The biconjugate is restricted back to E, as in §1.4 p.13: phi**(x)=sup_(L∈E*)(Re L(x)-phi*(L)). It is not an assertion on arbitrary points of E**. Proposition 11.25 concludes equality of functions phi**=phi, so equality holds for EVERY x, including x outside the effective domain where the value is +infinity.

There are no quantitative constants or selected optimization maximizers. All dual functionals occur in the supremum. Properness is a condition on the input function, not an assumption that a supporting functional at each x already exists. A realification proof first uses real Fenchel–Moreau and then the bijection L↦Re L to identify both conjugations. This establishes the result on arbitrary complex normed spaces, including incomplete ones.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe parameter `u_1` | typing | Size of the carrier, with no mathematical restriction. |
| `E : Type u_1` | source | The complex vector-space carrier. |
| `[NormedAddCommGroup E]` | ruled | `plan.md` section 14 permits the normed-space setting required by this functional-analysis argument. The independent proof below uses no completeness. This also covers the note's conservative reading of Brezis as Banach. |
| `[NormedSpace ℂ E]` | source | Complex scalar structure compatible with the norm. |
| Induced real normed-space structure on E | typing | Restriction of scalars; same points, norm and topology as the source's E_R. |
| `φ : E → EReal` | source | The extended-real function; `hφ` recovers the source's precise codomain. |
| `hφ : AnalysisBase.Convex.IsProper φ` | source | Never -infinity and finite somewhere, exactly the source range plus nontriviality. |
| `hφ.1 : ∀ y, φ y ≠ ⊥` | source | The source codomain excludes -infinity everywhere. |
| Bound point `y` in `hφ.1` | source | Every point of E. |
| `hφ.2 : ∃ y, φ y ≠ ⊤` | source | The source condition φ not identically +infinity. |
| Witness point `y` in `hφ.2` | source | One finite point, since -infinity is already excluded. |
| `hc : ConvexOn ℝ {y ∣ φ y < ⊤} (fun y => (φ y).toReal)` | source | Real convexity of the extended-real function, expressed on its effective domain. |
| `hc.1`, convexity of the effective domain | source | Required by extended-real convexity; not merely convexity of values on a disconnected set. |
| `hc.2`, convex-combination inequality | source | Source's real convexity inequality for finite points. |
| Convexity point binder `y₁` | source | First arbitrary point of the effective domain. |
| Convexity membership `y₁ ∈ {y ∣ φ y < ⊤}` | source | First finite value, so `toReal` is exact. |
| Convexity point binder `y₂` | source | Second arbitrary point of the effective domain. |
| Convexity membership `y₂ ∈ {y ∣ φ y < ⊤}` | source | Second finite value. |
| Convexity coefficient `a : ℝ` | source | First real convex weight. |
| Convexity coefficient `b : ℝ` | source | Second real convex weight. |
| Convexity hypothesis `0 ≤ a` | source | Nonnegative first weight, endpoints trivial. |
| Convexity hypothesis `0 ≤ b` | source | Nonnegative second weight. |
| Convexity hypothesis `a+b=1` | source | Convex-combination normalization. |
| `hl : LowerSemicontinuous φ` | source | Lower semicontinuity on all of E, including infinite-valued points. |
| `x : E` | source | Arbitrary evaluation point, not restricted to the effective domain. |
| `complexConjugate` argument `f : StrongDual ℂ E` | source | Every continuous complex-linear functional in the source conjugate. |
| First conjugate's supremum variable `y : E` | source | Supremum over the whole primal space. |
| Second conjugate's supremum variable `f : StrongDual ℂ E` | source | Supremum over the whole continuous complex dual. |
| `NormedSpace.inclusionInDoubleDual ℂ E x` | source | Canonical evaluation J(x)(f)=f(x), restricting the biconjugate to E. |

The only project-defined predicate in the hypotheses is `IsProper`; its two conjuncts are fully expanded above. There is no bundled completeness, reflexivity, separability, finite dimension, differentiability, support or existence of a minimizing/maximizing functional. `StrongDual` and the canonical bidual inclusion are standard Mathlib objects, not project bundles with additional unlisted assumptions.

## Source against note

The source, its proposition number and printed page match the note. The canonical bibliography entry `brezisFunctionalAnalysisSobolev2010` has Brezis as author, the correct title and publication year 2011: the key's 2010 suffix is an identifier, not evidence for a different source edition. Its contents agree with the local PDF.

The note states properness explicitly, real convexity on the effective domain, norm-topology lower semicontinuity on E, and equality at every x through J. These are the source premises and conclusion. It neither restricts the result to finite-valued functions nor asserts equality at arbitrary points of E**. The note's Fidelity sentence describes the source setting as Banach, whereas §11.4 transfers the Chapter 1 normed-space result and its proof does not use completeness. This is harmless to the stated theorem: its advertised normed-space formulation is valid under the section 14 ruling, with the proof given below. No source hypothesis is lost by omitting completeness.

There is a minor page-reference error in the Lean theorem docstring: it calls Theorem 1.11 “p. 14”; the statement is on printed p.13 and its proof continues on p.14. The target citation to Proposition 11.25 p.363 is correct. This is not a source misprint or a change in the mathematical statement, and no source file or note was edited.

## Note against Lean and definition checks

The production declaration is exactly the displayed signature in the note, at `lean/AnalysisBase/FunctionalAnalysis/ComplexConvexDuality.lean:57`. There is no challenge for this note. The proof transports the real dual by Mathlib's real-linear extension equivalence, then applies the real Fenchel–Moreau result. Inspection of the local real theorem confirms that it has the same properness, effective-domain convexity and lower-semicontinuity assumptions, with no completeness assumption.

The effective-domain encoding is equivalent to extended-real convexity. Because `hφ.1` excludes -infinity, a point with φ(y)<+infinity has a genuinely finite real value. `ConvexOn` includes convexity of that domain, so every convex combination of two finite points is again finite and all three `toReal` calls recover the true values. If either endpoint has value +infinity, the source's inequality for weights strictly between zero and one has right side +infinity and is automatic. Zero-weight endpoints are identities, so allowing nonnegative weights adds no restriction. Conversely, source convexity makes the effective domain convex and gives precisely the Lean inequality on it.

Separate checks on each meaning-bearing definition in this statement:

| Definition | Body | Carrier/type | Independence of representatives | Characterizes the source | Arbitrary choice/junk dependence |
|---|---|---|---|---|---|
| `AnalysisBase.Convex.IsProper` | PASS: exactly `(∀ y, φ y ≠ ⊥) ∧ ∃ y, φ y ≠ ⊤`. | PASS: EReal contains both infinities, but this predicate excludes the unwanted one. | PASS: pointwise functions, no quotient representatives. | PASS: equivalent to range (-infinity,+infinity] and φ not identically +infinity. | PASS: no chosen finite point appears in the conclusion. |
| Effective domain plus `ConvexOn` of `toReal` | PASS: domain convexity and correct real inequality. | PASS: real coefficients on the realification of E. | PASS: ordinary pointwise values. | PASS: equivalence proved in the preceding paragraph. | PASS: `toReal` is used only at values proven finite; its zero fallback at infinities cannot affect the predicate. |
| `AnalysisBase.FunctionalAnalysis.complexConjugate` | PASS: `sup_y ((f y).re - φ y)` in EReal, exactly the source formula. | PASS: continuous complex-linear dual, not arbitrary algebraic or conjugate-linear maps. | PASS: no representative choices. | PASS: full supremum, with no attainment or support restriction. | PASS: each left term is finite; no infinity-minus-infinity expression or chosen optimizer. |
| `NormedSpace.inclusionInDoubleDual` as used here | PASS: J(x)(f)=f(x). | PASS: bounded complex-linear map into the continuous bidual. | PASS: canonical pointwise evaluation. | PASS: the source's biconjugate restricted to E. | PASS: no arbitrary identification with all of E**, and no reflexivity assumed. |

The first conjugate never takes -infinity under properness: evaluating its supremum at any finite point gives a finite lower bound for each f. It can take +infinity, as the source allows. In the second conjugate, finite Re f(x) minus +infinity is the legitimate value -infinity; finite minus finite is usual subtraction. Thus no ambiguous extended-real arithmetic is used. In particular, the theorem is not obtained by silently applying `toReal` to the final biconjugate or to φ(x) when x lies outside the effective domain.

## Independent proof sketch, dependence and strength

View E as E_R. A proper l.s.c. convex function on a real normed space is the pointwise supremum of its continuous affine minorants: separate a point strictly below its closed convex epigraph by Hahn–Banach; a pre-existing affine minorant, obtained by separating below a finite point, handles a potentially vertical separator. This separation argument uses the normed topology but no completeness. Consequently real Fenchel–Moreau gives φ(x)=sup_ell(ell(x)-φ_R*(ell)) for every x, including infinite-valued points.

For each real continuous linear functional ell define L(y)=ell(y)-i ell(iy). Direct calculation gives L(iy)=iL(y), real linearity gives full complex linearity, and |L(y)|≤sqrt(2)||ell||||y|| gives continuity. Moreover Re L=ell. Conversely a complex-linear L is determined by its real part, since Im L(y)=-Re L(iy). Hence this correspondence is a bijection of the continuous duals. For paired L and ell the conjugate values coincide term by term. Replacing ell by L in the real supremum gives exactly the claimed complex biconjugate equality. This verifies independently the normed-space generality permitted by `plan.md` section 14.

There are no conclusion constants or existential witnesses with possible illicit dependence. The equality is pointwise for every x after all fixed space/function data; each supremum ranges over every functional. The result is the full Proposition 11.25, not a supporting-hyperplane lemma, a finite-dimensional special case, or an equality on the effective domain alone. All hypotheses are ordinary standard mathematical conditions, and complex scalars have an identified use: the cited complex theorem itself.

## Nonvacuity, traps and mechanical warnings

Take E=C and φ≡0. It is proper, convex and continuous. Its conjugate is zero at the zero functional and +infinity at any nonzero functional (scale a point with positive real evaluation). The second conjugate equals zero everywhere. This supplies a direct mathematical witness to satisfiability without relying on an empty space or impossible bundle. Indicator functions of nonempty closed convex sets also fit, showing that the +infinity case is intentional and substantive.

No integrals, derivatives or divisions enter the statement or its definitions. The only totalization to inspect is EReal.toReal, addressed above. No vector-valued L^p duality is invoked, no claim about (L^infinity)* is made, no L^1 weak compactness is inferred, and no restricted-measure compact-support convention appears. The complex/real dual distinction is explicitly correct.

The 2026-11-24 `mfg.py coherence` run printed no warning attached to this declaration and no argument-free-Prop warning in its closure. Its reported failures were stale generated book/status editions; warnings were unrelated GPSM task statuses plus missing upstream-note coverage. This pass is not a new build or a kernel replay. No build was run, and no audit record was changed.

Verdict: PASS

The properness predicate, real convexity encoding, complex continuous dual and canonical bidual evaluation faithfully express Brezis Proposition 11.25. The normed-space setting is valid without completeness by the independent argument above; no excess hypothesis, weakened endpoint or junk-value escape was found.
