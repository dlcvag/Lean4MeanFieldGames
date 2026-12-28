# Fidelity comparison: Lp-Subset-Weak-Lp

Auditor: codex (OpenAI). Date: 2026-12-02.

## Source reconstruction, recorded before reading the note or Lean

Only citation metadata was inspected before this section was written. No previous comparison was read. Source: `literature/books/foundations/Folland1999.pdf`, second edition (1999), checked against its companion text and rendered pages. The bibliography key `FollandRealAnalysis` agrees with the book.

The embedding is the unnumbered displayed statement immediately after Proposition 6.24, printed p. 198 (PDF page 211), in section 6.4. Standing data: arbitrary measure space (X,M,mu), measurable scalar f, and real 0<p<infinity. Define lambda_f(alpha)=mu{x:|f(x)|>alpha} and [f]_p=(sup_{alpha>0} alpha^p lambda_f(alpha))^(1/p), with extended nonnegative values. Weak L^p consists of those measurable functions with [f]_p finite.

For every f in L^p(mu), f belongs to weak L^p and [f]_p <= ||f||_p. The bound is exactly 1, independent of f,p,mu and X. This is Chebyshev's inequality, and does not assume sigma-finiteness or finite measure. The printed definition concerns finite p; the usual infinity endpoint is L^infinity itself. No converse embedding is asserted (the book gives x^(-1/p) on (0,infinity) as a counterexample to the converse).


## Binder and hypothesis classification

There are no project-defined structures or bundles in the public statement. For clarity, the two fields of the upstream `ContinuousENorm` class are also exposed below; it does not contain hidden triangle or scalar-homogeneity assumptions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of the domain. |
| Universe `u_2` | typing | Universe of the target. |
| `α : Type u_1` | source | Underlying measure space. |
| `F : Type u_2` | ruled | `plan.md` section 14, reusable L^p estimates; reduction to a continuous nonnegative size function below. |
| `[MeasurableSpace α]` | source | Source sigma-algebra. |
| `μ : Measure α` | source | Arbitrary source measure. |
| `[TopologicalSpace F]` | typing | Supports strong measurability and continuity of the size function. |
| `[ContinuousENorm F]` | ruled | `plan.md` section 14, reusable norm estimates; extended-valued output is needed for maximal functions. |
| Inherited field `ENorm.enorm : F → ℝ≥0∞` | ruled | `plan.md` section 14; the proof uses only this size function, as explained below. |
| Field `continuous_enorm : Continuous enorm` | ruled | `plan.md` section 14; makes composition with a strongly measurable f a.e. measurable. |
| `p : ℝ≥0∞` | typing | Encoding of the finite positive real source exponent. |
| `hp₀ : p ≠ 0` | source | Strict positivity of the exponent. |
| `hp_top : p ≠ ∞` | source | Finiteness of the exponent. |
| `f : α → F` | ruled | `plan.md` section 14; scalar-size extension, with the proof below. |
| `hf : MemLp f p μ` | source | Finite L^p size and the appropriate measurability of the input. |
| `t : ℝ≥0∞` in the bound and both suprema | ruled | `plan.md` section 14; the source's positive finite thresholds plus two zero-contribution endpoints, checked below. |
| `x : α` in all three level sets | source | Distribution-set variable. |

## Source against note, and note against Lean

The note's two displayed conclusions agree with `lean/AnalysisBase/Lp/Marcinkiewicz.lean:99`. Lean gives three conjuncts: Chebyshev, the supremum bounded by eLpNorm, and finiteness of that supremum. Finiteness of eLpNorm itself follows from hf. Exported elaborated production/challenge statements and universe parameters match. The citation is substantively correct: the embedding is the display after Proposition 6.24 on printed p. 198, not a numbered part of that proposition.

For a usual scalar or normed-vector target, the source expression `(sup_{t>0} t^p λ_f(t))^(1/p)` equals the formal `sup_t t λ_f(t)^(1/p)` because positive real powers preserve order and suprema in [0,infinity]. The coefficient is precisely 1, independent of the measure, exponent, function and target. There is no existential constant that could conceal extra dependence.

## Independent proof and scope of the generalized target

Write q=p.toReal>0 and u=‖f‖ₑ. For 0<t<infinity, pointwise on {t<u}, t^q≤u^q. Integrating gives `t^q μ{t<u}≤∫⁻u^q=(eLpNorm f p μ)^q`. Raising to 1/q and taking the supremum gives the second inequality; hf gives strict finiteness. This argument is scalar and uses no geometry, addition, or completeness of F. The standard extended norm on ℝ≥0∞ is the identity, so the generality directly serves the extended-valued maximal functions in `MaximalFunction.lean`. It also covers ordinary R and R^k. No sigma-finiteness is needed. This supplies the proof and identified use required by plan.md section 14.

A terminology qualification matters: `ContinuousENorm F` means a continuous map into ℝ≥0∞, not a normed vector space. It has no zero, addition, homogeneity, or triangle axioms. The theorem proves the displayed size bound and finiteness; it does not assert that functions into every such F form a vector space with a quasi-norm. The note's name “weak-L^p quasi-norm” is literal for the usual normed-vector specializations and is merely the name of the displayed size functional in the stated larger setting. For example F=R with the constant size map 1 is a valid `ContinuousENorm` instance but gives size 1 even for the zero function on a probability space, so it is not a quasi-norm in the algebraic sense. This does not contradict any of the displayed numerical assertions, which remain true. The note should spell out this distinction rather than imply algebraic structure absent from its own first sentence.

## Definitions, representatives, and junk values

Body: PASS for the explicitly displayed distribution functional. Carrier: PASS for an extended nonnegative size bound; no vector-space structure is concluded. Representative independence: PASS, since a.e. equal inputs have equal distribution measures for each threshold. Characterization: PASS on the source's scalar setting and the usual normed-target extension; the larger ContinuousENorm setting asserts only the stated size comparison. Arbitrary choice: PASS; there is no fallback definition or chosen representative in the target.

Both exponent assumptions are essential to this formula. They imply p.toReal>0, so `1/p.toReal` is genuine, not division by zero. At t=0, the Chebyshev term and weak-size term vanish. At t=infinity, the strict superlevel set is empty and its positive power is zero, so both terms again vanish by infinity·0=0. This proves that adding the two thresholds changes neither the bound nor the supremum. No real conversion is applied to an infinite function value, measure or norm. The only `toReal` converts the proven finite exponent. The lower-integral definition of eLpNorm preserves divergence, and hf supplies measurability and finiteness.

The source's weak-L^infinity convention uses the essential supremum, not this finite-p power formula. Substituting p=infinity into the existing Lean expression would instead set p.toReal=0; at t=infinity it would include infinity·0^0=infinity. Thus a different formula is required there, and this finite-p target is not a false endpoint claim.

## Non-vacuity, readability, and known traps

Take F=R, μ Lebesgue measure on [0,1], and f=1. Its strong and weak sizes are both 1 (the supremum is approached as t tends to 1 from below). This also checks the strict level-set convention. The zero function has both sizes zero in the standard norm setting. The source's x^(-1/p) example on (0,infinity) has finite weak size but divergent p-moment, so no reverse embedding is being smuggled in. The assumptions and formulas are readable, once the continuous-size terminology is made explicit. No support, duality, Bochner-integral, or weak-compactness trap applies.

## Mechanical warnings and verification limits

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` was attempted without `--write`. Its current-export check completed, but it then failed before producing coherence findings because the sandbox cannot open `~/WorkLocal/lean4mfg/memory.lock`. No complete coherence pass is claimed. No build, audit recording, approval, review command, or git-writing command was run.

As a limited read-only substitute, the five relevant records were streamed from the existing production and challenge exports without loading the full export into memory. For this declaration the local closure contains only the target theorem, with no project-defined non-theorem entry. Running the actual `coherence.disguised_theorems` function on these selected records returned no warnings, for both production and challenge. Thus there is no argument-free Prop hypothesis or hidden project bundle to resolve. The existing exported elaborated statement and universe parameters match the challenge exactly. These checks are not a fresh kernel replay.

The per-target upstream-note check identifies the following documentation-backlog entries: `Real`, `MeasureTheory.Measure`, `iSup`, `MeasureTheory.MemLp`, `ENNReal.toReal`, `ENNReal`, `MeasureTheory.eLpNorm`, `Set`. These are upstream primitives, not extra assumed propositions; their relevant semantics are addressed above. They do not supply a mathematical counterexample or a target-specific disguised-theorem warning. The note has no task field, so the unclosed-task warning rule has no task to flag for it.

Verdict: PASS

The displayed Chebyshev and embedding assertions are correct and faithful, with a justified useful extension to continuous extended size functions. This pass certifies those assertions, not an unasserted vector-space or quasi-triangle property for arbitrary `ContinuousENorm F`; the prose terminology should make that distinction explicit.
