# Fidelity comparison: Hardy-Littlewood-Weak-Type

Auditor: codex (OpenAI). Date: 2026-12-02.

## Source reconstruction, recorded before reading the note or Lean

Only citation metadata was inspected before this section was written. No previous comparison was read. Source: `literature/books/foundations/Folland1999.pdf`, second edition (1999), checked against its companion text and rendered pages. The bibliography key `FollandRealAnalysis` agrees with the book.

Theorem 3.17, printed p. 96 (PDF page 109), is unlettered, not part (a). Standing conventions from pp. 95-96: Euclidean R^n, Lebesgue measure, measurable scalar (complex, hence also real) functions. The centered maximal function is Hf(x)=sup_{r>0} [integral_{B(x,r)} |f(y)| dy / m(B(x,r))], initially for locally integrable f; positive-radius balls have positive finite volume. Hf is extended nonnegative and measurable.

Quantifier order: for each dimension n there exists C>0, independent of f and alpha, such that for every f in L^1(R^n) and every real alpha>0, m{x:Hf(x)>alpha} <= (C/alpha) integral |f|. The proof gives C=3^n. No L^1 bound on Hf is asserted. Global L^1 supplies local integrability. Strict level sets and all positive radii are essential.


## Binder and hypothesis classification

There are no project-defined structures or bundled assumptions in the statement closure. Repeated bound variables in the inline expression are covered at every occurrence below.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | Euclidean dimension in §3.4. |
| `[NeZero d]` | standing | Positive dimension, d ≥ 1. |
| `f : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | `plan.md` section 14, Target spaces: real scalars first; scalar absolute-value reduction also recovers the complex estimate. |
| `hf : MemLp f 1 volume` | source | f belongs to L^1 for Lebesgue measure. |
| `x` in the maximal-function lambda | standing | Evaluation point in R^d. |
| `t : ℝ≥0∞` | ruled | `plan.md` section 14, general measure/L^p estimates: harmless extension of the threshold variable; the two extra endpoint cases are proved below. |
| `x` in the level-set predicate | standing | Variable measured in the superlevel set. |
| `r : {r : ℚ // 0 < r}` in both suprema | typing | Countable index for an equivalent all-positive-radius supremum. |
| `0 < r` in that subtype | source | Source's positive-radius restriction. |
| `y` in both restricted lower integrals | standing | Lebesgue integration variable on the centered ball. |

## Source against note, and note against Lean

The statement at `lean/AnalysisBase/Lp/MaximalFunction.lean:392` agrees with the note and challenge: a.e. strong measurability and a weak-(1,1) estimate, with an explicit 5^d independent of f,t. Production and challenge have identical exported elaborated statements and universe parameters. No project-defined maximal-function predicate is assumed; the operator itself is written out.

Folland's Theorem 3.17 is correctly located on p. 96, but is unlettered. The note's assertion that the book is absent is now stale: it is present and was inspected. Its theorem states existence of C(d); its proof gives 3^d. The stated 5^d is a valid larger dimension-only constant, so this is the same weak-type conclusion, not a claim to reproduce the proof's best stated constant. The source asserts measurability, whereas the target asks a.e. strong measurability; on ℝ≥0∞ the standard topology is separable metrizable, so the source supplies this. For L^1 inputs the actual maximal function is measurable by continuity of ball averages, not only accidentally a.e. measurable.

The supplementary Sawano–Di Fazio–Hakim TeX citation was checked at `literature/books/SawanoDiFazioHakim2020/Sawano-di-Fazio-Hakim-textbook-Morrey-260514-vol1.tex:15829`: the indicated theorem indeed states a weak-(1,1) bound with 3^n. It is not needed to substitute for the now-available Folland source. The abandoned Evans–Gariepy citation is not relied on.

## Definition and boundary checks

Body: PASS. Since f is integrable, |f| is integrable on every bounded ball. Spheres have zero Lebesgue measure, so open and closed ball averages agree. Dominated convergence on a larger ball makes the integral continuous in positive radius; dividing by c_d r^d preserves continuity. Consequently the supremum over positive rational radii equals the supremum over all positive real radii. Carrier: PASS, the source's potentially infinite maximal function takes values in ℝ≥0∞. Representative independence: PASS, a.e. equal inputs have identical integrals on every ball, hence identical maximal functions everywhere. Characterization: PASS; this is the centered maximal operator of the source. Arbitrary choice: PASS, no `Classical.choose` or junk-valued truncation enters the target.

For 0<t<infinity, multiplying Folland's bound by t is equivalent to the formal inequality. At t=0 its left side is 0, using the nonnegative-integral convention 0·infinity=0. At t=infinity its strict superlevel set is empty, and infinity·0=0. These endpoints impose no false estimate and add no restriction. They explain the ruled threshold extension, which is useful for ENNReal distribution-function estimates elsewhere in this file. Strict `<` is essential at infinity.

Every ball denominator is positive and finite. Lower integrals preserve infinity instead of returning zero, and no `.toReal` is applied to the maximal function. `MemLp f 1` ensures that the right side is finite. The weak estimate therefore controls high-level tails and implies a.e. finiteness of Mf; it does not incorrectly claim L^1 integrability of Mf.

## Non-vacuity, readability, and known traps

Take d=1 and f the indicator of [0,1]. Its L^1 norm is 1 and its maximal function is nonzero; the hypotheses are substantive and satisfiable. Its maximal function has a nonintegrable 1/x tail, illustrating exactly why the conclusion is weak type. The zero input and the two threshold endpoints also behave correctly. All variables and assumptions have standard meanings. There is no compact-support trap, unsupported vector-valued integration, duality claim, or weak subsequence assertion.

## Mechanical warnings and verification limits

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` was attempted without `--write`. Its current-export check completed, but it then failed before producing coherence findings because the sandbox cannot open `~/WorkLocal/lean4mfg/memory.lock`. No complete coherence pass is claimed. No build, audit recording, approval, review command, or git-writing command was run.

As a limited read-only substitute, the five relevant records were streamed from the existing production and challenge exports without loading the full export into memory. For this declaration the local closure contains only the target theorem, with no project-defined non-theorem entry. Running the actual `coherence.disguised_theorems` function on these selected records returned no warnings, for both production and challenge. Thus there is no argument-free Prop hypothesis or hidden project bundle to resolve. The existing exported elaborated statement and universe parameters match the challenge exactly. These checks are not a fresh kernel replay.

The per-target upstream-note check identifies the following documentation-backlog entries: `Real`, `MeasureTheory.Measure`, `ENNReal.ofReal`, `iSup`, `MeasureTheory.Measure.restrict`, `Rat.cast`, `EuclideanSpace`, `MeasureTheory.MemLp`, `ENNReal`, `Metric.closedBall`, `MeasureTheory.AEStronglyMeasurable`, `MeasureTheory.lintegral`, `MeasureTheory.eLpNorm`, `Set`. These are upstream primitives, not extra assumed propositions; their relevant semantics are addressed above. They do not supply a mathematical counterexample or a target-specific disguised-theorem warning. The note has no task field, so the unclosed-task warning rule has no task to flag for it.

Verdict: PASS

The weak-(1,1) target, its constants, and its definition of the maximal function agree with the source up to the justified equivalent presentation. Correct the extraneous citation suffix `(a)` and the stale assertion that Folland is unavailable; no mathematical counterexample to the stated estimate was found.
