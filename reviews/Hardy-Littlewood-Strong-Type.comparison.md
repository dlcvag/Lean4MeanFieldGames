# Fidelity comparison: Hardy-Littlewood-Strong-Type

Auditor: codex (OpenAI). Date: 2026-12-02.

## Source reconstruction, recorded before reading the note or Lean

Only citation metadata was inspected before this section was written. No previous comparison was read. Source: `literature/books/foundations/Folland1999.pdf`, second edition (1999), checked against its companion text and rendered pages. The bibliography key `FollandRealAnalysis` agrees with the book.

The cited Theorem 3.17(b), p. 96, does not exist: 3.17 is an unlettered weak-(1,1) theorem. The actual strong estimate is Corollary 6.35, printed p. 206 (PDF page 219), with the preceding infinity estimate. Standing conventions from pp. 95-96: Euclidean R^n, Lebesgue measure, measurable scalar (complex, hence also real) functions; Hf(x) is the supremum over all r>0 of the integral of |f| over the centered open ball divided by its volume. It is defined for locally integrable f.

Quantifier order: for each dimension n there exists C'>0, independent of p and f, such that for every 1<p<infinity and every f in L^p(R^n), Hf belongs to L^p and ||Hf||_p <= C' p/(p-1) ||f||_p. The preceding paragraph gives ||Hf||_infinity <= ||f||_infinity. Membership of f in L^p for p>=1 supplies local integrability. The output may be infinite on a null set; the extended maximal function must not be collapsed at such points without an explicit a.e. representative convention.


## Binder and hypothesis classification

The table covers the complete statement, including conclusion binders and the repeated inline maximal-function expression. There is no project-defined structure or bundle in its statement closure.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | Euclidean dimension in Folland §3.4. |
| `[NeZero d]` | standing | The source's positive-dimensional Euclidean setting; equivalent to d ≥ 1. |
| `p : ℝ≥0∞` | ruled | `plan.md` section 14, Endpoints: include infinity. Finite p comes from Corollary 6.35; the preceding paragraph proves the infinity case. |
| `hp : 1 < p` | source | The strong maximal range, with infinity as just explained. |
| `∃ C : ℝ` | source | A finite strong-type constant, obtained for fixed d,p from the source estimate. |
| `0 < C` | source | Positivity of the constant. |
| `∀ f : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | `plan.md` section 14, Target spaces: real scalars first. EuclideanSpace has the ordinary Euclidean norm. |
| `MemLp f p volume` | source | L^p membership, including a.e. strong measurability and finite extended L^p norm. |
| `x` in each maximal-function lambda | standing | Point of R^d at which the centered maximal function is evaluated. |
| `r : {r : ℚ // 0 < r}` in each supremum | typing | Countable indexing of the same all-radius supremum; equivalence proved below. |
| `0 < r` in that subtype | source | Positive radius. |
| `y` in each restricted lower integral | standing | Lebesgue integration variable on the ball. |

## Source against note, and note against Lean

The natural-language Statement and the production theorem at `lean/AnalysisBase/Lp/MaximalFunction.lean:883` agree, including the infinity endpoint, real finite constant, positive rational radii, closed balls, and actual membership of the extended-valued output in L^p. The exported elaborated statement and universe parameters are identical to the challenge. The existential constant occurs before f, so it cannot depend on f or a radius. It may depend only on d,p (the proof of `NeZero d` or `hp` carries no additional mathematical parameter).

The citation must be corrected in the note: the source is Corollary 6.35 on p. 206, not nonexistent Theorem 3.17(b). The source proves the stronger quantitative assertion with one C'(d) and factor p/(p−1); the target states its qualitative strong-(p,p) consequence with C(d,p). Thus this is not a verbatim formalization of that quantitative corollary, and does not certify its uniform dependence on p. It does state the full boundedness theorem advertised by the note, rather than a preparatory lemma. The infinity assertion is independently present in the same source paragraph. The source's complex-scalar result reduces to the real nonnegative input |f|, since Hf=H|f| and their input norms agree; real scalars lose no maximal-function estimate.

## Definition and junk-value checks

Body: PASS. On every positive-radius ball, L^p membership for p>1 (also p=infinity) gives integrability of |f| by Hölder on a finite-measure set. Open and closed balls differ by a Lebesgue-null sphere. For fixed x, the ball integral is continuous as a function of positive radius: on any bounded radius interval use dominated convergence with a larger-ball integrable majorant and the null-sphere fact. Volume is c_d r^d, positive and finite. Density of the positive rationals therefore makes the rational supremum exactly the source supremum over all positive real radii.

Carrier: PASS. The output is in ℝ≥0∞, which permits infinite values on a null set, as the source does. `MemLp` is meaningful for this carrier: its extended norm is itself, and finite `eLpNorm` forces a.e. finiteness. Representative independence: PASS. Replacing f on a null set leaves every restricted integral, hence the maximal function at every x, unchanged. Characterization: PASS, by the ball/radius argument. Arbitrary choice: PASS; there is no chosen representative or fallback `.toReal` in the target.

All integrals are lower nonnegative integrals. A divergent integral remains infinity; it is not replaced by zero. No ball denominator is zero or infinite. `ofReal C` preserves a strictly positive finite real C. The p=infinity branch does not take `p.toReal` and can use C=1. For finite p the proof's displayed bound `(2^p p 5^d/(p−1))^(1/p)` is positive and finite. In particular its large-p behavior is bounded and its near-1 behavior is controlled, although that quantitative information is not exported in the target.

## Non-vacuity, readability, and known traps

For d=1, p=2, the indicator of [0,1] is a nonzero admissible input; the zero function works at every allowed exponent. The theorem makes a substantive membership conclusion as well as a norm bound. At p=1 it would fail: for this indicator on R, Mf(x) is bounded below by a positive multiple of 1/x for large positive x, so Mf is not integrable. This explains the excluded lower endpoint.

The repeated inline expression is long but ordinary mathematics, and the note displays it clearly. No compact-support/restricted-domain inference, L^infinity duality assertion, or weak compactness inference is made. No vector-valued Bochner integral is present. The extended-valued codomain avoids the classic zero-at-infinity trap.

## Mechanical warnings and verification limits

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` was attempted without `--write`. Its current-export check completed, but it then failed before producing coherence findings because the sandbox cannot open `~/WorkLocal/lean4mfg/memory.lock`. No complete coherence pass is claimed. No build, audit recording, approval, review command, or git-writing command was run.

As a limited read-only substitute, the five relevant records were streamed from the existing production and challenge exports without loading the full export into memory. For this declaration the local closure contains only the target theorem, with no project-defined non-theorem entry. Running the actual `coherence.disguised_theorems` function on these selected records returned no warnings, for both production and challenge. Thus there is no argument-free Prop hypothesis or hidden project bundle to resolve. The existing exported elaborated statement and universe parameters match the challenge exactly. These checks are not a fresh kernel replay.

The per-target upstream-note check identifies the following documentation-backlog entries: `Real`, `MeasureTheory.Measure`, `ENNReal.ofReal`, `iSup`, `MeasureTheory.Measure.restrict`, `Rat.cast`, `EuclideanSpace`, `MeasureTheory.MemLp`, `ENNReal`, `Metric.closedBall`, `MeasureTheory.lintegral`, `MeasureTheory.eLpNorm`, `Set`. These are upstream primitives, not extra assumed propositions; their relevant semantics are addressed above. They do not supply a mathematical counterexample or a target-specific disguised-theorem warning. The note has no task field, so the unclosed-task warning rule has no task to flag for it.

Verdict: PASS

The qualitative strong-type statement is faithful and non-vacuous, with the correct constant independence and infinity endpoint. The note has a wrong theorem locator and should explicitly distinguish this qualitative corollary from Folland's stronger uniform-in-p quantitative estimate; neither issue makes the displayed boundedness assertion false.
