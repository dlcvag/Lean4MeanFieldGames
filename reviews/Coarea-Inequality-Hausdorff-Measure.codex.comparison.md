# Independent fidelity comparison (codex)

## Source reconstruction, written before reading the note or Lean

Source: `literature/books/foundations/EvansGariepy2015.pdf`, revised 2015 edition,
citekey `evansgariepy2015`. Printed page numbers below are PDF page numbers minus 16.
Read the source first, including Definitions 2.1 (pp. 81–82), 3.4 and 3.6
(pp. 111, 114), and the standing dimension inequalities in §§3.3–3.4.
The spaces are Euclidean with their Euclidean norms. Lebesgue measurability
includes completion. Hausdorff measure is normalized by
alpha(s) = pi^(s/2)/Gamma(s/2+1), using alpha(s)(diameter/2)^s in covers;
H^0 counts points. Jf is defined almost everywhere using the derivative;
Rademacher supplies differentiability for Lipschitz maps. For n <= m,
Jf = sqrt(det(Df* Df)); for n >= m, Jf = sqrt(det(Df Df*)).
No injectivity, noncriticality, bounded domain or finite measure is implicit
in the area/coarea formula itself. All quantifiers below are universal unless
explicitly existential. These are source premises, not hypotheses inferred
from the formalization.

Lemma 3.5, pp. 128–131: n >= m; globally Lipschitz
f : R^n -> R^m; A Lebesgue measurable. Slices A intersect f^{-1}{y}
are H^{n-m}-measurable for almost every y; their measures form a
Lebesgue-measurable function with integral bounded by
alpha(n-m)alpha(m)/alpha(n) * Lip(f)^m L^n(A).
The remark on p. 132 extends the covering estimate to every A subset R^n:
upper integral H^k(A intersect f^{-1}{y}) dH^l(y) <=
alpha(k)alpha(l)/alpha(k+l) * Lip(f)^l H^{k+l}(A).
The text layer prints the last exponent as k+1; the intended exponent
must be checked against the page and dimensional scaling. This generalized
estimate uses Hausdorff measures on both spaces, not Lebesgue measure.
A measurable majorant formulation must dominate every slice and retain
a finite quantitative integral bound; merely choosing infinity is insufficient.

## Verdict and comparisons

Verdict: PASS

This is a faithful, explicitly disclosed restricted case (l=m, integer
k) of the corrected Remark after Lemma 3.5. The Statement itself explains
the restriction and its use in coarea Step 9, and Fidelity says that l≠m
is not covered. It qualifies under section 7's restricted-statement rule;
it is not a formalization of every exponent in the printed remark. The
absence of N≥m is a valid, useful Euclidean generalization, independently
justified below. The majorant formulation retains the quantitative bound
for every arbitrary, possibly nonmeasurable set A.

Compared `vault/AnalysisBase/GeometricMeasure/Coarea-Inequality-Hausdorff-Measure.md`,
`lean/AnalysisBase/GeometricMeasure/CoareaHausdorffBound.lean:109` and
`Challenges/AnalysisBase/GeometricMeasure/CoareaHausdorffBound.lean:26`.
Their current exported statement digests agree and the stored target
check passes. No new build was run.

## Binder table

There are no project-defined structures in the target; the normalizing
constant is written with ordinary Euclidean ball volumes, not a bundle
containing the inequality as a field.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `N : ℕ` | ruled (plan.md, section 14) | Source domain dimension; the covering proof below removes the standing restriction N≥m, including N=0. |
| `m : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Target dimension and the specialized exponent l=m, explicitly disclosed in Statement and Fidelity; m=0 is checked below. |
| `k : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) | Integer slice dimensions, stated plainly, sufficient for the coarea application; k=0 included. |
| `K : ℝ≥0` | standing | Any finite nonnegative Lipschitz bound, in place of the least one. |
| `f : ℝᴺ → ℝᵐ` | source | The map whose slices are measured. |
| `hf : LipschitzWith K f` | standing | The global Lipschitz assumption carried from p. 127. |
| `A : Set ℝᴺ` | source | Every subset, with no measurability premise, as the remark states. |
| Existential `G : ℝᵐ → ℝ≥0∞` | source | A Borel majorant representing the upper integral, equivalence justified below. |
| `y : ℝᵐ` in pointwise domination | source | Every target point, not merely a.e. |
| Integration variable `y : ℝᵐ` | source | Hᵐ equals Lebesgue measure in the l=m specialization. |

`Measurable G`, pointwise domination and the integral bound are three
conclusions, not additional hypotheses. No hidden fields require expansion.

## Independent proof of the general setting and constant

For each δ_j decreasing to zero cover A by countably many T_{ji} of
diameter at most δ_j, with total normalized (k+m)-cost approaching
H^{k+m}(A) when this is finite. For each piece use the Borel majorant
alpha(k)(diam T_{ji}/2)^k times the indicator of closure(f(T_{ji})).
Only pieces whose images meet y are needed to cover A intersect f^{-1}{y}.
The liminf of the sums therefore dominates its H^k measure at EVERY y.
It is Borel. The target isodiametric inequality and the K-Lipschitz bound
make the integral of a piece at most
alpha(k)alpha(m) K^m (diam T_{ji}/2)^{k+m}.
Fatou then gives the stated factor alpha(k)alpha(m)/alpha(k+m).
This argument never compares N with m, and requires no measurability of A.
It uses closures so that no false measurability assumption about f(T) is
introduced. It is useful precisely for lower-dimensional sets in larger
ambient spaces, as in Step 9 of the coarea proof.

If H^{k+m}(A)=infinity and K>0 the bound is unrestricted, and G=infinity
is permissible. If K=0 and m>0, f is constant: choose G with value H^k(A)
at its sole image point and zero elsewhere. This is Borel, dominates
every slice, and has integral zero, including when H^k(A)=infinity.
It justifies the 0 times infinity convention rather than exploiting it.
For m=0, the target is a point with volume one, K^0=1 and alpha(0)=1;
choose G equal to H^k(A), and the inequality is equality. For k=0, the
cover counts each nonempty piece with cost one; empty pieces are discarded.
For N=0 the domain is a point and the same argument applies. Thus the
endpoint cases and removal of N≥m are mathematically checked, not just
accepted from a compiler.

The upper integral interpretation is exact: if its finite infimum is at
most C, choose Borel majorants G_j with integrals at most C+1/j and take
their pointwise infimum. It still majorizes every slice and its integral
is at most C. If C=infinity choose the constant infinity. Conversely any
majorant bounds the upper integral. The existential G may depend on f,A,
N,m,k,K; the displayed dimensional factor may depend only on k,m. There
is no uncontrolled constant depending on A, f or y.

## Source exponent and supporting-prose caveat

The PDF page 132 was visually inspected: it prints H^{k+1}(A), whereas
its denominator is alpha(k+l), and Step 9 on p. 138 requires H^{k+l}.
The existing misprint-list row 7 records this correction, and the note
openly uses it. The covering argument above independently establishes the
corrected formula and its constant, so the correction is not taken on
trust from a note.

The note's claim that scaling alone supplies a counterexample to the
printed k+1 exponent for l>1 is not a sound argument: positive
H^{k+l}(A) then forces H^{k+1}(A)=infinity, and an infinite upper bound
cannot be contradicted just by dilation. This does not invalidate the
corrected theorem or its formal statement. I rely on the cover costs and
the source's actual use on p. 138, not on that supporting-prose claim.
A particularly simple check of why the exponent cannot mean k+1
uniformly down to l=0 is a constant map from R to R, A=[0,1], k=1:
the H^0 target integral counts one fiber of H^1 measure 1, while
H^2(A)=0. The intended H^{k+l}=H^1 gives equality in this case.
No source or note file was changed during this audit.

## Definitions, junk values and strength

Body: PASS; `μHE` is normalized Hausdorff measure and the factor is the
quotient of actual unit-ball volumes. Carrier/type: PASS; H^k and
H^{k+m} are on Rᴺ, and G is integrated with respect to volume on Rᵐ.
Representative independence: PASS; A is an actual set, not an a.e. class,
and its outer Hausdorff measure is well defined even when A is not
measurable. Characterization: PASS; pointwise domination plus the exact
integral bound is equivalent to the upper-integral assertion, not merely
consistent with it. Choice independence: PASS for the mathematical claim;
G is intentionally nonunique, but every returned G obeys the same bound,
and existence does not depend on choosing a distinguished representative.

Each alpha(d) is strictly positive and finite, also at d=0, so division
by alpha(k+m) is not a junk-value operation. There is no derivative or
Bochner integral. An arbitrary infinity majorant cannot satisfy the bound
in the finite case. Projection R^{k+m} -> Rᵐ on the unit ball, with K=1,
has positive finite slice integral alpha(k+m), bounded by
alpha(k)alpha(m), providing a nontrivial witness. The m=0, k=0 and K=0
cases above rule out endpoint truncation mistakes.

The full l≠m theorem is not claimed, so this should count only toward the
disclosed restricted result. No exponent endpoint used in this statement
is omitted. The known compact-support, L-infinity-duality, vector-target
and L¹-weak-compactness traps are absent. The formula and all assumptions
remain readable in standard Euclidean measure theory.

## Mechanical warnings and scope of verification

Ran `mfg.py coherence` without its write option against the current export.
It printed no zero-argument-Prop or other disguised-theorem warnings for
this statement. The export's local statement closure contains only the
requested theorem itself (for a multi-target note, this is true of each
target); there is no project-defined structure whose fields could hide
an assumption. Standard Mathlib types and predicates were checked for
the relevant mathematical meanings above.

The whole-tree command exited 1 for a stale `docs/ledger.csv`, unrecognized
citation relations in the two decomposition notes audited in this batch,
and a malformed citation locus in `Distance-Function-Gradient-Norm-One`.
These are the complete printed coherence problems, not passing gate
results. The two relevant citation findings are explained in their own
comparisons; neither supplies a mathematical counterexample to the
statements. No ledger, note, source, Lean or audit record was changed.

The existing export was checked to be current before reading its digests
and stored challenge results. This establishes the versions being compared;
it does not claim a new kernel replay. The assessment above is an independent
source/statement audit. No other system's comparison or seeded-test fixture
was read. The requested comparison form is checked with `mfg.py audit-form`.
