# Fidelity comparison: ConcaveOn-Log-Rpow

Auditor: codex. Date: 2026-11-24.

## Source premises reconstructed before reading the note body or Lean

The front-matter citation `GPV` resolves in `bibliography/mfgv10_nn.bib` to
Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016).
I inspected `literature/books/GomesPimentelVoskanyan2016.pdf`, printed p. 84,
Lemma 9.3 and its surrounding Lemmas 9.2 and 9.4 (including the rendered page).
The local convention is a real exponent p > 1. For every such p there exists
A = A(p) > 0 such that the real function z ↦ (ln z)^p is concave for every
z > 1/A. The proof chooses A = exp(1-p), so A < 1 and depends only on p;
no density, solution of an MFG, dimension, measure or terminal time is an
argument of this elementary lemma. For z > exp(p-1), its second derivative is
p (ln z)^(p-2) (p-1-ln z) / z², which is negative. The closed threshold follows
by continuity, and p = 1 reduces to concavity of log on [1,∞). These last two
observations are my independent reconstruction of possible endpoint extensions,
not extra assumptions from the printed lemma.

This section was written before opening the note body, solution or challenge.


## Binder and hypothesis inventory

The solution declarations are in `lean/AnalysisBase/Lp/RegularityInequalities.lean:127`
and `:193`; the independent targets are in
`Challenges/AnalysisBase/Lp/RegularityInequalities.lean:29` and `:33`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| First theorem: `p : ℝ` | source | The real logarithmic exponent. |
| First theorem: `hp : 1 ≤ p` | ruled | `plan.md` section 14 permits the useful endpoint extension; the proof sketch below establishes it independently. |
| First theorem: `z : ℝ` in the function | source | The scalar argument, universally restricted by concavity to the stated ray. |
| Second theorem: `p : ℝ` | source | The same real exponent. |
| Second theorem: `hp : 1 < p` | standing | Explicit in the preceding Lemma 9.2 and the application in Lemma 9.4. |
| Second theorem: `∃ A : ℝ` | source | One threshold parameter for each p, before any z is chosen. |
| Second theorem: `0 < A` | source | Printed in Lemma 9.3. |
| Second theorem: `A < 1` | source | Follows from the source's explicit witness exp(1-p) and p > 1. |
| Second theorem: `z : ℝ` in the set and function | source | Points z > 1/A of the concavity domain. |
| `ConcaveOn`: point x | source | Universal point variable in ordinary concavity. |
| `ConcaveOn`: point y | source | Second universal point variable. |
| `ConcaveOn`: x belongs to the ray | source | Restriction to the stated domain. |
| `ConcaveOn`: y belongs to the ray | source | Restriction to the stated domain. |
| `ConcaveOn`: real weight a | source | First convex-combination weight. |
| `ConcaveOn`: real weight b | source | Second convex-combination weight. |
| `ConcaveOn`: a ≥ 0 | source | Nonnegative first weight. |
| `ConcaveOn`: b ≥ 0 | source | Nonnegative second weight. |
| `ConcaveOn`: a+b=1 | source | Normalization of the convex combination. |

There is no project-defined structure, parameterless proposition, or local
predicate in these statements: the scalar functions and intervals are explicit.
The Mathlib concavity predicate includes convexity of the domain and the usual
Jensen inequality.

## Source against note; note against Lean

Both requested declarations and both challenge signatures match the two bullets
of the Statement, including real (not integer) exponentiation and the open
versus closed rays. The source's p > 1 is made explicit. The closed-ray statement
is a documented strengthening and is useful for Jensen's inequality; it neither
substitutes for nor weakens the source lemma. The inclusion of p = 1 is correct.
There is no upper exponent cutoff to repair and no infinity exponent in this
real-power elementary source statement.

Independent proof of the strengthening: for p > 1, on the interior z > exp(p-1)
we have z > 1, ln z > p-1 > 0, and the second derivative written in the source
is nonpositive. The function is continuous at the finite left endpoint, so
interior concavity extends to the closed ray. For p = 1 it is simply ln z on
[1,∞), whose second derivative is -1/z² on the interior and which is continuous
at 1. Thus no differentiability of a fractional power at a zero base is needed.
For the second statement choose exactly A = exp(1-p); then 0 < A < 1 and
1/A = exp(p-1). A depends only on p, as the source requires. No point z or
convex-combination weights enter its choice.

## Nonvacuity, totalization, definitions and traps

For example p = 2 gives the nonempty ray [e,∞) and A = e⁻¹. Every permitted p
has a nonempty convex ray. The log is evaluated only at positive z; reciprocal
A is used only after A > 0; real powers have nonnegative bases, positive in the
interior. At p=1,z=1 the base is zero and its first power is genuinely zero.
The note's Fidelity sentence saying ln z > 0 everywhere on both domains should
read ln z ≥ 0 on the closed ray: p=1,z=1 is an exception to that explanatory
sentence. This does not change either Statement or its proof.

No totalized `deriv` or `fderiv` is used to assert the theorem. The proof uses
`HasDerivAt`/`HasDerivWithinAt` on interior points. There is no integral,
representative selection, arbitrary chosen witness, hidden analytic bundle,
compact-support convention, scalar-dual identification, vector-target
assumption, or weak-L1 compactness assertion. The formulas are readable in
ordinary real calculus. The complete printed auxiliary lemma is recovered.

## Mechanical check

`python3 tools/mfg.py coherence` reported no warning for either declaration and
no parameterless-Prop warning. Its two failures were stale generated book/status
editions; its three task warnings concerned GPSM15/GPSM16, and its 388 missing
upstream-note count was global. None adds a hypothesis to these statements.
No build or audit-recording command was run for this comparison.

Verdict: PASS — both targets faithfully give GPV Lemma 9.3 and the justified
closed-ray/p=1 extension, with the right dependence of A. The explanatory
strict-positivity sentence has the harmless endpoint exception identified above.
