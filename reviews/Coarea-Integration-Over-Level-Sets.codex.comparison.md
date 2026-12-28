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

Theorem 3.11, p. 139: n >= m; globally Lipschitz
f : R^n -> R^m; g : R^n -> R is Lebesgue summable. For almost every
y, g restricted to f^{-1}{y} is H^{n-m}-summable, and integral g Jf
equals integral_y integral_{f^{-1}{y}} g dH^{n-m} dy. Its proof begins
with nonnegative g and monotone convergence; it gives the extended
nonnegative version for measurable g without an integrability bound.
Absolute values plus Jf <= Lip(f)^m ensure all signed integrals exist.
No submersion, positive Jacobian, compact support or bounded fibers are assumed.

## Verdict and comparisons

Verdict: PASS

The real-valued theorem is Theorem 3.11, with integrability of the two
outer integrands made explicit as conclusions. It also retains the
source's a.e. integrability on fibers. The extended nonnegative version is
a valid, disclosed consequence of the same proof by monotone convergence.
No full-rank, fiber-finiteness or extra integrability premise is hidden.

Compared `vault/AnalysisBase/GeometricMeasure/Coarea-Integration-Over-Level-Sets.md`,
`lean/AnalysisBase/GeometricMeasure/CoareaIntegration.lean:124` and `:152`,
and `Challenges/AnalysisBase/GeometricMeasure/CoareaIntegration.lean:25`
and `:43`. Both current exported elaborated statement digests match and
both stored challenge target checks pass. No new build or audit recording
was performed.

## Binder table

Shared rows apply separately to both theorems. Their statement closures
contain no project-defined bundle, predicate or implicit section premise.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ`, both targets | ruled (plan.md, section 14) | Source domain dimension, with the zero endpoint verified below. |
| `m : ℕ`, both targets | ruled (plan.md, section 14) | Source target dimension, with the zero endpoint verified below. |
| `hmn : m ≤ n`, both targets | source | Theorem 3.11's dimension inequality. |
| `f : ℝⁿ → ℝᵐ`, both targets | source | The globally defined map. |
| `K : ℝ≥0`, both targets | standing | A finite nonnegative Lipschitz bound. |
| `hf : LipschitzWith K f`, both targets | source | Lipschitz continuity. |
| `g : ℝⁿ → ℝ≥0∞`, nonnegative target | ruled (plan.md, section 14) | Extended nonnegative form, proved by the monotone argument below. |
| `hg : AEMeasurable g volume`, nonnegative target | ruled (plan.md, section 14) | Completed Lebesgue measurability suffices for this extension. |
| `g : ℝⁿ → ℝ`, signed target | source | Real summable weight. |
| `hg : Integrable g volume`, signed target | source | The source's Lebesgue summability. |
| `y : ℝᵐ` in slice-integrability, measurability and outer integration | source | Almost every target point for integrability; the whole target for integration. |
| `x : ℝⁿ` in the source integral | source | Whole domain with weight Jf. |
| `x : ℝⁿ` in each restricted slice integral | source | Restricted to f^{-1}{y}, measured by H^{n-m}. |

## Source-to-note, note-to-Lean and the extension proof

The note's four signed conclusions are exactly the four conjuncts in
Lean: a.e. fiber integrability, integrability of gJf, integrability of the
slice integral and equality. The nonnegative theorem also concludes
AEMeasurability of the outer slice integral. None of these is moved into
a hypothesis. The source integrates over fibers in Rⁿ and then y in Rᵐ,
and both measures in Lean have those domains. The incorrect Rⁿ labels
in the proof's final dy-integrals on p. 139 are already recorded in
misprint-list row 10; the statement's Rᵐ is respected.

My independent section 14 generalization argument starts with indicators
of measurable sets and the coarea formula. Finite sums and increasing
limits prove the identity and outer measurability for nonnegative Borel
functions, including infinity. For a Lebesgue-measurable g, replace it by
a Borel version g'. If N is their null disagreement set, Lemma 3.5 gives
H^{n-m}(N intersect f^{-1}{y})=0 for almost every y. The inner lower
integrals agree on those fibers, so the result holds for g as stated.
This also supplies a.e. measurability on fibers where needed. It proves
that the extension is well defined independently of the Borel version;
no unsupported disintegration assumption or sigma-finiteness of ambient
H^{n-m} is needed. The general nonnegative form is useful for weighted
coarea and is within section 14's measure-theory policy.

Apply that form to |g| in the signed case. Since 0<=Jf<=K^m,
its source integral is finite. Hence the inner absolute integrals are
finite almost everywhere and their integral is finite. Signed slice
integrability, outer integrability and the signed formula follow by
positive and negative parts. Thus the explicit integrability conclusions
are mathematically justified, not decorative guards on a junk equation.

## Definitions and junk-value checks

Body: PASS; Jf is sqrt(det(Df composed with Df*)), the m-dimensional
Jacobian of Definition 3.4(ii) and Theorem 3.6(ii). It is not `normDet Df`
when n>m. Carrier/type: PASS; Euclidean norm on both spaces, determinant
on Rᵐ, normalized H^{n-m} on Rⁿ and ordinary volume on Rᵐ. m≤n prevents
natural subtraction from silently changing the slice dimension.
Representative independence: PASS, by the null-slice argument just given.
Characterization: PASS; the expressions integrate the actual weight on
actual closed fibers. Choice independence: PASS; there are no chosen
fiber representatives or arbitrarily selected derivatives in the statement.
`μHE`'s normalization and equality with volume were checked in
`.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:69`
and `:187`; the nonnegative Gram determinant has no basis dependence.

Rademacher ensures the zero `fderiv` fallback is confined to a null set;
Lemma 3.5 handles its slices as well. `ofReal` of the nonnegative square
root loses no information. The nonnegative lower integrals keep infinity.
For real g the inner Bochner integral may be zero on exceptional
nonintegrable fibers, but the theorem proves that this set of y is null;
both outer integrands are integrable. There is therefore no illicit
exchange of undefined signed integrals. For the product infinity times
zero in the nonnegative case, monotone approximation supplies precisely
the stated convention and critical fibers contribute zero a.e.

My section 14 zero-dimensional proof: m=0 makes the target a point,
Jf=1 and its fiber all of Rⁿ. Since Hⁿ=volume on Rⁿ, both statements reduce
to the same integral on each side, and in the signed case hg supplies all
integrability assertions. If n=0 then m=0, reducing to a single value.
This is an actual endpoint verification in the concrete Euclidean setting.

## Non-vacuity, dependencies and strength

Projection R^{m+k} -> Rᵐ and the unit-cube indicator give both integrals
one; this tests nontrivial positive-dimensional fibers. For f=2 id and
n=m, the identity is 2^n integral g(x) dx = integral g(y/2) dy, so the
Jacobian factor is necessary. Signed weights are allowed, and the formula
is not restricted to positive Jacobian or a bounded set. K disappears
from the conclusion and no constants or existential witnesses remain.
The standard readability and full-strength checks pass. No compact-support,
L-infinity-duality, vector-valued-integral or L¹-weak-compactness trap is
present: the weights are real or extended nonnegative scalars.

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
