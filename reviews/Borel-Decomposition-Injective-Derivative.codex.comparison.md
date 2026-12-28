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

Lemma 3.3, pp. 117–119: fix n <= m and globally Lipschitz
f : R^n -> R^m. For EVERY t > 1 define B as the set where Df exists
and Jf > 0. There EXIST countably many Borel E_k with union exactly B,
f injective on each E_k, and symmetric linear automorphisms T_k of R^n.
On each piece the forward map f composed with T_k^{-1} and the inverse
map T_k composed with (f|E_k)^{-1} have Lipschitz constants at most t.
Pointwise on E_k, t^{-n}|det T_k| <= Jf <= t^n|det T_k|.
The witnesses may depend on f and t; t is not chosen by the theorem.
Disjointness can be obtained by subtracting preceding pieces.

## Verdict and comparisons

Verdict: PASS

Lemma 3.3 is retained in full, including the exact cover, injectivity,
symmetric automorphisms, both Lipschitz estimates and both pointwise
Jacobian bounds for each prescribed t>1. Added disjointness follows by
subtracting preceding pieces, just as the book does on p. 120. It is a
conclusion, not an additional assumption.

Compared `vault/AnalysisBase/GeometricMeasure/Borel-Decomposition-Injective-Derivative.md`,
`lean/AnalysisBase/GeometricMeasure/InjectiveDerivativeDecomposition.lean:190`,
and `Challenges/AnalysisBase/GeometricMeasure/InjectiveDerivativeDecomposition.lean:25`.
The current exported statement digests agree and its stored challenge check
passes. No fresh build or audit recording was performed.

## Binder table

All assumptions and the existential/bounded conclusion binders are listed.
There is no project-defined bundle in the exported statement. `IsGoodPiece`
is proof-internal; its components are printed explicitly in this target.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ` | ruled (plan.md, section 14) | Source domain dimension with the zero-dimensional extension justified below. |
| `m : ℕ` | ruled (plan.md, section 14) | Source target dimension with the same endpoint convention. |
| `hnm : n ≤ m` | standing | Section 3.3, p. 114. |
| `f : ℝⁿ → ℝᵐ` | standing | The map fixed on p. 115. |
| `K : ℝ≥0` | standing | A finite nonnegative bound for its Lipschitz constant. |
| `hf : LipschitzWith K f` | standing | The global Lipschitz assumption on p. 115. |
| `t : ℝ≥0` | source | Universally prescribed distortion; using nonnegative reals loses no real t>1. |
| `ht : 1 < t` | source | Lemma 3.3's explicit premise. |
| Existential `E : ℕ → Set ℝⁿ` | source | Countably many Borel pieces. |
| Existential `T : ℕ → (ℝⁿ ≃L[ℝ] ℝⁿ)` | source | An automorphism for each piece. Continuity is automatic in finite dimension. |
| `k : ℕ` in each conclusion | source | Every piece, starting at 0 instead of 1. |
| `i : ℕ` in pairwise disjointness | source | Index in the disjointification used on p. 120. |
| `j : ℕ`, distinct from `i`, in pairwise disjointness | source | Different pieces have empty intersection. |
| `x : ℝⁿ` defining B | source | Differentiability and positive Jacobian define the source set. |
| `x : ℝⁿ` in the final bound | source | Bound holds at every point of the piece. |
| `x ∈ E k` | source | Restricts that conclusion to its natural domain. |

`MeasurableSet`, `InjOn`, symmetry, the cover equality, the Lipschitz bounds
and the determinant bounds are assertions proved in the conclusion, not
hidden premises. The standard continuous linear equivalence carries a
linear map, an inverse and inverse identities, and continuity of each;
it adds no project assumption. Symmetry is stated separately.

## Source-to-note and note-to-Lean checks

The order of composition matters: Lean says f composed with T_k^{-1} on
T_k(E_k), and T_k composed with the piece inverse on f(E_k). These are the
precise domains and the order on pp. 117–119. The inverse is not assumed
to exist globally. The cover is an equality with B, not merely a cover of
a smaller subset or an a.e. cover. Consequently all points of each E_k
are differentiability points with positive Jacobian. `MeasurableSet` on
the concrete Euclidean Borel space is Borel measurability.

Writing t^{-n} as the reciprocal of t^n is exact; t>1 ensures a positive
finite denominator. The determinant is inside absolute values, so a
negative eigenvalue of the symmetric automorphism creates no sign error.
The witnesses E and T may depend on f, dimensions and t (and formally K),
but no new distortion is existentially chosen. They do not depend on a
point x after that point is quantified. In fact the construction uses
continuity and differentiation on B, so no optimal K is required.

## Definitions, choices and non-vacuity

Body: PASS. `normDet` is sqrt(det(L* L)), hence positive exactly for an
injective derivative in this finite-dimensional setting. Carrier/type:
PASS, genuine Euclidean spaces and continuous linear automorphisms of the
domain. Representative independence: PASS; these are pointwise maps and
sets, not quotient representatives, and the derivative is unique at each
point of B. Characterization: PASS; both metric bounds express the
specified bi-Lipschitz comparison after the indicated linear change.
Choice independence: PASS on every stated domain. In
`.lake/packages/mathlib/Mathlib/Data/Set/Function.lean:950`, `invFunOn`
chooses a preimage in E when there is one, and an arbitrary point otherwise.
`InjOn` makes the former unique, and the latter is never evaluated by the
Lipschitz conclusion, whose domain is f(E). On an empty piece the domain is
empty. The orthonormal-basis choice in `normDet` is invariant by
`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/NormDet.lean:82`.

There are no integrals. `DifferentiableAt` occurs explicitly in B; the
positive determinant bounds cannot be manufactured by `fderiv`'s zero
fallback. For identity f take E_0=Rⁿ, E_k=empty for k>0, and every T_k=id.
All inequalities hold for every t>1. A linear isometric embedding gives the
same example when n<m. A constant map in positive domain dimension has
B empty, which is an intentional degenerate case and does not trivialize
the universal theorem.

My proof of the section 14 zero-dimensional extension: R⁰ is a point,
every map from it is differentiable with norm-determinant one, take the
whole point as E_0, all remaining pieces empty, and the unique automorphism
as every T_k. Its determinant is one, all Lipschitz inequalities are on
singletons or empty sets, and t^0=1 gives equality in both Jacobian bounds.
This keeps the concrete Euclidean setting and uniform dimension indexing.

The target is the quantitative decomposition, not merely the existence
of injective pieces. No compact-support, duality, weak-compactness or
vector-valued-integral trap applies. The notation is lengthy but each
hypothesis and conclusion is ordinary Euclidean mathematics.

## Citation-format finding

`mfg.py coherence` reports that reference 1 has relation `None`, because
its text says `exact up to ...` instead of a recognized relation followed
by a colon. The cited Lemma 3.3 and page 117 were independently verified;
this is a citation-parser problem, not a false or restricted mathematical
statement. A future metadata edit should use a recognized relation such
as `variant:` and retain the explanation of disjointness. I left the note
unchanged as instructed. This PASS is a fidelity verdict, not a claim
that the coherence gate is clean.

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
