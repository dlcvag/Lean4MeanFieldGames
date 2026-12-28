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

Lemma 3.6, pp. 132–134: for every dimension n, every globally
Lipschitz h : R^n -> R^n and every t > 1, set B = {Dh exists, Jh > 0}.
There EXIST countably many Borel D_k covering B up to a Lebesgue null
remainder, with h injective on each D_k, and symmetric automorphisms S_k.
The maps S_k^{-1} composed with h and (h|D_k)^{-1} composed with S_k
have Lipschitz constants at most t. On the pieces the asserted bounds are
t^{-n}|det S_k| <= Jh <= t^n|det S_k|. The proof's derivative identity is
a.e.; deleting a Borel null set permits pointwise bounds. Disjointification
is explicitly used on p. 135. All witnesses may depend on h and t.

## Verdict and comparisons

Verdict: PASS

The full content of Lemma 3.6 survives. The cover is only up to a null
remainder, exactly as the source promises. The pointwise differentiability
and Jacobian bounds are conclusions on the returned pieces. Removing a
Borel null superset of the exceptional set in the inverse derivative
identity proves them without adding a hypothesis. Disjointification also
preserves them and is used by the book on p. 135.

Compared `vault/AnalysisBase/GeometricMeasure/Borel-Decomposition-Lipschitz-Self-Map.md`,
`lean/AnalysisBase/GeometricMeasure/SelfMapDecomposition.lean:218`, and
`Challenges/AnalysisBase/GeometricMeasure/SelfMapDecomposition.lean:26`.
The current exported statement digests match and the stored challenge
check passes. This comparison did not rebuild or record an audit.

## Binder table

There is no project-defined bundle in the target's statement closure.
`IsGoodSelfPiece` in the proof packages exactly the conclusions displayed
here; it is not a premise of the public theorem.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ` | ruled (plan.md, section 14) | Source dimension, with the zero-dimensional extension proved below. |
| `h : ℝⁿ → ℝⁿ` | source | A self-map, not a map to a different dimension. |
| `K : ℝ≥0` | standing | Finite nonnegative Lipschitz bound. |
| `hh : LipschitzWith K h` | source | Global Lipschitz continuity. |
| `t : ℝ≥0` | source | Prescribed distortion. |
| `ht : 1 < t` | source | The strict lower bound from Lemma 3.6. |
| Existential `D : ℕ → Set ℝⁿ` | source | Countable family of Borel pieces. |
| Existential `S : ℕ → (ℝⁿ ≃L[ℝ] ℝⁿ)` | source | Linear automorphisms, continuous automatically in finite dimension. |
| `k : ℕ` in each conclusion | source | Every piece and its automorphism. |
| `i : ℕ` in pairwise disjointness | source | Index after the disjointification used on p. 135. |
| `j : ℕ`, distinct from `i`, in pairwise disjointness | source | Different pieces are disjoint. |
| `x : ℝⁿ` defining B | source | Points where Dh exists and Jh>0. |
| `x : ℝⁿ` in the final conclusion | source | Pointwise differentiability and Jacobian bounds. |
| `x ∈ D k` | source | The bounds are only on the chosen piece. |

Borelness, disjointness, null remainder, injectivity, symmetry and both
metric bounds are conclusions, not assumptions in a structure. The
standard linear equivalence carries the map and inverse laws; the
continuous version carries continuity, automatic on Rⁿ. There is no
extra project-defined field to classify.

## Comparisons and witness dependence

The composition is S_k^{-1} after h on D_k, not the order in Lemma 3.3.
The inverse composition is invFunOn h D_k after S_k, on
S_k^{-1}(h(D_k)). Lean's preimage `S k ⁻¹' (h '' D k)` describes exactly
that set. Thus every evaluation of the inverse has its argument in h(D_k).
The note describes these domains correctly. The difference B minus the
union has volume zero; it has not been silently strengthened to an exact
cover. Conversely, the positive lower bound and differentiability on D_k
force D_k subset B, so there are no extraneous pieces.

The determinant bounds contain t^n and its reciprocal, with absolute
determinant. t>1 and invertibility ensure both factors in the lower bound
are positive. D and S may depend on h, n and the prescribed t. No constant
is allowed to depend on x separately or replace t by a larger unspecified
number. The extra disjointness follows by shrinking pieces, with the
same S_k and constants. The proof's null-set deletion matches the existing
misprint-list row 4; rows 4 and 8 agree with pp. 132–134 read here.

## Definitions, choices, junk and strength

Body: PASS. On endomorphisms `normDet` equals absolute determinant
(`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/NormDet.lean:389`).
Carrier/type: PASS; symmetry is in the Euclidean inner product and S_k is
an invertible linear map on the correct space. Representative independence:
PASS; pointwise derivatives are unique on each chosen piece, not an
uncontrolled representative of an a.e. gradient. Characterization: PASS;
the two metric inequalities and determinant bounds are the source's
quantitative linearization. Choice independence: PASS on all used domains.
`Function.invFunOn` uses a choice, but injectivity makes its value unique
on h(D_k); on S_k^{-1}(h(D_k)), the composition feeds it only points of
h(D_k). Its arbitrary value elsewhere never enters the conclusion.

No integral is being evaluated. `fderiv`'s fallback cannot help: actual
differentiability is asserted at every x in D_k. The inverse of t^n is not
division by zero. The statement is nonvacuous for h=id: take D_0=Rⁿ,
D_k=empty for k>0 and S_k=id, with determinant one and zero uncovered
volume. For h=2 id choose S_0=2 id; the normalized metric bounds have
constant one and Jh=2^n. Thus both the cover and quantitative controls have
substantive content.

My proof of the section 14 endpoint extension n=0: R⁰ is one point,
Jh=1, D_0 is the point and S_k is its unique automorphism; t^0=1 and the
null remainder is empty. There is no hidden infinite-dimensional use of
`finrank`. The extension remains Euclidean and supports dimension-uniform
applications. The four known traps about compact support, scalar duality,
vector integrals and weak compactness do not arise. This is the complete
self-map decomposition, not a replacement by a weaker injective-cover lemma.

## Citation-format finding

`mfg.py coherence` reports that reference 1 has relation `None`. The note
writes `exact up to ...`, which the reference parser does not accept as
`exact:` or `variant:`. Lemma 3.6 on p. 132 and its premises were checked
independently against the source (also visually on p. 132). This mechanical
metadata error does not change the mathematical verdict. A future note
edit should use a recognized relation while retaining the two disclosed
strengthenings. No note was edited here; the coherence gate is not clean.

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
