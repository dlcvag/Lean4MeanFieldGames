# Fidelity comparison: Equi-absolutely continuous paths

## Source reconstruction (written before opening the Lean implementation)

Source: `literature/books/Tran2021/appendix-minimizers.tex:16–42,80–95,161–181`,
Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Lemma D.5.
The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies this book.
The literature copy was read from the main checkout because this worktree has no
literature directory. No other auditor's comparison was read. Procedural caveat:
the note was opened during citation discovery, before this source reconstruction;
the Lean implementation and its dependencies have not yet been opened.

The source fixes a dimension n, a C² Lagrangian on the flat torus times Rⁿ,
and θ > 0 with θI ≤ D²vv L ≤ θ⁻¹I everywhere. It fixes T > 0, terminal
point x₁, and a Lipschitz initial cost g. Lemma D.5 imports the settings of
the compactness lemma: a sequence γₖ in AC([0,T],Tⁿ), all ending at x₁,
and one C > 0 bounding every path's action. Its conclusion is equi-absolute
continuity on [0,T]. The proof bounds the L² norm of each velocity uniformly,
then bounds its integral over every Borel B by a common constant times |B|½.
The initial cost does not enter this lemma's estimate.

The source uses, rather than explicitly defines, equi-absolute continuity.
Its intended quantifiers are: for every ε > 0, there exists δ > 0, such that
for every k and every finite disjoint collection of subintervals of [0,T]
with total length less than δ, the sum of path increments in norm is less
than ε. δ can depend on ε and the whole fixed family and interval, but not
on k or the selected intervals. The source proof gives this by integrating
|γₖ′| over their union and choosing δ with C√δ < ε. In particular, a common
one-interval continuity modulus alone is not the definition. The action,
terminal endpoint and Lagrangian assumptions are sufficient conditions for
this property, not premises to include in the definition of the property.

## Source against note

The note correctly treats this as a definition, not as a formalization of the
whole assertion of Lemma D.5. Its finite-family condition is exactly the property
established by the source's Borel-set estimate. It deliberately uses Euclidean
paths (lifts), rather than arbitrary discontinuous representatives of torus points.
This is the concrete Euclidean setting permitted by `plan.md` section 14, with
an identified use in periodic action compactness.

Here is the mathematical check of that setting change. Projection to the flat
torus is 1-Lipschitz, so equi-absolute continuity of lifts implies that of the
projected paths. Conversely, for continuous lifts of an equi-absolutely continuous
family on the torus, choose the common small-interval modulus so every projected
subpath stays in a ball of radius less than a quarter of the injectivity scale.
Its continuous lift stays in the corresponding local sheet. Euclidean endpoint
distance then equals torus endpoint distance for every sufficiently short
interval. Apply the source's finite-family bound after decreasing δ to this
common length threshold. This proves the converse. Different continuous lifts
of a given curve differ by a constant integer vector and have identical
increments. The source curves are AC, hence continuous, so this applies.

Replacing [0,T] by an arbitrary nondegenerate compact interval is justified by
translation and positive affine reparametrization: finite disjoint intervals
correspond, lengths scale by the fixed affine factor, and increments do not
change. Reversing the named endpoints leaves the interval unchanged. On a
singleton every increment is zero. These are consistent extensions of the
source's usage, explicitly disclosed in the note, not restrictions of it.
Extending a path to all real times imposes no condition outside the interval.

## Binder and hypothesis table

The rows include the internal quantifiers of the defining predicate and the
expanded interval-family membership condition. There is no project-defined
structure with additional fields in this declaration's closure: `Euc` is an
abbreviation, not an admissibility bundle.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `{n : ℕ}` | standing | Finite Euclidean dimension of the source; dimension zero gives the harmless singleton-space case. |
| `γ : ℕ → ℝ → Euc n` | ruled (plan.md section 14, Setting) | Concrete Euclidean path sequence; lift equivalence and extension outside the interval justified above. No continuity is assumed merely to define the property. |
| `a : ℝ` | ruled (plan.md section 14, Setting) | General interval endpoint; the source uses 0; reparametrization checked above. |
| `b : ℝ` | ruled (plan.md section 14, Setting) | General interval endpoint; the source uses T; reversal and degeneracy checked above. |
| `ε : ℝ` | source | Arbitrary tolerance in the property inferred from the source estimate. |
| `0 < ε` | source | Strictly positive tolerance. |
| `δ : ℝ` | source | Existential common length threshold. |
| `0 < δ` | source | Positive threshold, so the condition is not vacuous. |
| `k : ℕ` | source | Every member of the sequence, after δ is chosen. |
| `E : ℕ × (ℕ → ℝ × ℝ)` | typing | Encoding of an arbitrary finite interval family. |
| `E.1 : ℕ` | typing | Number of intervals; all finite cardinalities are allowed. |
| `E.2 : ℕ → ℝ × ℝ` and its two endpoint components | typing | Endpoint encoding; unused indices have no effect. |
| `E ∈ AbsolutelyContinuousOnInterval.disjWithin a b` | source | Disjoint subintervals inside the common domain. |
| `i : ℕ` in the membership predicate | typing | Index of one encoded interval. |
| `i ∈ Finset.range E.1` | typing | Restricts checks to the finite collection. |
| `(E.2 i).1 ∈ uIcc a b` | source | First endpoint lies in the common interval. |
| `(E.2 i).2 ∈ uIcc a b` | source | Second endpoint lies in the common interval. |
| Pairwise interval indices `i,j`, membership in `range E.1`, and `i ≠ j` | typing | Expands the meaning of pairwise, without imposing an additional mathematical premise. |
| `Disjoint (uIoc (E.2 i).1 (E.2 i).2) (uIoc (E.2 j).1 (E.2 j).2)` for distinct indices | source | Nonoverlap of interval interiors, allowing common endpoints via half-open intervals. |
| `∑ i ∈ range E.1, dist (E.2 i).1 (E.2 i).2 < δ` | source | Total interval length is strictly below the common threshold. |
| Summation indices and `range E.1` in both sums | typing | Finite sums over precisely the chosen intervals. |
| `d : ℕ` in `Euc d := EuclideanSpace ℝ (Fin d)` | typing | Parameter of the transparent Euclidean carrier abbreviation, instantiated by n. |

## Note against Lean; separate definition checks

Implementation: `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:58–63`.
Carrier: `lean/PDEBase/Spec/Control/Path.lean:28–29`.
Upstream interval predicate and equivalence:
`.lake/packages/mathlib/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean:90–99,158–173`.
The relocation is recorded in `docs/SPEC_CHANGES.md:977`.

- **Body: PASS.** The order is ∀ε>0, ∃δ>0, ∀k, ∀E, followed by the
  total-length implication. Thus δ is uniform in both k and the interval
  collection. Both sums use distances, so they are exactly absolute time
  differences and Euclidean path increments, independent of orientation.
- **Carrier/type: PASS.** `Euc n` unfolds to `EuclideanSpace ℝ (Fin n)`, with
  its Euclidean norm, not the sup norm on an unadorned function space. The
  predicate has type `Prop` and takes arbitrary pointwise paths. No hidden
  hypotheses about action, differentiability, or terminal values occur.
- **Well-definedness independently of representatives: PASS.** No quotient
  representatives are chosen. For the finite-family encoding, changing unused
  indices or permuting the intervals leaves membership and sums unchanged.
  For the interpretation as continuous torus lifts, integer translations leave
  all distances unchanged, as checked above. This is a pointwise property,
  appropriately not invariant under arbitrary almost-everywhere modifications.
- **Characterization: PASS.** Fixing k gives precisely the right side of
  Mathlib's `absolutelyContinuousOnInterval_iff`; moving ∀k inside the chosen
  δ expresses the extra uniformity, not merely individual absolute continuity.
  `disjWithin` uses `uIcc` for endpoints and pairwise disjoint `uIoc` intervals.
  Adjacent intervals are allowed, and zero-length intervals contribute zero.
  This is the standard disjoint-interval definition intended in the note.
- **Arbitrary choices: PASS.** There is no `Classical.choose`, selected
  representative, inverse, integral fallback, or other arbitrary value in
  this definition. The existential δ is the mathematical witness, not a
  choice-based function whose behavior outside its domain must be specified.

This is a definition, so there is no theorem constant to track. Its δ may
 depend on ε, γ, n, a and b, and cannot depend on k, E, or an interval index.
This matches the source's uniform estimate. No challenge is attached or needed
for this definition; no claim is made here to have audited Lemma D.5 itself.

## Vacuity, junk values, readability, and known traps

The predicate is inhabited nontrivially: let γₖ(t)=xₖ for arbitrary xₖ. Every
output increment is zero and δ=1 works for every ε>0. More generally a common
nonnegative Lipschitz bound M gives δ=ε/(M+1). It is not automatically true:
on [0,1], in dimension one, take γₖ(t)=sin(kt). For ε=1/2 and any δ>0 choose
k so large that π/(2k)<min(δ,1). The single interval [0,π/(2k)] has length
less than δ and increment 1. This also shows why δ must precede k.

For a=b the predicate is true for every family, correctly because all tested
endpoints coincide. For a>b it tests the same nonempty unordered interval as
for b<a. For n=0 the target is a singleton and all increments vanish, again
correctly. Empty collections have zero sum and do not trivialize the universal
quantification over nonempty collections.

No `fderiv`, division or integral occurs in the audited definition or its local
closure. The note's illustrative L² estimate is read with the usual nonnegative
bound M and L²-integrable velocities on an ordered interval; its displayed
estimate could be written with |M| if M were allowed to be negative. These
informal conventions do not introduce any premise into the formal predicate.
Its warning about a common half-Hölder modulus is sound: for
f(t)=t sin(π/t), splitting according to |t-s| versus s² gives a half-Hölder
bound, while alternating extrema approaching zero yield a divergent harmonic
sum of variations, excluding absolute continuity.

The statement is readable as the ordinary finite-interval ε–δ criterion.
It is not a weak surrogate using one interval, pointwise continuity, or an
L¹ boundedness assumption. The known traps concerning compact supports,
L∞ duality and weak L¹ compactness do not occur. The vector target has the
correct finite-dimensional Euclidean metric.

## Mechanical warnings and validation

To respect the instruction to change only this comparison, I did not run the
full `mfg.py coherence` command: it can rebuild stale exports. I read the
existing production export and ran its exact `coherence.disguised_theorems`
warning routine on this note. It returned no warnings. The exported local
closure contains only `EquiAbsolutelyContinuousOnInterval` and `Euc`, matching
the inspected source. In particular there is no argument-free `Prop` in the
closure and no hidden structure hypothesis. This was a read-only inspection,
not a build or a certification that the whole export is current.

Verdict: PASS

The definition correctly characterizes uniform absolute continuity of the
Euclidean path family, including all finite interval collections and a common
δ. The source usage, note, and Lean agree under the documented interval and
lift interpretation. The procedural deviation in the source-first workflow
is disclosed above; the implementation was not read before reconstruction.

Validation: `mfg.py audit-form` accepted this comparison (PASS). No audit or
approval was recorded, and no other file was changed.
