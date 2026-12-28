# Brunn-Minkowski-Box-Unions — independent Codex fidelity comparison

## Premises reconstructed before reading Lean

There is no cited source (`sources: []`). The source-identification passage explicitly
calls this a project lemma and declines fidelity to Gardner's survey. The proposed
bibliography entry is marked unchecked; no matching survey was found in the literature
collection. No printed theorem number, premises, or page citation can therefore be
certified. Independently, the intended box form of Brunn–Minkowski concerns a positive
integer n and nonempty finite unions A,B of positive-side-length coordinate rectangles
in R^n. With Lebesgue volume, |A+B|^(1/n) >= |A|^(1/n)+|B|^(1/n).
To express either input volume as a sum of box volumes, interiors must be pairwise
disjoint within each family; intersections of boundaries have measure zero. There is
no requirement of disjointness between the two families, convexity of their unions,
or a uniform bound on their sizes or endpoints. All families and all endpoints are
universally quantified. There is no existential constant or selected witness.

## Binder inventory

Here `source` identifies the explicit project-lemma specification, not an unverified
printed theorem. The definitions used in the target are fully expanded in this inventory.

| Binder or hypothesis | Classification |
| --- | --- |
| `n : ℕ` | source |
| `[NeZero n]` (n ≥ 1) | source |
| `U : List (CoordBox n)` | source |
| `V : List (CoordBox n)` | source |
| `hU : U ≠ []` | source |
| `hV : V ≠ []` | source |
| `hUp : U.Pairwise (fun B₁ B₂ => Disjoint B₁.int B₂.int)` | source |
| `hVp : V.Pairwise (fun B₁ B₂ => Disjoint B₁.int B₂.int)` | source |
| `B₁ : CoordBox n` in both pairwise predicates | typing |
| `B₂ : CoordBox n` in both pairwise predicates | typing |
| `CoordBox.lo : Fin n → ℝ`, for each box of either list | source |
| `CoordBox.hi : Fin n → ℝ`, for each box of either list | source |
| `CoordBox.lt : ∀ i, lo i < hi i`, for each box of either list | source |
| `i : Fin n` quantified in that field | typing |
| implicit dimension parameter of the box definitions | typing |
| box argument of `CoordBox.int`, `CoordBox.set`, `CoordBox.vol` | typing |
| coordinate index in the products defining these three functions | typing |
| list argument of `boxUnion`, `totalVol` | typing |
| box and its membership proof in the union defining `boxUnion` | typing |

## Source against note

There is no verified source transcription to compare. The note correctly labels this
as a project lemma, restricts its scope to finite unions of positive boxes, and does
not claim a formalization of the general measurable-set theorem. Its n ≥ 1, nonempty
families and within-family disjoint interiors are exactly the elementary formulation
reconstructed above. The unverified proposed Gardner citation is historical context,
not evidence for a source match; this audit does not authenticate that attribution.

The intended inequality is mathematically sound: finite unions are compact and measurable;
box boundaries are null; interior disjointness identifies each union's measure with the
sum of its box volumes. The box induction described in the note is also legitimate:
separate two interior-disjoint boxes by a coordinate plane, so each resulting side
loses at least one box of that family. Cut the other family at the same volume ratio
using continuity of the finite sum of truncated side-length products. Each side has
strictly smaller combined list length, even if boxes in the other family are split.
The sums of the two matching pieces occupy opposite half-spaces and intersect only on
a null hyperplane. The inductive lower bounds add to the desired homogeneous expression;
the one-box case is the product inequality from weighted AM–GM. This does not assume
that one plane separates the whole family without cutting boxes, nor that the unions
are convex. It explains why the stated hypotheses suffice.

## Note against Lean and dependence

The actual target is at `lean/AnalysisBase/GeometricMeasure/BrunnMinkowski.lean:740`.
Its whole signature agrees with the displayed statement. `NeZero n` excludes exactly
zero natural dimension. `List.Pairwise` tests distinct positions in each list, and
`Disjoint` is symmetric, so the order of those positions has no effect. No cross-family
disjointness is imposed. Repeated boxes within a list fail the hypothesis since their
interiors contain the midpoint. Repeating a box across U and V is permitted.

The inner powers use the real exponent `(1 : ℝ) / n`; the outer power is the natural
number n. Thus the reciprocal has neither integer truncation nor division by zero.
`Pointwise` notation makes `boxUnion U + boxUnion V` the set of sums x+y, as in the
note, and the explicitly typed `volume` is product Lebesgue measure on `Fin n → ℝ`.
The real-to-extended-nonnegative-real conversion is exact on the nonnegative left side:
each total volume is strictly positive, so `ENNReal.ofReal` cannot silently truncate a
negative bound to zero. The right side is finite, since the sum of these compact sets
is compact. Consequently the extended-real formulation is the ordinary volume inequality.

All dimensions, endpoints and lists are universally quantified. No conclusion constant
or existential witness can depend on an additional parameter: there is none. In the
proof sketch only the auxiliary cutting plane depends on the supplied boxes and the
volume ratio; the final inequality is independent of that choice. There is no challenge
and no extra premise imported through a challenge or a bundle.

## Definition checks and nonvacuity

The dependency bodies are exactly those in
`lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean:28`: corners, strict inequalities,
closed and open coordinate intervals, positive side-length product, list union, and
list sum. Body: PASS. Carrier/type: PASS (finite real coordinate space and actual
sets, with real finite volumes). Independence of representatives: PASS (no quotient,
proof irrelevance for `lt`, list permutation invariance). Characterization: PASS
(the open box is the true interior, and the product is its Lebesgue volume). Arbitrary
choice: PASS (no chosen representative or junk-value branch). List multiplicities
are intentional and excluded by pairwise interior disjointness in this theorem.

For any n ≥ 1, take both lists to consist of the single unit cube. All hypotheses
hold, the two input volumes are 1, the sum is [0,2]^n, and the bound is the equality
2^n ≤ 2^n. In dimension one, U = {[0,1],[1,2]} and V = {[0,1]} is an additional
nontrivial witness: interiors of U's boxes are disjoint despite a shared boundary,
and both sides are 3. Empty lists are explicitly excluded; this is mathematically
necessary, since adding the empty set to a nonempty set gives empty sum but a positive
left side. Dimension zero is explicitly outside the theorem, consistent with the note.

There are no derivatives, integrals, unsupported compact-support claims, duality
identifications, Banach-target assumptions or weak-compactness arguments in the target.
The statement is readable and proves the full advertised finite-union inequality,
not merely a singleton case or an assumed reformulation of its conclusion. It is not
advertised as the full measurable-set Brunn–Minkowski theorem.

## Mechanical checks and verdict

`mfg.py coherence` completed with 1099 notes and zero problems. It emitted no mechanical
warning for this target or its closure, including no argument-free `Prop` warning.
The aggregate notice about 427 upstream declarations without notes does not identify a
hidden assumption of this target. Inspection of the complete local statement closure
finds only the box definitions already checked above. Generated status text is not
proof of fidelity; this comparison inspected the actual target and definitions.
No build or kernel replay was requested or performed, and no audit record was written.

Verdict: PASS

The hypotheses and conclusion agree with the project lemma, and the definitions do
not conceal an extra premise or a weakened volume inequality. The explicit finite-box
scope is respected. Historical attribution to the unchecked survey remains unverified.
Form validation: `mfg.py audit-form`.
