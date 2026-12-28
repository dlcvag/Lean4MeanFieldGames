# Coordinate-Box — independent Codex fidelity comparison

## Premises reconstructed before reading Lean

There is no cited source (`sources: []`). The source-identification passage calls this a
project definition, rather than a transcription. A filename search of the literature
collection finds no Gardner or Brunn–Minkowski source. Thus no printed premises or page
citation can be certified. The intended elementary construction can be reconstructed
independently: for a finite dimension n, endpoints a,b in R^n with a_i < b_i for every
coordinate define the closed coordinate rectangle, its open interior, and the product
of its side lengths. A finite list of rectangles defines their union and the sum of
individual volumes. The latter equals union volume only with an appropriate disjointness
condition. Dimension zero has empty product 1 and a singleton ambient space. These are
project conventions, not claims of verified attribution to a printed source.

## Binder inventory

Here `source` means the explicit specification in this project-definition note: there is
no external source to which a stronger attribution could be made. Repeated implicit
parameters are listed once with all affected declarations identified.

| Binder or hypothesis | Classification |
| --- | --- |
| `n : ℕ` in `CoordBox`, `mk`, all projections and all five definitions | source |
| `lo : Fin n → ℝ`, field and constructor argument | source |
| `hi : Fin n → ℝ`, field and constructor argument | source |
| `lt : ∀ i, lo i < hi i`, field and constructor argument | source |
| `i : Fin n` bound in `lt` | typing |
| `B : CoordBox n` in `lo`, `hi`, `lt`, `set`, `int`, `vol` | source |
| coordinate `i : Fin n` in the bodies of `set`, `int`, `vol` | typing |
| `L : List (CoordBox n)` in `boxUnion` and `totalVol` | source |
| `B : CoordBox n` and membership `B ∈ L` in the indexed union | typing |

There are exactly three fields. In particular, the positivity condition is the sole
proof field; there is no hidden regularity hypothesis or assumed geometric theorem.

## Source against note and note against Lean

The note explicitly declares the absence of a checked printed source. Its descriptions
of the intended elementary objects agree with the independently reconstructed premises.
The historical Hadwiger–Ohmann attribution is not certified by this audit. The unchecked
entry in `bibliography/proposed.bib` is not a verified citation.

The complete definitions are in `lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean:28`.
`CoordBox.mk` takes exactly the two corners and their pointwise strict inequality;
`lo`, `hi`, and `lt` are the generated projections. `Fin n` indexes from zero, whereas
the note labels coordinates from one: this is an innocuous relabeling of n coordinates.
The closed/open distinction is exact: `set` uses `Icc` at line 41, and `int` uses `Ioo`
at line 45. The finite product topology gives exactly this interior, including n = 0.
`vol` at line 49 is the real product of positive side lengths. `boxUnion` at line 55
is the membership-indexed union, and `totalVol` at line 59 is the mapped list sum.
Multiplicity affects the latter and not the former, precisely as the note explains.

## Separate definition verdicts

- Body: PASS for the structure, constructor, projections and all five definitions.
  They implement exactly the corners, intervals, product, union and sum described above.
- Carrier/type: PASS. The finite real product is a model of R^n; `Set` is appropriate
  for the two boxes and their union, and finite real volume is appropriate for the
  product and sum. Positive sides imply compactness and a nonempty open interior.
- Independence of representatives: PASS. There is no quotient or choice of equivalence
  class representative. Proof irrelevance removes dependence on the proof of `lt`.
  Endpoints are recovered coordinatewise as extrema of a nonempty rectangle, so the
  box volume also depends only on the represented rectangle. Permuting a list changes
  neither union nor sum. Duplicating a box changes the sum intentionally: the domain
  is a list, not a set of subsets, and no invariance under duplication is claimed.
- Characterization: PASS. Every positive-side-length closed coordinate rectangle has
  exactly such endpoints; every structure gives such a rectangle. The definitions do
  not merely satisfy an unrelated weaker property. The interior is the actual
  topological interior and the product is its usual Lebesgue volume.
- Arbitrary choice/junk: PASS. No `Classical.choose`, fallback, derivative, integral,
  division, or unspecified normalization occurs in any body. The `noncomputable`
  section does not insert a mathematical choice into these formulas.

## Boundary cases, vacuity, readability and traps

For every n, corners constantly 0 and 1 give a box (a Lean witness would be
`{ lo := fun _ => 0, hi := fun _ => 1, lt := fun _ => by norm_num }`). Its volume is 1.
For n = 0 the two endpoint functions are unique, inequalities are vacuous, both sets
are the singleton ambient space, and the empty product is 1. An empty list has empty
union and total volume zero. For n = 1 the repeated list of the box [0,1] has total
volume 2 and union volume 1; this confirms why the note does not identify these volumes
unconditionally. With pairwise disjoint interiors, the intersections lie on finitely
many boundary hyperplanes and have measure zero (dimension zero permits at most one
box in such a list). Thus the note's conditional identification is sound.

The definitions are readable standard finite-dimensional geometry and serve the named
box-union theorem. They are not weak replacements for a theorem. None of the compact
support, duality, vector target, or L1 weak compactness traps applies.

## Mechanical checks and verdict

`mfg.py coherence` completed with 1099 notes and zero problems. It printed no warning
for this statement or its closure, including no argument-free `Prop` warning. Its
aggregate notice of 427 upstream declarations without notes is not a warning of a
hidden assumption in this definition. Direct inspection confirms no such assumption.
No build, audit recording, approval, or repository mutation outside the two requested
comparisons was performed. This is a statement-fidelity audit, not a new kernel replay.

Verdict: PASS

The project definition faithfully describes the implemented objects, including the
zero-dimensional and multiplicity conventions. No external-source fidelity is asserted.
Form validation: `mfg.py audit-form`.
