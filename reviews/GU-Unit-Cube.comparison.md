# Fidelity comparison: GU-Unit-Cube

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Problem 1 and sec:note: domain is the flat d-dimensional unit torus, modeled by periodic lifts to Rᵈ, with normalized Lebesgue integration on a fundamental cell. Functions are invariant under integer lattice translations. A half-open unit cube avoids duplicate representatives; its boundary has Lebesgue measure zero.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| X | typing | Codomain of a periodic function; periodicity itself needs no algebra. |
| f | source | Function Point d → X tested for integer-lattice periodicity. |
| UnitCube.i | typing | Coordinate in Fin d. |
| UnitCube.x | source | Point whose every coordinate lies in [0,1). |
| IsPeriodic.k | standing | Every integer lattice vector. |
| IsPeriodic.x | source | Every spatial point. |
| IsPeriodic.i | typing | Coordinate of the integer shift. |
| universe of X | typing | Periodicity needs only a codomain, not a scalar structure. |

## Comparison and verdict

Verdict: PASS

Source against note: the unit flat torus is represented by a half-open fundamental domain; the coordinate sup norm is expressly distinguished from the source Euclidean norm. Note against Lean: Point is Fin d→ℝ, Field is Point d→ℝ, UnitCube is the product of Ico 0 1, cubeMeasure is restricted volume, and IsPeriodic quantifies every integer vector and every base point.

Definition bodies: PASS individually for both abbreviations, cell, measure and periodicity. Carriers/types: PASS; unrestricted Field does not itself purport to enforce periodicity. Representative independence: PASS for periodic lifts of torus functions; each torus class has exactly one fractional-part representative in [0,1)ᵈ. Coordinate hyperplanes forming the cell boundary have Lebesgue measure zero, so the integral measure is the usual normalized torus measure. Characterization: PASS. Arbitrary choices: PASS; fractional-part/fundamental-domain choices give the same torus integrals and no arbitrary choose operation occurs here.

The product cell has volume 1, including d=0 where the empty product is a singleton. IsPeriodic accommodates arbitrary codomains because equality under translations does not require a norm or vector-space structure. The zero scalar field is periodic; nonperiodic fields remain available but are not silently identified with periodic lifts. No integral is evaluated in these five definitions, so the note’s general downstream statement about totalized integrals is not evidence for or against this local carrier construction.

The coordinate norm is the sup norm. This does not preserve the numerical growth witness C, and the note correctly says so. For d≥1, |p|∞≤|p|₂≤√d |p|∞. Thus all positive powers are comparable. Starting from either set of growth bounds, enlarge C by the maximum of the finitely many dimension/exponent factors; increasing C weakens each bound, preserves the potential normalization and also accommodates the deviation estimate. For d=0 there is only the zero momentum, so the same conclusion is immediate. This is a concrete coordinate representation, not a claim that the same numerical C works in both norms. Finite-dimensional vector L^p is equivalent to coordinatewise membership. These are elementary proofs of the norm-convention equivalence, not an appeal to an unproved equivalence in a design note.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
