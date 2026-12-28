# Fidelity comparison: GU-Positive-Initial-Density

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Assumption onm0.lowerbound, lines 858–867: m₀(x)>0 for every torus point x. With standing continuity and compactness this is equivalent to a positive uniform lower bound, not merely positivity almost everywhere.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| m₀ | source | Prescribed continuous nonnegative periodic initial datum. |
| HypothesisPositiveInitialDensity.pos | source | For every x, m₀(x)>0, source onm0.lowerbound. |
| HypothesisPositiveInitialDensity.pos.x | source | Every point, not an a.e. quantifier. |

## Comparison and verdict

Verdict: PASS

Source against note: Assumption 7B is positivity at every torus point. The note explicitly identifies the lifted version on every x in Rᵈ and says it is used with periodicity. Note against Lean: `pos : ∀ x, 0 < m₀ x` is exactly that property. It is not merely nonnegativity or a.e. positivity. Continuity and periodicity remain the separate standing ProblemSetting assumptions, not extra fields clandestinely introduced here.

Definition body: PASS. Carrier/type: PASS, a predicate on a field. Representative independence: PASS for periodic lifts of the same pointwise continuous torus function; intentionally not invariant under arbitrary changes on null sets. Characterization: PASS on the source continuous periodic data. Arbitrary choices: PASS, none. The constant field m₀=1 is a witness. A continuous periodic field attains its minimum on the compact torus, so strict positivity implies a uniform positive lower bound. Without continuity the predicate alone does not claim that consequence. No integrals, exponents, derivatives or junk values occur.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
