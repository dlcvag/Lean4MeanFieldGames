# Fidelity comparison: GU-Time-Derivative-Parts

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Section sec:note, lines 514–532: for a BV function u, du_t = u_t^{ac} dxdt + du_t^s uniquely, with integrable density and singular signed measure. Singular nonnegativity means du_t^s is nonnegative, not that the entire derivative is nonnegative. Decomposition is independent of the representative of u and density versions up to a.e. equality.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| ν | source | Finite signed time-derivative measure (a witness where existentially bound). |
| timeDerivAC.z | typing | Evaluation of the RN density representative. |
| SingularPartNonneg.A | source | Every ambient measurable set. |
| SingularPartNonneg.MeasurableSet A | typing | Signed measure positivity is checked on measurable sets. |

## Comparison and verdict

Verdict: PASS

Source against note and note against Lean: the ac density is `ν.rnDeriv volume`; singular nonnegativity is positivity on every measurable set of `ν.singularPart volume`. It is not positivity of ν itself. For a ν carried by Q, the full-volume and cylinder-restricted decompositions agree on Q, and the singular remainder vanishes outside Q.

I inspected the pinned Mathlib source, MeasureTheory/VectorMeasure/Decomposition/Lebesgue.lean. Its `rnDeriv` is the difference of the two Jordan RN densities, `integrable_rnDeriv` proves integrability, `singularPart_add_withDensity_rnDeriv_eq` proves the decomposition, and `mutuallySingular_singularPart` gives singularity. The required decomposition instance exists for σ-finite volume. Thus the note’s unverified Mathlib assertion is independently checked here.

Definition body: PASS. Carrier/type: PASS; finite signed measures and ordinary real density functions are appropriate. Representative independence: PASS a.e. for RN densities, and exactly for the singular signed measure. Characterization: PASS by Lebesgue decomposition and uniqueness. Arbitrary choices: PASS at the source a.e. level: RN chooses a representative, but values on null sets carry no claim. ENNReal.toReal is applied to RN derivatives finite a.e. for finite Jordan measures, so it causes no mathematical loss on a positive-measure set.

Examples: ν=−volume restricted to Q has a negative ac density but zero singular part, so SingularPartNonneg holds; ν=δ_z with z∈Q has zero ac density and positive singular part, so it also holds; ν=−δ_z fails. These distinguish the intended condition from positivity of the whole derivative and from absence of a singular part.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
