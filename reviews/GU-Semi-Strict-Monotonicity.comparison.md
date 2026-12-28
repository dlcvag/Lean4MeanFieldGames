# Fidelity comparison: GU-Semi-Strict-Monotonicity

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Assumption onH.strict-monotone, lines 595–600, includes onH.monotone (lines 538–550): for a.e. z and every p₁,p₂,m₁,m₂≥0 the monotonicity expression (−H₁+H₂)(m₁−m₂)+(m₁DₚH₁−m₂DₚH₂)·(p₁−p₂) is nonnegative, and is strictly positive whenever m₁≠m₂. No strictness is required for different momenta at equal densities.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| T | standing | Time horizon; the source use has T>0. |
| H | source | Hamiltonian in Problem 1; density arguments in the source are nonnegative. |
| DpH | source | Momentum gradient in Problem 1; its derivative relation is supplied by ProblemSetting. |
| HypothesisSemiStrictMonotone.toHypothesisMonotone | source | Inherited Assumption 1 bundle; its monotone field is expanded below. |
| HypothesisMonotone.monotone | source | Source hmon: a.e. z, all p₁,m₁,p₂,m₂ with m₁,m₂≥0, pairing≥0. |
| HypothesisSemiStrictMonotone.strict | source | Source onH.strict-monotone: same quantifiers, m₁≠m₂ implies pairing>0. |
| monotone.z | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| monotone.p₁ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| monotone.m₁ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| monotone.p₂ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| monotone.m₂ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| monotone.0≤m₁ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| monotone.0≤m₂ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.z | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.p₁ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.m₁ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.p₂ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.m₂ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.0≤m₁ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.0≤m₂ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |
| strict.m₁≠m₂ | source | A.e. z followed by all momentum/density pairs and precisely the displayed domain/strictness conditions. |

## Comparison and verdict

Verdict: PASS

Source against note and note against Lean agree: the inherited non-strict monotonicity field is retained, and the additional field requires strict positivity only when m₁≠m₂. The signs, density-weighted gradients and dot pairing coincide with hmon. Separate a.e. sets for the two fields have a common conull intersection; strictness does not use density-dependent null sets.

Definition body: PASS. Carrier/type: PASS, a Prop extending the correct monotonicity bundle. Representative independence: PASS for common z-null changes of the Hamiltonian/gradient sections. Characterization: PASS; it neither requires strict convexity in p nor omits the base monotonicity. Arbitrary choices: PASS, none.

Nonvacuity and sign check: for H(p,m)=p²−m in d=1, DpH=2p, the expression expands to (m₁−m₂)²+(m₁+m₂)(p₁−p₂)². It is nonnegative for nonnegative densities and strictly positive whenever the densities differ, even at equal momenta. At m₁=m₂=0 it is zero for arbitrary momenta, as permitted. This definition uses no norms, real powers, integrals or totalized derivatives.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
