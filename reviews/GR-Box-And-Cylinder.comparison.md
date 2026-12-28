# Fidelity comparison: GR-Box-And-Cylinder

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Problem problem_mfg (376–396), Notation (533–543), hprect (2339–2350): N≥1, T>0, and for each i=1,…,N real endpoints a_i<b_i. Ω=∏(a_i,b_i); Q_T=[0,T]×Ω, with spatial boundary and temporal endpoints distinguished. Spatial lengths and pairings are Euclidean. Points and times are universally variable; closure is the actual topological closure under these nondegeneracy assumptions.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| a : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| b : Point N | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| T : ℝ | source | Rectangular-domain endpoints and terminal time; nondegeneracy is a standing condition on their use. |
| vnorm: p | source | Euclidean vector and covector. |
| dotFunctional: q | source | Euclidean vector and covector. |
| boxOpen/boxClosed: i | typing | Finite product/sum index and argument of the represented linear functional. |
| dotFunctional: i | typing | Finite product/sum index and argument of the represented linear functional. |
| dotFunctional evaluation: w | typing | Finite product/sum index and argument of the represented linear functional. |

## Comparison and definition checks

Source → note: the rectangle and time-first convention agree. The note explicitly changes Q_T to its open-time version for integration, a null-set change, and uses the accepted coordinate carrier (docs/GR_GU_QUESTIONS.md question 1). Note → Lean: Set.pi Ioo/Icc, product Ioo/Icc, set difference, sqrt(dotProduct p p), and the sum of coordinate projections reproduce every displayed formula.

Body: PASS. Carrier/type: PASS, finite-dimensional real coordinate space with explicit Euclidean vnorm; the ambient sup norm does not replace Euclidean growth. Representative independence: PASS, these are actual points and sets. Characterization: PASS on the stated paper setting. Arbitrary choice: PASS, none.

The raw definitions deliberately allow N=0, T≤0 or degenerate intervals; this is total syntax, not a theorem about such domains. In particular with N=1 and a=b=0, boxClosed={0} is NOT closure(boxOpen)=∅. Thus the bar notation and the phrase “lateral boundary” must be read under the nondegeneracy condition explicitly deferred by the note to GR-Standing-Assumptions. No such closure identity is asserted by the Lean bodies. For a_i<b_i, coordinatewise closure proves it. For T>0, the missing temporal endpoints are Lebesgue-null. N=1, a=0,b=1,T=1 witnesses a nonempty cylinder. No integrals or divisions are hidden in these definitions.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
