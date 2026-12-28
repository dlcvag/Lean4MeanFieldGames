# Fidelity comparison: GR-Legendre-Transform

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Convex conjugate subsection (546–565) defines sup over every momentum p∈ℝ^N of p·v−H(x,p), potentially extended real. Assumption hp (604–621) supplies r>1 and C>0, continuity and strict convexity/differentiability, and uniform lower r-growth for every x∈Ω and every p. These ensure the Hamiltonian conjugate is finite for every such x,v.

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| H | source | All primal momenta are varied independently for a fixed spatial point and dual momentum. |
| x | source | All primal momenta are varied independently for a fixed spatial point and dual momentum. |
| p (dual momentum) | source | All primal momenta are varied independently for a fixed spatial point and dual momentum. |
| q (supremum momentum) | source | All primal momenta are varied independently for a fixed spatial point and dual momentum. |

## Comparison and definition checks

Source → note: the source uses an extended-real conjugate; the note explicitly uses its real-valued restriction under hp, with a stated zero fallback outside that scope. Note → Lean: iSup over every q of q·p−H x q has the correct sign and variable order.

Body: PASS in the stated standing-assumption regime. Carrier/type: PASS there, because the supremum is finite. Representative independence: PASS for actual pointwise H, not for an arbitrary a.e. class of momentum functions. Characterization: PASS under hp. Arbitrary choice: PASS under hp; the zero fallback is not reached.

Indeed |q·p|≤|q||p| and H(x,q)≥C⁻¹|q|^r−C, so q·p−H(x,q)≤|q||p|−C⁻¹|q|^r+C→−∞ as |q|→∞ since C>0 and r>1. Its range is nonempty (q=0), bounded above, and real iSup equals the extended-real conjugate. It is only evaluated for x∈Ω in the paper's energy integral. The raw total definition is NOT a general extended-real Legendre transform: H=0 and p≠0 would give 0 instead of +∞. The note expressly discloses this restriction, and the source's hp rules that example out. For H=|q|² the value is |p|²/4, a nonvacuous consistency check. No unproved boundedness premise is smuggled into the definition.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
