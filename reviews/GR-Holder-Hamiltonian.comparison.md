# Fidelity comparison: GR-Holder-Hamiltonian

Auditor: codex (OpenAI). 2026-12-01.

## Source reconstruction, recorded before opening notes or Lean

Source: `literature/papers/GomesRicciardi2026/final_version.tex` in the main checkout (the worktree has no literature directory).

Assumption hp2 items 6.5 and 7 (703–710): exist θ>0, 0<ς≤1 and C>0 with θ(N+1)<rς and |H(x,ξ)−H(y,ξ)|≤C(1+|ξ|)^θ|x−y|^ς for all x,y∈Ω,ξ∈ℝ^N. Also r>N(q−1). Rectangular theorem retains these items (2354–2359,2412).

## Binder and hypothesis inventory

Rows for bundles include their individual fields; the `.mk` constructors take precisely these parameters and fields, and projections take the corresponding bundle. Ambient implicit N is included. Local summation/integration/evaluation indices are listed where needed; standard Mathlib typeclass infrastructure is typing, not an added mathematical premise.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| N : ℕ | typing | Finite coordinate index; the paper setting N≥1 is imposed by Hypothesis.dim_pos, not by the raw carrier. |
| a | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| b | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| H | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| q | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| r | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| θ | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| ς | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| CH | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| 0<θ | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| 0<ς | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| ς≤1 | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| θ*(N+1)<r*ς | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| x | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| x∈boxOpen | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| y | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| y∈boxOpen | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| ξ | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| Hölder inequality | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |
| N*(q−1)<r | source | hp2 items 6.5 and 7; constants precede all universally varied x,y,ξ. |

## Comparison and definition checks

Source → note → Lean: the two source items are conjoined, not alternatives. The momentum factor is (1+|ξ|)^θ, the spatial factor |x−y|^ς, both via vnorm; the strict exponent restrictions have the correct direction.

Body: PASS. Carrier/type: PASS. Representative independence: PASS as a condition on pointwise H. Characterization: PASS, including equivalence of the apparent constant-sign relaxation. Arbitrary choice: PASS: θ,ς,CH are existential witnesses depending on H, geometry and exponents, but NOT on x,y,ξ.

The source requires C>0 while Lean has CH∈ℝ with no sign field. This is not an excess hypothesis or a weakening of the existential property: replace CH by max CH 1, which is positive and larger, and the right-hand multiplier is nonnegative. Every original inequality remains true, even when x=y. Conversely a source positive constant is an admissible CH. Thus no arbitrary sign can manufacture a false Hölder estimate. In the nondegenerate setting distinct x,y also force CH≥0.

For N=1,q=r=2 and H=p² independent of x, take θ=1/2,ς=1,CH=1. Both strict exponent conditions hold. No quotient or integral totalization is involved; real powers have nonnegative bases, with positive exponents θ,ς.

## Scope and mechanical checks

Read the named declarations and their project-defined dependency bodies in `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`. The citation `gomesTimeDependentFirstOrder2024` resolves in `bibliography/mfgv10_nn.bib` to Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (2026); the local TeX title and authors agree. The bibliography key's 2024 suffix is not the source version. Source line references above were checked in that TeX, not inferred from another review. No other comparison or seeded-test fixture was read.

`python3 tools/mfg.py coherence` completed with exit 1 because `docs/ledger.csv` is stale. It printed no warning for any declaration in this comparison and no argument-free Prop warning for these definitions. Its GR warnings concern the open task records for the proved existence and uniqueness theorems, not these definitions; the other warnings concern FGU/GPSM tasks, plus a project-wide count of 393 undocumented upstream declarations. No ledger was rewritten. Inspection of the actual definition bodies found no hidden nullary proposition. No compilation or proof certification is claimed by this fidelity review.

These are definitions and assumption predicates, not weakened substitutes for an existence or uniqueness theorem. There are no theorem-output constants to audit; existential witnesses below have exactly the dependencies stated. The L∞ duality, vector-valued duality and L¹ weak-compactness traps do not occur here. Support and derivative/integral totalization are checked explicitly where relevant.

Verdict: PASS

The source, note and Lean agree within the explicitly documented standing setting and recorded rulings, with the totalization and boundary qualifications above. No excess hypothesis or counterexample in that setting was found.
