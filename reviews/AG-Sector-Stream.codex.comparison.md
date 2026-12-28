# Fidelity comparison: AG-Sector-Stream

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Proposition radial_sector_minimum, lines 2198–2221: 0<rho<R, 0<alpha<2pi, kappa>0. On the open annular sector psi(r e(theta))=kappa theta and v=kappa/r e(theta)=kappa*z/|z|².

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

Source clarification: sectorField is the dual field, not the velocity field mentioned in the initial reconstruction. Its source formula is explicitly Z=(-cos(2θ),sin(2θ)) in lines 2257–2264, checked directly after identifying the declaration. The Lean body agrees exactly. On the source annular sector, the rotated branch gives the unique θ∈(0,α), so sectorStream=κθ and sectorField=Z. cos²+sin²=1 proves the asserted unit length. Differentiation gives TD2(κθ)=(2κ/r²)Z with the displayed signs; r≥ρ>0 on the closure prevents singularities. α<2π keeps the cut outside a neighborhood of that closure. No global smoothness across the cut or minimality theorem is asserted by this note. κ=1,α=π/2 on 1<r<2 is a nonvacuous instance.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| sectorStream: κ | source |
| sectorStream: α | source |
| sectorStream: p | source |
| sectorAngle: α | source |
| sectorAngle: p | source |
| sectorField: α | source |
| sectorField: p | source |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
