# Fidelity comparison: AG-Annular-Sector

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Section 5.1, lines 2090–2101: 0<rho<R and 0<alpha<2pi; Omega={r(cos theta,sin theta):rho<r<R,0<theta<alpha}. The angle is the unique theta in (0,alpha) at each point of this domain.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

The source domain is precisely the image of the product of the two open intervals; the Lean image preserves both strict endpoints. For 0<α<2π and p=r e(θ), r>0, 0≤θ≤α, the rotated point has argument θ−α/2 strictly between −π and π. Thus sectorAngle=θ. Its cut is opposite the sector midpoint and is separated from the compact closed annular sector; ρ>0 also excludes the origin. The asserted smooth neighborhood exists, including α≥π. The note supplies the parameter restrictions, and does not assert smoothness at the origin or on the cut. The explicit branch fixes the additive constant; there is no hidden choose. Zero/negative radii and α outside the stated range are only total extensions, not sectors claimed here. Witness: ρ=1,R=2,α=π/2.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| annularSector: ρ | source |
| annularSector: R | source |
| annularSector: α | source |
| annularSector: polar-coordinate-q | source |
| sectorAngle: α | source |
| sectorAngle: p | source |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
