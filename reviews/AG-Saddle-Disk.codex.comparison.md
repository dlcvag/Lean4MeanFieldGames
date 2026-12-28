# Fidelity comparison: AG-Saddle-Disk

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Section disk_saddle, lines 2520–2549: R>0, kappa>0; disk x²+y²<R², psi_t=kappa*x*y+t*x*y*(R²-x²-y²) for t>=0. Zero-trace radial kernel may be scaled from q0=(x²+y²-R²)/2.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

All three formulas match: strict Euclidean disk, κxy+txy(R²−x²−y²), and (x²+y²−R²)/2. The perturbation vanishes on the radius-R circle, so every parameter t preserves the trace. Positivity κ>0 and t≥0 is used for the source's energy-decrease comparison, not for the polynomial definition or trace identity. The note makes no decrease assertion for arbitrary t. diskKernel is the centered diskGenerator and disk is euclDisk at c=0 by substitution. No choice, derivatives or integrals occur in these bodies. R>0 is the geometric source range; R=0 is the empty algebraic extension. R=1,κ=1,t=0 gives the saddle witness.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| disk: R | source |
| disk: membership-point-p | source |
| diskFamily: κ | source |
| diskFamily: R | source |
| diskFamily: t | source |
| diskFamily: p | source |
| diskKernel: R | source |
| diskKernel: p | source |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
