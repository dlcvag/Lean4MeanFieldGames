# Fidelity comparison: AG-Symmetric-Velocity-Gradient

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Lines 490–495: at every interior x for locally C1,alpha v, A(x)=(Dv(x)+Dv(x)^T)/2.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

Source clarification: the initial general definition A=(Dv+Dvᵀ)/2 specializes here to A[ψ] in lines 638–659, already read with the dense-energy source. With v=(ψ_y,−ψ_x), Dv=[[ψ_xy,ψ_yy],[−ψ_xx,−ψ_xy]], and averaging with its transpose yields exactly the Lean matrix. The three real arguments are Hessian entries, not extra regularity assumptions; every triple is realized by the quadratic ψ=h₁₁x²/2+h₁₂xy+h₂₂y²/2. Both off-diagonal signs and diagonal signs are correct. The matrix is symmetric and traceless for every triple. It does not claim to be an arbitrary velocity-gradient parametrization. Division is only by the nonzero constant 2.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| symVelGrad: h₁₁ | source |
| symVelGrad: h₁₂ | source |
| symVelGrad: h₂₂ | source |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
