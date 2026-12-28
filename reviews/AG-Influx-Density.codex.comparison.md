# Fidelity comparison: AG-Influx-Density

## Source premises (recorded before reading notes or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Ashrafyan–Gomes, Quantifying and minimizing collision intensity in stationary crowd flow. Local regularity and influx, lines 424–441: x interior, 0<r<dist(x,boundary), v locally C1,alpha, m locally Lipschitz nonnegative. Circle parameter y=x+r e(theta) gives integrand m(y) max(-(v(y)-v(x)) dot e(theta),0) r.

Standing convention: Omega is a bounded simply connected planar domain with Lipschitz boundary unless explicitly weakened in the source; volume is planar Lebesgue measure; vector norms are Euclidean and matrix norms Frobenius. Sobolev and distributional objects are identified a.e. Boundary conditions are traces. Parameters above are arbitrary within the stated ranges; test quantifiers are universal, gradient/density witnesses existential. No theorem conclusion is assumed.

## Source → note → Lean

Verdict: PASS

Source clarification: the initial source reconstruction described the finite-radius influx integrand; the requested influxDensity is specifically its coefficient in eq:Fr_asymptotics, lines 443–484, namely ∫ max(−e·Dv(x)e,0). This equation was checked directly. No density m or Jacobian r belongs in this coefficient. Lean agrees with the note exactly. Dv(x) is a fixed continuous linear map, so its angular quadratic form is continuous and integrable even when fderiv takes its fallback value. The Statement expressly says the coefficient is zero where v is not differentiable. On the source's locally C1 velocity that fallback cannot occur. The quadratic form equals that of sym(Dv), by transposing the scalar. v=0 gives zero; v(z)=−z gives 2π. This is a coefficient definition, not an assertion of the asymptotic error estimate.

## Binder and hypothesis inventory

Rows include the named definitions and their project-defined dependency predicates, expanded once each. A binder classified source does not supply a missing regularity hypothesis; omissions are evaluated above. No extra hypothesis is hidden by grouping a structure.

| Binder or hypothesis | Classification |
|---|---|
| influxDensity: v | source |
| influxDensity: x | source |
| influxDensity: integration-angle-θ | source |
| ePlane: θ | source |
| dotPlane: a | source |
| dotPlane: b | source |

## Separate definition checks

Body: PASS on the source carrier; the displayed coordinate formula and signs agree. Carrier/type: PASS with the mathematical domain stated in the note and the paper's standing open-domain convention. Representative independence: PASS; pointwise geometric objects use ordinary coordinates, while the integrals and weak predicates in scope are invariant under a.e. equality. Characterization: PASS for the reasons above, including the equivalence argument where representations differ. Arbitrary choice: PASS; any explicit total extension is outside the claimed source domain, and any relevant density choice is a.e.-unique.

## Mechanical checks, scope and readability

Ran `python3 tools/mfg.py coherence` read-only: 1116 notes, 0 problems. It printed no warning for this note or its definitions, and no nullary-Prop warning. The five task-status warnings concerned FGU and GPSM notes, not these declarations; the aggregate upstream-note notice did not identify a defect here. The local definition closure above was also inspected directly; no proposition with no parameters or hidden theorem assumption occurs. No challenge was assigned, and no solution theorem was substituted for one. These are definition audits, not proofs of existence, compactness or minimality. No L∞-dual identification, L1 weak-subsequence extraction, or infinite-dimensional target is used. The test-support trap is handled by `tsupport φ ⊆ Ω` wherever tests are required. The formulas use concrete planar variables and standard mathematical conditions and are readable.

Citation checked: `ashrafyanQuantifyingMinimizingCollision2026` in `bibliography/mfgv10_nn.bib` names the authors and title of the supplied TeX source. Source equation labels control where old note line numbers/section numbers drift. Only the supplied source, conventions, notes, Lean and tooling output were used; no other system's comparison or seeded-test expectations were read. No audit record or source file was changed.
