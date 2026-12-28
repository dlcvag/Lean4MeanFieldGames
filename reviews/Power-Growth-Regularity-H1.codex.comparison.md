# Fidelity audit: Power-Growth-Regularity-H1

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

H1 is a Caratheodory condition on positive mass. The derivative is an actual momentum derivative, not an independent vector field or a default derivative of a nondifferentiable function. The registry records Borel measurability as a restricted author-approved first stage of the source Lebesgue measurability.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| H : Point d → Point d → ℝ → ℝ | source |
| DpH : Point d → Point d → ℝ → Point d | source |
| RegularityH.periodic_H: every p, m>0, all integer translates in x | standing |
| RegularityH.measurable_H: joint Borel measurability on positive mass | ruled (docs/SPEC_CHANGES.md, 2 November 2026, Borel first) |
| RegularityH.continuous_H_pm: a.e. x, joint continuity on positive mass | source |
| RegularityH.hasFDerivAt_H_p: a.e. x, every p, m>0, derivative equals dotFunctional(DpH) | standing |
| RegularityH.continuous_DpH_pm: a.e. x, joint continuity on positive mass | source |
| p : Point d in periodic_H and derivative clause | source |
| m : ℝ in positive-mass clauses | source |
| 0<m restriction | source |
| xpm : Point d × Point d × {m // 0<m} in measurable_H | typing |
| x under each a.e. quantifier on cubeMeasure | source |
| pm=(p,m) in continuousOn domains | source |
| q : Point d as differentiation argument | typing |
| w : Point d as derivative functional argument | typing |
| k : Fin d → ℤ in periodicity | standing |

## Source, note and Lean

H1 at source lines 380–381 presupposes the actual p-gradient. `lean/MFG/Spec/Systems/PowerGrowth.lean:81` enforces it with HasFDerivAt and the dot functional, rather than using fderiv as a potentially zero-valued surrogate. All five fields match the five numbered clauses of the note. Separate a.e. sets may be intersected finitely, so they do not weaken the source's order of quantification. In particular the derivative exists for EVERY p and m>0 on a common full-measure spatial set.

Body: PASS. Carrier/type: PASS, a parameterized Prop about a Hamiltonian and supplied derivative field. Representative independence: PASS as a predicate on the declared functions; it is not a predicate on arbitrary joint a.e. equivalence classes. Spatial exceptional sets in the a.e. clauses are harmless. Characterization: PASS for the project's recorded Borel reading of H1. Arbitrary choice: PASS, DpH is supplied but derivative uniqueness pins down its positive-mass values a.e.; values at nonpositive mass are expressly unused.

The source's general measurable formulation is not literally the same as joint Borel measurability. The note explicitly states Borel in its Statement, and the authorization for this restricted stage is docs/SPEC_CHANGES.md, 2 November 2026. The registry's FGU-BOREL entry keeps the Lebesgue extension open. This PASS uses that ruling; it does not certify coverage of all merely Lebesgue-measurable Hamiltonians. Periodicity of H is the pullback of a function on the torus, not a new analytic restriction. Equivalent norms do not alter the derivative or continuity.

For H=norm(p)_2^2/2-m and DpH=p all five fields hold, including global periodicity and measurability. A nondifferentiable Hamiltonian such as abs(p) at p=0 in dimension one fails HasFDerivAt even if a total fderiv would return zero. The structure assumes neither H2 nor H3, and their later derivation needs the additional growth/monotonicity hypotheses. No integral, division, unsupported Banach target, or weak-compactness inference occurs.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
