# Fidelity audit: Power-Growth-Monotone-Hypothesis

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

Assumption onH.monotone includes H1 and (-H1+H2)(m1-m2)+(m1 DpH1-m2 DpH2) dot (p1-p2)>=0 on a single full-measure set for all p1,p2 and m1,m2>0.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| H : Point d → Point d → ℝ → ℝ | source |
| DpH : Point d → Point d → ℝ → Point d | source |
| HypothesisMonotone.toRegularityH | source |
| RegularityH.periodic_H: every p, m>0, all integer translates in x | standing |
| RegularityH.measurable_H: joint Borel measurability on positive mass | ruled (docs/SPEC_CHANGES.md, 2 November 2026, Borel first) |
| RegularityH.continuous_H_pm: a.e. x, joint continuity on positive mass | source |
| RegularityH.hasFDerivAt_H_p: a.e. x, every p, m>0, derivative equals dotFunctional(DpH) | standing |
| RegularityH.continuous_DpH_pm: a.e. x, joint continuity on positive mass | source |
| HypothesisMonotone.monotone, a.e. x before all pairs | source |
| x under the a.e. inequality | source |
| p₁ : Point d | source |
| m₁ : ℝ | source |
| p₂ : Point d | source |
| m₂ : ℝ | source |
| 0<m₁ | source |
| 0<m₂ | source |
| p in inherited H1 fields | source |
| m in inherited H1 fields | source |
| 0<m in inherited H1 fields | source |
| xpm in the inherited measurable-map lambda | typing |
| q in the inherited differentiated-function lambda | typing |
| w in the inherited derivative functional | typing |
| k : Fin d → ℤ in inherited periodicity | standing |

## Source, note and Lean

The source inequality hmon and H1 are both retained in `lean/MFG/Spec/Systems/PowerGrowth.lean:97`. The sign is (-H1+H2)(m1-m2), and the flux difference is paired with p1-p2 by dotProduct, exactly as the note states. The constructor inherits all five H1 fields inventoried above; there is no independent unrestricted derivative or hidden proposition.

Body: PASS. Carrier/type: PASS, a Prop depending on H and DpH. Representative independence: PASS for the a.e. spatial claims, on common full-measure sets; the inherited pointwise periodic/Borel requirements still concern the declared representatives. Characterization: PASS for Lasry–Lions monotonicity plus the ruled Borel H1, not merely monotonicity of H in mass or convexity in momentum. Arbitrary choice: PASS, none beyond supplying H and its derivative, which H1 identifies a.e.

The inherited Borel restriction is authorized in docs/SPEC_CHANGES.md, 2 November 2026; it is not evidence that the full Lebesgue version has been proved. The source torus is represented by a periodic H and cube-a.e. inequalities. The dot product is unchanged by using a sup norm for the coordinate carrier.

For H=norm(p)_2^2/2-m, DpH=p, the inequality's left side is (m1-m2)^2+(m1+m2)norm(p1-p2)_2^2/2. This proves satisfiability and checks the sign. Setting p1=p2 yields antitonicity in mass; setting m1=m2>0 yields monotonicity of the momentum derivative and hence convexity, as the note says. No arbitrary default derivative enters, no integral is present, and the positive-mass domain matches the source. The zero-mass extension is a separate theorem requiring power growth.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
