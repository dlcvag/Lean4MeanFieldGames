# Fidelity audit: FGU-Monotonicity-Assumption

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

Assumption onH.monotone (lines 420–429) includes H1. For a.e. x and every p1,p2 in R^d and m1,m2>0, (-H(x,p1,m1)+H(x,p2,m2))(m1-m2)+(m1 D_pH(x,p1,m1)-m2 D_pH(x,p2,m2))·(p1-p2) ≥ 0. The same x must work for all four variables. There are no growth parameters in this assumption.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | standing | Finite dimension of the torus; no positive-dimension restriction here |
| H : Point d → Point d → ℝ → ℝ | typing | Total representative, restricted to positive mass by the fields |
| DpH : Point d → Point d → ℝ → Point d | typing | Supplied candidate derivative; the derivative field identifies it |
| periodic_H | standing | H is a function on the torus, encoded by its lift |
| periodic_H: p : Point d | source | Every momentum |
| periodic_H: m : ℝ | source | Every mass in the source domain |
| periodic_H: 0 < m | source | Positive-mass domain |
| IsPeriodic: k : Fin d → ℤ | typing | All lattice translations in the quotient model |
| IsPeriodic: x : Point d | typing | Every point of the lifted coordinate space |
| measurable_H | ruled | docs/SPEC_CHANGES.md, 2 November 2026: Borel measurability chosen by owner |
| measurable_H: xpm and positive-mass subtype proof | typing | Borel product domain R^d × R^d × (0,infinity) |
| continuous_H_pm | source | H1 continuity jointly in momentum and positive mass, a.e. x |
| continuous_H_pm: x under cube-a.e. | source | Exceptional set independent of p,m |
| continuous_H_pm: (p,m) and 0 < m domain | source | All momenta and positive masses |
| hasFDerivAt_H_p | standing | Meaning of the source notation D_p H |
| hasFDerivAt_H_p: x under cube-a.e. | source | One good set for all p,m |
| hasFDerivAt_H_p: p : Point d | source | Differentiability at every momentum |
| hasFDerivAt_H_p: m : ℝ | source | Every mass in the source domain |
| hasFDerivAt_H_p: 0 < m | source | Positive-mass restriction |
| q in the differentiated map | typing | Momentum variable of the scalar function being differentiated |
| continuous_DpH_pm | source | H1 continuity of the actual gradient jointly in p,m |
| continuous_DpH_pm: x under cube-a.e. | source | One good set for all p,m |
| continuous_DpH_pm: (p,m) and 0 < m domain | source | Full positive-mass momentum domain |
| toRegularityH : RegularityH H DpH | source | H1 explicitly included in onH.monotone; all its fields are expanded above |
| monotone | source | Inequality hmon |
| monotone: x under cube-a.e. | source | Common exceptional set for all pairs |
| monotone: p₁ : Point d | source | First arbitrary momentum |
| monotone: m₁ : ℝ | source | First mass |
| monotone: p₂ : Point d | source | Second arbitrary momentum |
| monotone: m₂ : ℝ | source | Second mass |
| monotone: 0 < m₁ | source | First mass positive |
| monotone: 0 < m₂ | source | Second mass positive |
| dotFunctional: q : Point d | typing | Vector representing the inherited actual derivative |
| dotFunctional: i : Fin d | typing | Finite coordinate index of its dot product |
| dotFunctional: w : Point d (evaluation) | typing | Argument of the linear functional |

Verdict: PASS

The source inequality and note have exactly the signs and ordering in Lean: (-H1+H2)(m1-m2)+(m1 DpH1-m2 DpH2)·(p1-p2)≥0. There is no reversal of the monotone operator sign or loss of cross terms. Separate a.e. fields in H1 and monotone can be intersected, and the inner universal quantifiers retain one exceptional set independent of the four parameters. No condition is asserted at zero mass. The Borel restriction inherited from H1 is disclosed and ruled in `docs/SPEC_CHANGES.md`, 2 November; all inherited fields have been audited here rather than treated as a black box.

Definition verdicts:
- Body: PASS. `extends RegularityH` plus the single inequality is the stated assumption; the constructor introduces exactly these fields.
- Carrier/type: PASS. A Prop about two total functions faithfully encodes the source Hamiltonian and its derivative on positive mass, with the recorded Borel restriction.
- Representatives: PASS for the periodic Borel representative model. All differential and monotonicity assertions are a.e. x uniformly in p,m; modifications on a single null x-set preserve these assertions, subject to preserving periodicity and Borel measurability.
- Characterization: PASS. This is the full pairwise condition, not merely convexity in p or monotonicity in m separately. The latter follow by setting respectively m1=m2 or p1=p2 but would not suffice as a replacement.
- Arbitrary choice: PASS. Dot products are ordinary finite sums, and HasFDerivAt prevents fake gradients. No integral, division or fderiv fallback occurs.

Nonvacuity: take H=sum_i p_i^2-m and DpH=2p. Algebra reduces the expression to (m1+m2)sum_i(p1_i-p2_i)^2+(m1-m2)^2≥0. This also checks the sign and shows the hypothesis is not inconsistent. The definition is not a weak substitute for one of the paper's existence theorems: it is explicitly an assumption.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
