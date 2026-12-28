# Fidelity audit: FGU-Regularity-H

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

H1 (lines 379–381): H is measurable on T^d × R^d × (0,infinity); for a.e. x, H(x,·,·) and its actual momentum gradient are continuous on R^d × (0,infinity). The notation D_p H presupposes differentiability in p at every such (p,m). A torus function has a periodic lift. No regularity at nonpositive mass is required.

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
| dotFunctional: q : Point d | source | Vector whose dot pairing is the derivative functional |
| dotFunctional: w : Point d (evaluation) | typing | Argument of the linear functional |
| dotFunctional: i : Fin d (finite sum) | typing | Standard-coordinate pairing |

Verdict: PASS

Source against note: the note accurately reports all of H1 and explicitly discloses the Borel restriction. The 2 November entry in `docs/SPEC_CHANGES.md` supplies the required ruling; this is not a claim to cover arbitrary merely Lebesgue-measurable data. The source's use of a gradient presupposes actual momentum differentiability, so making that relationship explicit is legitimate. Exact periodicity is the lift of a torus function. Values at m≤0 are unconstrained, as in the source's positive-mass domain.

Note against Lean: all five fields match the five clauses. Each a.e. quantifier lies outside all p,m quantifiers. The intersection of the finitely many good sets recovers a single source good set. `HasFDerivAt` uses the displayed vector as a linear functional, and therefore cannot accept an unrelated candidate gradient. For any w, the finite sum defining dotFunctional evaluates to sum_i q_i*w_i. In particular, evaluation on e_i gives q_i, so the identification of the gradient is injective. The sup-norm coordinate space has the same derivatives and topology as Euclidean R^d; no Riesz-map or norm confusion changes the dot pairing.

Definition verdicts:
- Body: PASS. The finite sum is the usual dot functional; H1 is the five listed conditions.
- Carrier/type: PASS under the recorded Borel restriction and periodic coordinate representation. `RegularityH` is Prop; the functional is a continuous real linear map on a finite-dimensional space, not an arbitrary dual-space identification.
- Representatives: PASS on the stated domain. The data are bare periodic representatives. A null-set change in x that retains Borel measurability and periodicity preserves the a.e. conditions; arbitrary pointwise edits need not preserve the chosen representative class. A.e. equality only in the joint (x,p,m) product is not the equivalence asserted here.
- Characterization: PASS. The derivative clause forces DpH to be the true gradient on a common full-measure set; continuity is joint on the required open domain.
- Arbitrary choice: PASS. There is no epsilon, choose, derivative fallback or integral involved in these bodies. A continuous linear map carries only the standard linearity and continuity laws, satisfied by a finite sum of projections.

Nonvacuity: H(x,p,m)=sum_i p_i^2-m and DpH=2p satisfy every field, including in dimension zero. No growth or monotonicity condition is hidden in H1. The note is readable and does not claim an existence theorem, L-infinity duality, or weak L1 compactness.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
