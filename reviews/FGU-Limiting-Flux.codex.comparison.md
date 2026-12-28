# Fidelity audit: FGU-Limiting-Flux

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

H3 (lines 398–413): for a.e. x and every p, the finite vector limit of m D_pH(x,p,m) as m decreases to zero exists. J equals m D_pH for m>0 and that limit at m=0; for a.e. x, J(x,·,·) is jointly continuous on R^d × [0,infinity). This determines J uniquely on the full-measure good set, with no constraint on exceptional x. Periodicity is inherited from the torus.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | standing | Finite dimension |
| DpH : Point d → Point d → ℝ → Point d | typing | Candidate momentum-gradient field; H1 is imposed separately when used |
| J : Point d → Point d → ℝ → Point d | typing | Candidate extension of the positive-mass flux |
| J_of_pos | source | The defining positive-mass branch of J in H3 |
| J_of_pos: x : Point d | ruled | docs/SPEC_CHANGES.md, owner decision of 11 November 2026 adopting the standalone coordinate-space challenge; literal defining branch at all x |
| J_of_pos: p : Point d | source | Every momentum |
| J_of_pos: m : ℝ | source | Every positive mass |
| J_of_pos: 0 < m | source | Positive branch of J |
| tendsto_at_zero | source | Finite vector right limit in H3 |
| tendsto_at_zero: x under cube-a.e. | source | Exceptional set precedes all p |
| tendsto_at_zero: p : Point d | source | All momenta on that good set |
| tendsto_at_zero: m in the limiting function | typing | Variable approaching zero through positive numbers |
| continuous_J | source | Joint continuity of the extension, including zero mass |
| continuous_J: x under cube-a.e. | source | One good set for every (p,m) |
| continuous_J: (p,m) and 0 ≤ m domain | source | Full closed nonnegative-mass half-space |

Verdict: PASS

The note matches every Lean clause, including global equality at positive mass, an a.e. right limit uniform over all p, and joint continuity on the closed half-space. The source defines the positive branch by exactly this formula. Requiring that branch globally on the coordinate space is a representative convention recorded in the adopted challenge, not a requirement for additional regularity of DpH at exceptional x. Given any source flux on the good set one may define J=m DpH at positive mass everywhere without changing the source data. Values at negative mass remain immaterial.

Definition verdicts:
- Body: PASS. All three H3 clauses are present; the limit is from m>0, not from both sides.
- Carrier/type: PASS. J is vector valued in R^d, so its boundary limit must be finite. DpH is an input; this standalone predicate is the flux-extension component, not a claim that DpH already differentiates H.
- Representatives: PASS with the stated global positive-branch convention. On the common good set J(x,p,0) is forced for every p. On an exceptional x-set no boundary continuity is promised. Simultaneous changes of DpH and its prescribed positive branch on such a set do not change H3's a.e. content.
- Characterization: PASS. Conversely, these clauses imply exactly the source's extension: J_of_pos gives the interior formula, tendsto gives its limit value, and continuous_J gives the required joint continuity. Continuity and J_of_pos already imply the displayed limit; retaining the redundant limit field does not strengthen the mathematical condition.
- Arbitrary choice: PASS on the source domain a.e. The right-neighborhood filter of zero in R is nontrivial and the vector space is Hausdorff, so two boundary limits must coincide. No Classical.choose or fallback is used. Freedom at exceptional x and negative mass is explicitly disclosed.

Nonvacuity: DpH=2p, J=2mp is a continuous example. To check that a nonzero zero-mass flux has not been excluded, in dimension one take H=p/m for positive m, DpH=1/m and J=1 for m≥0 (extend arbitrarily for m<0). It satisfies H1 and H3 and has J(x,p,0)=1. Thus a definition setting J(0)=0 would fail, but this one does not. No integral, unprotected derivative, division inside the predicate, or false compactness argument is present.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
