# Fidelity audit: FGU-Congestion-Growth-Assumption

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

Assumption onH.congestiongrowth (lines 468–475) includes H1 and H3 (continuous extension of m D_pH to m=0). There exist global C>0, alpha>1, beta>0, tau in [0,1]. For a.e. x and every p,m>0, H(x,0,m) ≤ -m^beta/C+C; |D_pH| ≤ C(1/m+1/m^tau)|p|^(alpha(1+tau/beta)-1)+C(m^(beta-beta/alpha)+1/m); H ≥ |p|^(alpha(1+tau/beta))/(C(m^tau+1))-C(m^beta+1). Both tau endpoints are included.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | standing | Finite dimension |
| H : Point d → Point d → ℝ → ℝ | typing | Hamiltonian values on the positive-mass domain |
| DpH : Point d → Point d → ℝ → Point d | typing | Candidate gradient, identified by separately imposed H1 |
| C : ℝ | source | One global growth constant stored as data |
| α : ℝ | source | Global momentum exponent |
| β : ℝ | source | Global density exponent |
| hC : 0 < C | source | Positive growth constant |
| hα : 1 < α | source | Strictly superlinear exponent |
| hβ : 0 < β | source | Positive density exponent |
| H_zero_momentum_upper | source | Source zero-momentum upper bound |
| H_zero_momentum_upper: x under cube-a.e. | source | Uniform good set |
| H_zero_momentum_upper: m : ℝ | source | Every positive mass |
| H_zero_momentum_upper: 0 < m | source | Positive-mass domain |
| DpH_upper | ruled | docs/SPEC_CHANGES.md, 4 and 11 November 2026: retained coordinate norm convention; norm-equivalence proof below |
| DpH_upper: x under cube-a.e. | source | Uniform good set, independent of p,m |
| DpH_upper: p : Point d | source | Every momentum |
| DpH_upper: m : ℝ | source | Every positive mass |
| DpH_upper: 0 < m | source | Positive-mass domain |
| H_lower | ruled | docs/SPEC_CHANGES.md, 4 and 11 November 2026: retained coordinate norm convention; norm-equivalence proof below |
| H_lower: x under cube-a.e. | source | Uniform good set, independent of p,m |
| H_lower: p : Point d | source | Every momentum |
| H_lower: m : ℝ | source | Every positive mass |
| H_lower: 0 < m | source | Positive-mass domain |
| self argument of C projection | typing | Reads the supplied constant |
| self argument of α projection | typing | Reads the supplied momentum exponent |
| self argument of β projection | typing | Reads the supplied density exponent |
| τ : ℝ | source | Congestion exponent |
| hτ : 0 ≤ τ ∧ τ ≤ 1 | source | Both endpoint restrictions of the source |
| hτ.1 : 0 ≤ τ | source | Lower endpoint included |
| hτ.2 : τ ≤ 1 | source | Upper endpoint included |
| flux_extension : ContinuousFluxExtension DpH J | source | H3, included in the source congestion assumption |
| self argument of τ projection | typing | Reads the supplied congestion exponent |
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

The inequalities have exactly the source's m denominators, parentheses and powers. The lower coefficient is 1/(C(m^τ+1)), not 1/(C m^τ)+1. The gradient power is α(1+τ/β)-1 and its additive term is C(m^(β-β/α)+1/m). Both τ=0 and τ=1 are allowed. The flux bundle is expanded in the table: there is no hidden zero-flux or extra derivative assumption.

H1 is not in this structure. This factorization is explicit in the Statement and is the owner-recorded change in `docs/SPEC_CHANGES.md`, 11 November 2026; H1 is supplied by HypothesisMonotone for the same H,DpH in the main theorem. Accordingly this body characterizes the growth component, not full source regularity by itself. The table contains every field, including fields read through projections, and each constructor takes exactly those fields. All constants precede the a.e. x and universal p,m quantifiers; none may depend on x,p,m. The finitely many good sets intersect to the common good set of the source.

The structure lives in Type, because it stores real parameters. Nonemptiness expresses existence of source constants; a theorem taking such a structure applies to each admissible choice, and exponents may depend on its α,β. Projecting C,α,β is deterministic for a supplied instance, not an implicit choice of an optimal set of parameters. Multiple admissible instances do not undermine the definition.

Norm-equivalence proof: set k=α(1+τ/β)>1 and K=max(1,sqrt(d)). Use ||v||∞≤|v|₂≤K||v||∞. Source to formal: the gradient momentum power costs a factor K^(k-1); the Hamiltonian lower power needs no larger coefficient. Formal to source: the gradient's output norm costs K; the lower power costs K^k in C. One common larger C absorbs these, and it also weakens the zero-momentum and negative lower-bound terms. The positive m-dependent factors are untouched, as are α,β,τ. Thus the existence class of constants is unchanged. Continuity of the flux is invariant under the equivalent finite-dimensional norms.

Definition verdicts:
- Body: PASS. The source growth bounds plus H3 are exact after the disclosed norm change and separate H1.
- Carrier/type: PASS. The Type-valued structure stores constants, ranges, three inequalities, and a proof-valued flux extension. The constructor adds nothing beyond these fields.
- Representatives: PASS for the specified coordinate convention. The bounds and boundary flux properties hold on common a.e. x sets; J's positive branch is fixed globally by its formula, as disclosed and recorded in the adoption decision. Negative mass is unused.
- Characterization: PASS for the factored assumption. Given H1 externally, the structure gives the source condition, and conversely a source model yields these fields with adjusted C and the canonical positive branch of J. This is stronger than merely being consistent with the source: the converse and forward constructions are explicit.
- Arbitrary choice: PASS on the source domain. Parameters are supplied, not chosen internally. The finite right limit uniquely determines J at zero a.e.; no forced zero value is imposed. C,α,β,m denominators are positive where used, m^τ+1>0, and k-1>0 ensures a legitimate zero-momentum power. No junk integrals occur.

Nonvacuity: the power example H=sum_i p_i^2-m, DpH=2p, J=2mp, α=2, β=1, τ=0 and C≥2 satisfies all fields. At τ=0 the factor 1+1/m dominates one and the Hamiltonian lower coefficient is 1/(2C); the flux extends continuously to zero. Nonzero boundary fluxes are permitted by H3; their vanishing has not been smuggled into this definition. No weak compactness or vector-target trap is used.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
