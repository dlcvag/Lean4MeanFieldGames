# Fidelity audit: FGU-Power-Growth-Assumption

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

Assumption onH.powergrowth (lines 457–465) includes H1. There exist global constants C>0, alpha>1, beta>0, independent of x,p,m. For a.e. x and all p and m>0: H(x,0,m) ≤ -m^beta/C+C; |D_pH| ≤ C(|p|^(alpha-1)+m^(beta-beta/alpha)+1); H ≥ |p|^alpha/C-C(m^beta+1). Euclidean vector norm is understood. Constants may be increased, as stated in the preceding convention on C.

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

Verdict: PASS

All three formulas in the note and Lean agree with the source after the declared change from Euclidean to sup norm and the factoring of H1. In particular the exponent is β-β/α (not β-1), the derivative bound has its final +1, and the zero-momentum bound has negative m^β/C.

H1 is not in this structure. This factorization is explicit in the Statement and is the owner-recorded change in `docs/SPEC_CHANGES.md`, 11 November 2026; H1 is supplied by HypothesisMonotone for the same H,DpH in the main theorem. Accordingly this body characterizes the growth component, not full source regularity by itself. The table contains every field, including fields read through projections, and each constructor takes exactly those fields. All constants precede the a.e. x and universal p,m quantifiers; none may depend on x,p,m. The finitely many good sets intersect to the common good set of the source.

The structure lives in Type, because it stores real parameters. Nonemptiness expresses existence of source constants; a theorem taking such a structure applies to each admissible choice, and exponents may depend on its α,β. Projecting C,α,β is deterministic for a supplied instance, not an implicit choice of an optimal set of parameters. Multiple admissible instances do not undermine the definition.

Norm-equivalence proof: put K=max(1,sqrt(d)), so ||v||∞≤|v|₂≤K||v||∞. With r=α-1>0, a Euclidean bound implies the sup-norm gradient bound after increasing C by at most K^r; its Hamiltonian lower bound already dominates ||p||∞^α/C. Conversely, the sup bound gives the Euclidean gradient estimate after a factor K, and the lower bound gives |p|₂^α/(C K^α)-C(m^β+1). Choose a single larger C to accommodate all factors. Increasing C weakens each inequality, including the zero-momentum bound. α,β are unchanged and no input-dependent factor is introduced. For d=0 both vector norms vanish. This verifies equivalence of existence of constants, not identity of C between conventions.

Definition verdicts:
- Body: PASS. The bounds and ranges are exact for the explicitly factored growth component.
- Carrier/type: PASS. A data structure is appropriate for named parameter-dependent exponents; the note expressly identifies the sup norm and omitted H1.
- Representatives: PASS. The inequalities hold a.e. x uniformly in p,m, so uniform-in-parameters null-set changes do not alter their content. No quotient representative is chosen.
- Characterization: PASS for the disclosed component. With H1 separately supplied, existence of these fields is equivalent to the source growth assumption, by the norm calculation above. The structure alone does not characterize regularity, and the note says so.
- Arbitrary choice: PASS. The projections return supplied data. C,α,β are strictly nonzero where used as denominators; m is positive and norms nonnegative for real powers, with α-1>0 and β-β/α>0. No silent zero-power or zero-division case changes a bound.

Nonvacuity: H=sum_i p_i^2-m, DpH=2p, α=2, β=1, and C≥2 satisfy the displayed sup-norm inequalities. The norm lower bound follows from sum_i p_i^2≥||p||∞^2. In dimension zero it reduces to H=-m. This is a meaningful growth assumption, not an existence claim or a disguised theorem assumed as a nullary Prop.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
