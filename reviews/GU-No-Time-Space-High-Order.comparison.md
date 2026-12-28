# Fidelity comparison: GU-No-Time-Space-High-Order

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Assumption onH.remedy-bound, lines 648–658: in addition to basic power growth with fixed α,β > 1, C > 0 and V in L^{β′}, for a.e. z, a.e. z′, and every p, |H(z,p,0)−H(z′,p,0)| ≤ C(|p|^{α(β−1)/β}+V(z)+V(z′)). The null sets precede the universal p quantifier. C,V are the growth witnesses, not newly p-dependent constants.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| T | standing | Time horizon; the source use has T>0. |
| H | source | Hamiltonian in Problem 1; density arguments in the source are nonnegative. |
| DpH | source | Momentum gradient in Problem 1; its derivative relation is supplied by ProblemSetting. |
| hpow | source | The source says in addition to Assumption 2 and uses its same witnesses. |
| HypothesisPowerGrowth.C | source | Uniform positive growth witness, not dependent on momentum or density. |
| HypothesisPowerGrowth.α | source | Fixed α>1. |
| HypothesisPowerGrowth.β | source | Fixed β>1. |
| HypothesisPowerGrowth.V | source | Potential witness on Q. |
| HypothesisPowerGrowth.hC | source | C>0. |
| HypothesisPowerGrowth.hα | source | α>1. |
| HypothesisPowerGrowth.hβ | source | β>1. |
| HypothesisPowerGrowth.V_memLp | source | V in L^{β/(β−1)}. |
| HypothesisPowerGrowth.V_ge_one | source | V≥1 a.e., source eq:assH.potential normalization. |
| HypothesisPowerGrowth.V_integral_le | source | Integral of V^{β′} bounded by the same C, source normalization. |
| HypothesisPowerGrowth.H_zero_momentum_upper | source | H(z,0,m) upper bound, source eq:assH.upper.simple. |
| HypothesisPowerGrowth.DpH_upper | source | Momentum-gradient estimate, source eq:assH.DpH.upper.simple; norm equivalence discussed below. |
| HypothesisPowerGrowth.H_lower | source | Coercive lower bound, source eq:assH.lower.simple; norm equivalence discussed below. |
| HypothesisPowerGrowth.V_ge_one.z | source | Almost every cylinder point. |
| HypothesisPowerGrowth.V_integral_le.z | typing | Bound variable of the potential integral. |
| HypothesisPowerGrowth.H_zero_momentum_upper.z | source | Almost every cylinder point, outside all density quantifiers. |
| HypothesisPowerGrowth.H_zero_momentum_upper.m | source | Every real density. |
| HypothesisPowerGrowth.H_zero_momentum_upper.0≤m | source | Nonnegative density domain. |
| HypothesisPowerGrowth.DpH_upper.z | source | Almost every cylinder point. |
| HypothesisPowerGrowth.DpH_upper.p | source | Every momentum. |
| HypothesisPowerGrowth.DpH_upper.m | source | Every density. |
| HypothesisPowerGrowth.DpH_upper.0≤m | source | Nonnegative density. |
| HypothesisPowerGrowth.H_lower.z | source | Almost every cylinder point. |
| HypothesisPowerGrowth.H_lower.p | source | Every momentum. |
| HypothesisPowerGrowth.H_lower.m | source | Every density. |
| HypothesisPowerGrowth.H_lower.0≤m | source | Nonnegative density. |
| HypothesisNoTimeSpaceHighOrder.bound | source | Iterated a.e. z, a.e. z′, all p; source remedy-bound with hpow witnesses. |
| HypothesisNoTimeSpaceHighOrder.bound.z | source | Outer almost-everywhere point. |
| HypothesisNoTimeSpaceHighOrder.bound.z′ | source | Inner almost-everywhere point. |
| HypothesisNoTimeSpaceHighOrder.bound.p | source | All momenta after both a.e. quantifiers. |

## Comparison and verdict

Verdict: PASS

Source against note: the norm convention is disclosed, the exponent is α(β−1)/β, the density argument is exactly zero, and the same C,V are used. Note against Lean: `bound` has the stated nested a.e. quantifiers followed by ∀p; it does not move p before the exceptional sets. The three growth estimates have separate a.e. sets, whose finite intersection provides their simultaneous source reading. There is no additional hidden premise in hpow.

Definition body: PASS. Carrier/type: PASS, a Prop over explicit growth witnesses, rather than a nullary claim. Representative independence: PASS for changes of V and H on a common z-null set, with all momentum sections outside it; changing H on p-dependent exceptional sets is not the source equivalence. Characterization: PASS, as the printed iterated-a.e. estimate with the disclosed norm convention. Arbitrary choices: PASS; C,V,α,β are explicit witnesses, no `choose` or fallback.

The note’s question about product-a.e. sets does not block the iterated reading actually printed. In ProblemSetting, continuity in p permits reduction to a countable dense set on a common conull set; joint measurability then gives the usual Fubini interpretation too.

The coordinate norm is the sup norm. This does not preserve the numerical growth witness C, and the note correctly says so. For d≥1, |p|∞≤|p|₂≤√d |p|∞. Thus all positive powers are comparable. Starting from either set of growth bounds, enlarge C by the maximum of the finitely many dimension/exponent factors; increasing C weakens each bound, preserves the potential normalization and also accommodates the deviation estimate. For d=0 there is only the zero momentum, so the same conclusion is immediate. This is a concrete coordinate representation, not a claim that the same numerical C works in both norms. Finite-dimensional vector L^p is equivalent to coordinatewise membership. These are elementary proofs of the norm-convention equivalence, not an appeal to an unproved equivalence in a design note.

Nonvacuity: T=1,d=1,H=p²−m,DpH=2p, α=β=2,V=1,C=4 satisfies growth, and the time/space deviation is zero. β and C are nonzero, all norm exponents are positive, and V^{β′} is integrable by V_memLp; no zero integral or division fallback is used.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
