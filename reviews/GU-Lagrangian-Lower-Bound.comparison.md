# Fidelity audit: GU-Lagrangian-Lower-Bound

Auditor: codex (OpenAI), 28 November 2026. Independent comparison; no other auditor's comparison read.

## Source premises recorded before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, cited by `gomesExistenceStructureFirstOrder2026`. Checked the registry pin and bibliography. The local unpinned main.tex differs only editorially in the relevant mathematics (checked by a full diff).

Standing setting (Problem 1 and section 2.1): finite T > 0; spatial flat unit torus of dimension d; Q = (0,T) × torus, with Lebesgue product measure. Functions are real valued unless a spatial vector is specified. H is measurable, continuous in (p,m) and differentiable in p with continuous p-gradient, for almost every (t,x), on p in R^d and m >= 0. Initial m0 is continuous nonnegative; terminal uT is C1. BV means L1 with finite distributional derivative; the paper additionally works with an absolutely continuous spatial derivative Du in L1. The time derivative splits uniquely into an L1 density and a singular signed measure. Boundary values of BV functions are interior traces, not arbitrary point values.

Assumption onH.Lagrangianlowerbound (lines 843–846): ess sup over Q of H(t,x,0,0) is finite. Equivalently there is one finite real upper bound C valid almost everywhere; this is a one-sided bound, not an absolute bound and not a bound depending on (t,x). Together with non-increase in m, it gives L >= -C by testing the Legendre supremum at p=0.

## Version and mechanical checks

Current exported fingerprint: `3bb078271a0a6945ae00e607b1b9a7acc657086ff32e4a72e1f3b9075ce68f01`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` ran against an already-current export, without rebuilding or writing the ledger. It emitted no warning for this note and no argument-free Prop warning in these fourteen closures. Its two failures concern stale generated book editions; its five task warnings concern other notes (including GPSM15-Lemma-Parameters and GPSM15-Remark-Threshold), and it reports 388 unnoted upstream declarations globally. These are not mathematical evidence against this definition. No other comparison or seeded-test fixture was read.

## Binder and hypothesis inventory

The mk constructor takes the same parameters implicitly and exactly the proof/data fields shown. Nested growth fields are listed individually; repeated bound variables have one row per mathematical role.

| Binder or hypothesis | Classification | Source or interpretation |
|---|---|---|
| d : Nat | standing | Finite torus dimension; Point d is the finite real coordinate space. |
| T : R | standing | Source finite positive horizon, supplied through the surrounding problem setting. |
| H : SpaceTime d → Point d → R → R | source | Hamiltonian. |
| bound | source | One existential finite real upper bound, not two-sided boundedness. |
| M : R in bound | source | Exists before the a.e. quantifier; may depend on H and Q, not z. |
| z : SpaceTime d in bound | source | Almost every cylinder point. |

## Comparison and equivalence

The sole field is exactly exists M:R, for almost every z in Q, H(z,0,0)<=M. This is equivalent to the printed finite essential supremum: a bound M bounds the essential supremum, and a finite essential supremum admits a finite real upper bound. The source's measurable real Hamiltonian and positive finite cylinder give the ordinary essential-supremum interpretation. No bound on the negative part is inserted.

The label refers to its consequence for a Legendre Lagrangian, but no Legendre transform is defined by this predicate. Under the source monotonicity, H(z,0,m)<=H(z,0,0) for m>=0, so testing the supremum defining L at p=0 gives L(z,v,m)>=-H(z,0,m)>=-M. This explanatory consequence needs monotonicity; it is correctly not an extra field of Assumption 7A.

## Definition checks

- Body: PASS; both momentum and density arguments are zero, the inequality is <=, and M is outside the a.e. quantifier.
- Carrier/type: PASS; a finite real bound is exactly what finiteness of the essential supremum means, with no unnecessary positivity assumption on M.
- Representative independence: PASS under a.e. change of the evaluated scalar function z ↦ H(z,0,0). No quotient over the momentum/density parameters is claimed.
- Characterization: PASS; both directions of the essential-supremum equivalence hold, not merely a sufficient boundedness condition.
- Arbitrary choice: PASS; an existential bound need not be canonical and is never selected by a definition. No derivative, division or potentially divergent integral occurs.

Non-vacuity: H(z,p,m)=p^2-m has H(z,0,0)=0 and witness M=0. A negative unbounded H(z,0,0), for example -1/t on 0<t<1, is also allowed, as it should be; the assumption is only an upper bound. For T<=0 the a.e. condition is vacuous because the cylinder is empty, an honest extension of the standalone predicate, not an existence theorem about the source's positive cylinder. No theorem conclusion constants, compactness, duality or support-density arguments are involved.

Verdict: PASS — exact one-sided essential-upper-bound assumption with the correct uniform quantifier order.
