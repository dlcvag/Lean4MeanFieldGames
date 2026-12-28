# Fidelity audit: GU-Cylinder

Auditor: codex (OpenAI), 28 November 2026. Independent comparison; no other auditor's comparison read.

## Source premises recorded before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, cited by `gomesExistenceStructureFirstOrder2026`. Checked the registry pin and bibliography. The local unpinned main.tex differs only editorially in the relevant mathematics (checked by a full diff).

Standing setting (Problem 1 and section 2.1): finite T > 0; spatial flat unit torus of dimension d; Q = (0,T) × torus, with Lebesgue product measure. Functions are real valued unless a spatial vector is specified. H is measurable, continuous in (p,m) and differentiable in p with continuous p-gradient, for almost every (t,x), on p in R^d and m >= 0. Initial m0 is continuous nonnegative; terminal uT is C1. BV means L1 with finite distributional derivative; the paper additionally works with an absolutely continuous spatial derivative Du in L1. The time derivative splits uniquely into an L1 density and a singular signed measure. Boundary values of BV functions are interior traces, not arbitrary point values.

Problem 1 and section 2.1: Q is the open time interval (0,T) times the flat unit torus. Its closure includes both temporal endpoints. Scalar fields take real values, gradients take values in R^d. A periodic lift is invariant under every integer lattice translation in space, at each time. Integration is product Lebesgue measure on one fundamental cell, with no temporal boundary atoms.

## Version and mechanical checks

Current exported fingerprint: `b580188846a1aec178627bd4636ab82ffb4f00f98b8ebb1c05c54cc2ffb31511`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` ran against an already-current export, without rebuilding or writing the ledger. It emitted no warning for this note and no argument-free Prop warning in these fourteen closures. Its two failures concern stale generated book editions; its five task warnings concern other notes (including GPSM15-Lemma-Parameters and GPSM15-Remark-Threshold), and it reports 388 unnoted upstream declarations globally. These are not mathematical evidence against this definition. No other comparison or seeded-test fixture was read.

## Binder and hypothesis inventory

Each constructor repeats the parameters of its structure and takes exactly the fields listed below. Repeated binders are listed once with their scope. Upstream Mathlib structures are not project-defined bundles.

| Binder or hypothesis | Classification | Source or interpretation |
|---|---|---|
| d : Nat | standing | Finite spatial dimension; Point d is Fin d → R. |
| T : R | standing | Finite time horizon; the source uses T>0; the bare carrier definition can also form an empty interval. |
| X : Type u | typing | Target of the periodicity predicate; equality alone is needed. |
| u (universe level) | typing | Universe polymorphism of X, with no mathematical hypothesis. |
| f : SpaceTime d → X | source | Function whose spatial periodicity is being tested. |
| k : Fin d → Int | source | Every integer lattice translation. |
| t : R | source | Every time, with no time periodicity. |
| x : Point d | source | Every spatial point. |
| i : Fin d in UnitCube / lattice cast | typing | Coordinatewise half-open cube and real coercion of integers. |

## Comparison

All six declarations match the Statement: time is first in R × (Fin d → R); scalar/vector fields have the specified codomains; periodicity uses every lattice vector, time and spatial point; the domain is Ioo 0 T × UnitCube d; the measure is volume restricted to that set. Product volume is ordinary product Lebesgue measure, and the cube has volume one. No normalization in time is inserted.

The source torus is represented by a fundamental cell as authorized by plan.md section 2 (paper challenges use bare coordinate functions) and the torus decision in section 14. An integrable torus function can be pulled back to the cell and extended periodically; its integral is exactly this restricted integral. Conversely the cell gives a unique torus value at each chosen half-open representative. Fields on the whole coordinate space are not themselves required to be periodic, as the note explicitly distinguishes; no integral uses their exterior values. The cylinder is not open as a Euclidean subset in its spatial factor: 'open' refers to time and the torus geometry, and the displayed half-open cell makes that clear.

## Definition checks

- Bodies: PASS for SpaceTime, STField, STGradient, IsPeriodicInSpace, cylinder and cylMeasure individually.
- Carriers/types: PASS; finite coordinates and product measure are appropriate, and arbitrary X needs no unmentioned vector-space or topological structure for equality under translation.
- Representative independence: PASS in the intended sense. Periodic functions descend under integer shifts. The cell integral depends only on the a.e. class on the cell; unrestricted raw fields are deliberately not quotiented.
- Characterization: PASS for the torus integration model and the exact periodicity condition; no extra restriction in time.
- Arbitrary choice: PASS; the fixed half-open cell is explicit and boundary differences are Lebesgue-null. No Classical.choose or junk numerical operation.

For T<=0 the set and measure are empty/zero, exactly as the note discloses. This is an honest empty-set definition, not a positive-time existence theorem. T>0 belongs to ProblemSetting. In dimension zero the spatial factor is a singleton with mass one. Constant fields demonstrate non-vacuity at T=1. No BV trace uniqueness at T=0 is established by this note. The compact-support and L1 weak-compactness traps do not enter.

Verdict: PASS — exact carrier, periodicity and restricted-measure definitions, with degenerate horizons disclosed.
