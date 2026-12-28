# Fidelity comparison: GU-Test-Function

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Definition def.strong.sol line 272 and def.weak.sol line 338 use periodic C¹ functions on the closed cylinder. The time derivative and spatial gradient must be the derivatives of the supplied function, with one-sided endpoint interpretation/extension; smoothness in the interior alone is not sufficient. Zero terminal trace is imposed only for transport tests, prescribed terminal uT only for VI tests.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| φ | source | C¹ periodic test function. |
| TestFunction.toFun | source | Periodic lift of the C¹ test function. |
| TestFunction.contDiff | source | C¹ regularity; equivalent extension realization of C¹ on the closed cylinder. |
| TestFunction.periodic | standing | Integer-lattice invariance in space. |
| TestFunction.periodic.k | standing | Every integer lattice vector. |
| TestFunction.periodic.t | standing | Every real time in the lift. |
| TestFunction.periodic.x | standing | Every spatial point in the lift. |
| TestFunction.periodic.i | typing | Coordinate of the translated point. |
| timeDeriv.z | source | Evaluation point of the time derivative. |
| spaceGradient.z | source | Evaluation point of the spatial gradient. |
| spaceGradient.i | typing | Coordinate direction e_i. |

## Comparison and verdict

Verdict: PASS

Source against note: the global-extension representation is disclosed. Note against Lean: toFun, contDiff, periodic are exactly the three fields; timeDeriv applies the actual Fréchet derivative to (1,0), and spaceGradient applies it to (0,e_i). No boundary vanishing condition is included prematurely.

A C¹ function up to t=0 extends to a small negative interval by 3f(−t,x)−2f(−2t,x): values and first time derivatives match at zero, as do the spatial derivatives. Reflect similarly about T, then use a time cutoff away from [0,T] to extend globally. Spatial periodicity is preserved. Therefore restricting global periodic C¹ functions gives every source C¹ test, with identical derivatives on the closed cylinder. Continuous density tests extend by clamping time to [0,T]. These constructions preserve all required initial/terminal values; no extra source test is lost.

Definition body: PASS for the bundle and both derivatives. Carrier/type: PASS, a data type with a function and proof fields. Representative independence: PASS on restrictions to the closed cylinder; continuous functions agreeing there have identical interior derivatives and one-sided endpoint derivatives. This is intentionally not a quotient of arbitrary a.e. functions. Characterization: PASS by the explicit extension argument. Arbitrary choices: PASS; `ContDiff ℝ 1` implies differentiability at every evaluation point, so fderiv never uses its zero fallback. Different external extensions give the same cylinder data.

Nonvacuity: constant functions and any smooth periodic spatial function times a smooth time function are tests. Compactness of [0,T]×[0,1]ᵈ ensures bounded values and derivatives. One does not infer compact support merely from using a restricted measure, and no such support claim is made.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
