# Fidelity comparison: GU-VI-Test-Pair

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Definition def.weak.sol, lines 325–346: all μ in C(closed Q;[0,∞)) with μ(0)=m₀ and υ in C¹(closed Q) with υ(T)=uT are tests. No differentiability of μ is imposed. The first integrand is (μ−m)(υ_t−H(z,Dυ,μ))+μDₚH(z,Dυ,μ)·(Dυ−Du). Finite-negative-part requirement belongs to the solution inequality; the test class itself must not conceal an extra hypothesis.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| T | standing | Time horizon; the source use has T>0. |
| m₀ | source | Prescribed continuous nonnegative periodic initial datum. |
| uT | source | Prescribed periodic C¹ terminal datum. |
| μ | source | Continuous nonnegative density test. |
| υ | source | C¹ value test. |
| H | source | Hamiltonian in Problem 1; density arguments in the source are nonnegative. |
| DpH | source | Momentum gradient in Problem 1; its derivative relation is supplied by ProblemSetting. |
| m | source | Density representative on the cylinder; source density is nonnegative. |
| Du | source | L¹ spatial derivative density (a witness where existentially bound). |
| z | source | Space-time integration/evaluation point. |
| IsVITestPair.density_continuous | source | Continuous μ on the closed cylinder via a global continuous extension. |
| IsVITestPair.density_periodic | standing | Spatial periodicity of μ. |
| IsVITestPair.density_nonneg | source | For every 0≤t≤T and every x, μ(t,x)≥0. |
| IsVITestPair.density_initial | source | μ(0,x)=m₀(x) for all x. |
| IsVITestPair.value_terminal | source | υ(T,x)=uT(x) for all x. |
| TestFunction.toFun | source | Periodic lift of the C¹ test function. |
| TestFunction.contDiff | source | C¹ regularity; equivalent extension realization of C¹ on the closed cylinder. |
| TestFunction.periodic | standing | Integer-lattice invariance in space. |
| IsVITestPair.density_nonneg.t | source | Every real time. |
| IsVITestPair.density_nonneg.x | source | Every spatial point. |
| IsVITestPair.density_nonneg.0≤t | source | Lower endpoint included. |
| IsVITestPair.density_nonneg.t≤T | source | Upper endpoint included. |
| IsVITestPair.density_initial.x | source | Every spatial point. |
| IsVITestPair.value_terminal.x | source | Every spatial point. |
| TestFunction.periodic.k | standing | Every integer lattice vector. |
| TestFunction.periodic.t | standing | Every real time in the lift. |
| TestFunction.periodic.x | standing | Every spatial point in the lift. |
| TestFunction.periodic.i | typing | Coordinate of the translated point. |
| TestFunction.timeDeriv.φ | source | The supplied test function; fields toFun, contDiff, periodic are expanded above. |
| TestFunction.timeDeriv.z | typing | Time-derivative evaluation point. |
| TestFunction.spaceGradient.φ | source | The supplied test function. |
| TestFunction.spaceGradient.z | typing | Spatial-derivative evaluation point. |
| TestFunction.spaceGradient.i | typing | Coordinate direction. |

## Comparison and verdict

Verdict: PASS

Source against note: the global extension of the two tests is disclosed; continuity, nonnegativity on the closed time interval, and the exact initial/terminal conditions match def.weak.sol. Note against Lean: all five fields are present, with no differentiability or strict-positive lower bound on μ. viIntegrand uses H and DpH at the test pair (Dυ,μ), not at the solution (Du,m), and the gradient difference has the correct orientation Dυ−Du.

A C¹ function up to t=0 extends to a small negative interval by 3f(−t,x)−2f(−2t,x): values and first time derivatives match at zero, as do the spatial derivatives. Reflect similarly about T, then use a time cutoff away from [0,T] to extend globally. Spatial periodicity is preserved. Therefore restricting global periodic C¹ functions gives every source C¹ test, with identical derivatives on the closed cylinder. Continuous density tests extend by clamping time to [0,T]. These constructions preserve all required initial/terminal values; no extra source test is lost.

Definition bodies: PASS for both the predicate and the integrand. Carriers/types: PASS; υ is the C¹ bundle whose three fields are expanded in the table, whereas μ is only continuous. Representative independence: PASS on the closed-cylinder restrictions of the continuous tests and a.e. versions of m,Du in the first Lebesgue integral. Characterization: PASS, every source test has an extension, and no source test is lost. Arbitrary choices: PASS; the derivatives are guaranteed genuine by contDiff. H is evaluated at μ≥0 on the cylinder, so arbitrary negative-density extensions are never consulted in the VI integral.

Nonvacuity in any ProblemSetting: μ(t,x)=m₀(x), υ(t,x)=uT(x) is an admissible pair. The integrand alone asserts no measurability or integrability; those conditions are supplied by IsVISolution, as the source requires for the inequality. There is no integral fallback in viIntegrand itself and no hidden integrability premise narrowing the test class.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
