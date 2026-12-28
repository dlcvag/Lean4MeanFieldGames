# Fidelity comparison: GU-VI-Solution

Auditor: codex (OpenAI).

## Source premises recorded first

Source reconstructed before opening the audited notes or Lean: literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex (pinned arXiv source). Problem 1, lines 203–220, fixes a finite positive time horizon T and the flat d-torus, nonnegative continuous initial data m₀ and C¹ terminal data uT. H is Lebesgue measurable; for almost every (t,x), H and its p-gradient are continuous in (p,m), with p arbitrary and m ≥ 0. Section Notation, lines 500–539: spatial BV derivatives used as Du are absolutely continuous L¹ densities; time derivatives are signed Radon measures with unique ac/singular decomposition; endpoint values mean interior traces. All almost-everywhere quantifiers refer to cylinder Lebesgue measure.

Definition def.weak.sol, lines 325–346: (m,u) in L¹(Q;[0,∞))×BV(Q), Du in L¹. For every continuous μ≥0 with μ(0)=m₀ and every C¹ υ with υ(T)=uT, require 0≤∫[(μ−m)(υ_t−H(z,Dυ,μ))+μDₚH(z,Dυ,μ)·(Dυ−Du)] +∫μdu_t−∫μυ_t−∫m₀(υ(0)−u(0))+∫μ(T)(uT−u(T)). First integral is well defined in (−∞,+∞]; all others finite. Derivatives and traces have their source meanings.

## Evidence and binder inventory

The citation key `gomesExistenceStructureFirstOrder2026` matches bibliography/mfgv10_nn.bib and the pinned source SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`. Source labels control; the notes’ approximate line numbers refer to the earlier snapshot and do not change the identified passages. Lean inspected: `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. No challenge is assigned to this audit. No other auditor’s comparison or seeded-fixture file was read.

Each constructor uses the same parameters and listed fields. A row for a structure field classifies the full condition; subsequent rows expose its internal quantifiers. Integral evaluation variables are dummy variables, not hidden assumptions. No project bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| d | standing | Finite spatial dimension of the flat torus; Fin d is a coordinate implementation. |
| T | standing | Time horizon; the source use has T>0. |
| H | source | Hamiltonian in Problem 1; density arguments in the source are nonnegative. |
| DpH | source | Momentum gradient in Problem 1; its derivative relation is supplied by ProblemSetting. |
| m₀ | source | Prescribed continuous nonnegative periodic initial datum. |
| uT | source | Prescribed periodic C¹ terminal datum. |
| m | source | Density representative on the cylinder; source density is nonnegative. |
| u | source | Value-function representative on the cylinder. |
| Du | source | L¹ spatial derivative density (a witness where existentially bound). |
| ν | source | Finite signed time-derivative measure (a witness where existentially bound). |
| u0 | source | Initial interior trace (a witness where existentially bound). |
| uEnd | source | Terminal interior trace (a witness where existentially bound). |
| IsVISolution.density_integrable | source | m in L¹(Q). |
| IsVISolution.density_nonneg | source | m≥0 a.e. |
| IsVISolution.value_bv | source | BV and derivative/trace witnesses; all fields expanded below. |
| IsVISolution.variational | source | Every admissible μ,υ: measurable first integrand, integrable negative part, and the finite-case VI inequality. |
| IsBVCylinder.function_integrable | source | u in L¹(Q), part of BV. |
| IsBVCylinder.gradient_integrable | source | Each coordinate Du_i in L¹(Q), standing spatial absolute continuity. |
| IsBVCylinder.weak_gradient | source | For every C¹ periodic φ and coordinate i, spatial integration by parts. |
| IsBVCylinder.timeDeriv_carried | source | ν vanishes on every measurable set disjoint from the half-open representation of Q. |
| IsBVCylinder.initialTrace_integrable | source | Initial trace in L¹ of the torus. |
| IsBVCylinder.terminalTrace_integrable | source | Terminal trace in L¹ of the torus. |
| IsBVCylinder.green | source | For every C¹ periodic φ, temporal integration by parts including both endpoint traces. |
| TestFunction.toFun | source | Periodic lift of the C¹ test function. |
| TestFunction.contDiff | source | C¹ regularity; equivalent extension realization of C¹ on the closed cylinder. |
| TestFunction.periodic | standing | Integer-lattice invariance in space. |
| IsVITestPair.density_continuous | source | Continuous μ on the closed cylinder via a global continuous extension. |
| IsVITestPair.density_periodic | standing | Spatial periodicity of μ. |
| IsVITestPair.density_nonneg | source | For every 0≤t≤T and every x, μ(t,x)≥0. |
| IsVITestPair.density_initial | source | μ(0,x)=m₀(x) for all x. |
| IsVITestPair.value_terminal | source | υ(T,x)=uT(x) for all x. |
| IsVISolution.density_nonneg.z | source | Almost every cylinder point. |
| IsVISolution.variational.μ | source | Every density test. |
| IsVISolution.variational.υ | source | Every value test. |
| IsVISolution.variational.IsVITestPair | source | The five fields of the test-pair predicate are expanded below. |
| IsVISolution.variational.AEStronglyMeasurable F | source | Well-defined extended Lebesgue integral, Remark 1.4. |
| IsVISolution.variational.Integrable F⁻ | source | Excludes −∞ and undefined ∞−∞. |
| IsVISolution.variational.Integrable F | typing | Case split implementing an extended integral; not a restriction on the universal test class. |
| IsBVCylinder.gradient_integrable.i | typing | Every spatial coordinate. |
| IsBVCylinder.weak_gradient.φ | source | Every periodic C¹ test. |
| IsBVCylinder.weak_gradient.i | typing | Every spatial coordinate. |
| IsBVCylinder.timeDeriv_carried.A | source | Every ambient set. |
| IsBVCylinder.timeDeriv_carried.MeasurableSet A | typing | Signed measures are tested on measurable sets. |
| IsBVCylinder.timeDeriv_carried.Disjoint A Q | standing | Zero extension of a derivative measure on Q. |
| IsBVCylinder.green.φ | source | Every periodic C¹ test, with arbitrary endpoint traces. |
| TestFunction.periodic.k | standing | Every integer lattice vector. |
| TestFunction.periodic.t | standing | Every real time in the lift. |
| TestFunction.periodic.x | standing | Every spatial point in the lift. |
| TestFunction.periodic.i | typing | Coordinate of the translated point. |
| IsVITestPair.density_nonneg.t | source | Every real time. |
| IsVITestPair.density_nonneg.x | source | Every spatial point. |
| IsVITestPair.density_nonneg.0≤t | source | Lower endpoint included. |
| IsVITestPair.density_nonneg.t≤T | source | Upper endpoint included. |
| IsVITestPair.density_initial.x | source | Every spatial point. |
| IsVITestPair.value_terminal.x | source | Every spatial point. |
| integration/evaluation z in each BV and solution field | typing | Bound variable of each cylinder integral or field evaluation; introduces no hypothesis. |
| integration/evaluation x in each boundary field | typing | Bound variable of each torus boundary integral. |
| TestFunction.timeDeriv.φ | source | The supplied test function; fields toFun, contDiff, periodic are expanded above. |
| TestFunction.timeDeriv.z | typing | Time-derivative evaluation point. |
| TestFunction.spaceGradient.φ | source | The supplied test function. |
| TestFunction.spaceGradient.z | typing | Spatial-derivative evaluation point. |
| TestFunction.spaceGradient.i | typing | Coordinate direction. |
| integralSigned.ν | source | Finite carried derivative measure, whose integrability against continuous tests is justified below. |
| integralSigned.f | source | A continuous bounded cylinder test, not an arbitrary unguarded integrand in this use. |

## Comparison and verdict

Verdict: PASS

Source against note: Definition def.weak.sol and Remark 1.4 are faithfully separated into a measurable first integrand with finite negative part, and the finite-case inequality. Note against Lean: the algebra and all signs match weak-sol: first integrand, +∫μdν, −∫μυ_t, −∫m₀(υ(0)−u0), +∫μ(T)(uT−uEnd). The universal tests are not restricted by an Integrable hypothesis: measurability and negative-part integrability are demanded for every admissible pair, and only the real-valued inequality is conditional. If F is not integrable then F⁺ has infinite integral while F⁻ is finite, so the extended first integral is +∞ and the intended inequality is automatic. This is a correct case split, not a vacuous junk-integral workaround.

Definition body: PASS. Carrier/type: PASS with the ProblemSetting data explicitly invoked in the note’s Statement. Representative independence: PASS; m,u,Du and traces are used a.e., while ν is the uniquely determined signed derivative. Characterization: PASS, including the +∞ case allowed by the source and excluding −∞/undefined first integrals. Arbitrary choices: PASS; no arbitrary derivative certificate can evade the BV identities, and the guarded real integral is only used where it agrees with the source.

The expanded BV bundle genuinely determines the weak derivatives and traces. For the spatial identities, tensor tests with temporal cutoffs recover the usual distributional gradient; coordinate integrability gives the L¹ spatial density. For the temporal identity use interior tests first to identify ν, then tests with arbitrary endpoint values to identify both L¹ traces. Periodic smooth tests separate measures on the half-open torus model (push forward to the compact torus), so the witnesses are unique up to the appropriate null sets. The carried condition for every measurable subset outside Q also forces both Jordan parts to vanish there. Thus continuous tests are bounded on the closure of the bounded cylinder and integrable against both finite Jordan parts. This reasoning supplies the domain guard missing from the standalone Signed-Integral note; that note’s failure does not by itself invalidate these bounded uses.

A C¹ function up to t=0 extends to a small negative interval by 3f(−t,x)−2f(−2t,x): values and first time derivatives match at zero, as do the spatial derivatives. Reflect similarly about T, then use a time cutoff away from [0,T] to extend globally. Spatial periodicity is preserved. Therefore restricting global periodic C¹ functions gives every source C¹ test, with identical derivatives on the closed cylinder. Continuous density tests extend by clamping time to [0,T]. These constructions preserve all required initial/terminal values; no extra source test is lost.

The four other terms really are finite: μ and υ_t are bounded on the closed cylinder; ν has finite Jordan parts carried there; traces are L¹; m₀,uT and boundary values of μ,υ are bounded by continuity and periodicity. Thus the standalone Signed-Integral failure has no failing instance here. Initial/terminal boundary values are traces, not arbitrary pointwise values of a representative of u.

Nonvacuity: for d=1,T=1,H=p²−m,DpH=2p,m₀=m=1,u=1−t,uT=0 and its derivative/trace data, integrate the υ_t terms using μ(0)=1 and υ(T)=0. The VI expression reduces to ∫[(μ−1)²+(μ+1)|Dυ|²], hence is nonnegative for every test. All these smooth/continuous test terms are integrable. This checks both the pairing signs and the boundary signs independently of an existence theorem.

## Mechanical warnings and known traps

These are definitions, constructors and projections, not existence or uniqueness theorems. No weak lemma is being substituted for a paper theorem. Constructors take exactly the fields listed in the table; projections select the corresponding data without adding witnesses or hypotheses. No scalar L∞ duality assertion, weak L¹ subsequence assertion, abstract vector-space assumption, or misuse of compact support on a restricted measure occurs. Test functions here are deliberately periodic, not C_c(Q), and time boundary values are retained where the source retains them.

Mechanical check: `python3 tools/mfg.py coherence` completed with exit 1: stale built book edition, stale built status edition, and stale docs/ledger.csv (989 notes; 3 problems). Its five warnings concerned FGU/GPSM tasks, none of these fourteen notes. No zero-argument Prop warning was emitted for any audited declaration. No generated file was rewritten. This is a source/code audit; no Lean build or new Lean counterexample proof was run.
