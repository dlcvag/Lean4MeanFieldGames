# GU-MFG-Iff-VI — fidelity audit

## Premises from the source

I checked literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex against
the PDF in that arXiv directory. Problem 1 uses any spatial dimension d in ℕ,
Q = (0,T) × 𝕋ᵈ, finite T > 0, Lebesgue measure and periodic space. H is Lebesgue
measurable, with H and its p-gradient jointly continuous in Euclidean p and r ≥ 0
at almost every space-time point.

Fix α, β > 1. Assumption 2 gives C > 0 and V in L^β′, V ≥ 1 a.e., ∫V^β′ ≤ C.
For almost every z, every vector p and every r ≥ 0, H(z,0,r) ≤
CV − r^(β−1)/C, H ≥ |p|^α/C − C(r^(β−1)+V) and |DₚH| ≤ C times the sum of
|p|^(α−1), r^((β−1)(α−1)/α) and V^((α−1)/α). Constants can increase uniformly.

For every continuous m₀ ≥ 0 and C¹ u_T, assume 1 (monotonicity of (−H,rDₚH)
in (r,p) including zero) and 5 (a.e. z then a.e. z′, all p and all nonnegative r,
deviation from H(z′,p,0) bounded by CR(r)(|p|^α+V(z)+V(z′))^(1−1/C)
for some nondecreasing R ≥ 1). Theorem 1.6 sends each VI solution with (1.7)–(1.11)
to an MFG solution. Lemma 2.2 gives the converse under 1 alone. Definition 1.7
uses both descriptions of U(m). Fix m ≥ 0 in L^β and u in BV with spatial derivative
in L^α, negative time derivative part in L^β′, a uniform bound on ∫_{s<t<T}
m(t−s,x−y)|Du|^α over every s ∈ [0,T] and torus shift y, and positive part of
−uₜ + H(z,Du,0) in L^β′. The signs on measures use Jordan decomposition.

Definition 1.1 requires (1.2), distributional HJ with equality of densities on m > 0,
transport for all C¹ tests vanishing at T with initial term, interior terminal trace
≤ u_T and (1.5). Definition 1.3 tests all continuous μ ≥ 0 starting at m₀ and all
C¹ v ending at u_T. Remark 1.4 allows +∞ in the first integral only.

## Binders and fields

| Binder or hypothesis | Classification |
| --- | --- |
| d, natural spatial dimension | standing |
| T, finite horizon | standing |
| z, a.e. space-time point in Q | standing |
| H, Hamiltonian | source |
| Ambient functions extend the coordinates beyond Q and r beyond the physical domain | typing |
| m, density field | source |
| Du, spatial gradient | source |
| ν, finite signed time derivative | source |
| DpH, momentum derivative | source |
| m₀, initial datum | source |
| uT, prescribed terminal cost | source |
| hset, ProblemSetting | source |
| ProblemSetting.horizon_pos | standing |
| ProblemSetting.periodic_H, periodic lift extended outside the time interval | standing |
| ProblemSetting.aemeasurable_H, each section | ruled (docs/SPEC_CHANGES.md, 30 November 2026) |
| ProblemSetting.continuous_H_pm | source |
| ProblemSetting.hasFDerivAt_H_p | source |
| ProblemSetting.continuous_DpH_pm | source |
| ProblemSetting.initial_continuous | source |
| ProblemSetting.initial_periodic | source |
| ProblemSetting.initial_nonneg | source |
| ProblemSetting.terminal_contDiff | source |
| ProblemSetting.terminal_periodic | source |
| p, arbitrary momentum | source |
| r, density argument | source |
| r ≥ 0 including vacuum | source |
| HypothesisPowerGrowth.C | source |
| HypothesisPowerGrowth.α | source |
| HypothesisPowerGrowth.β | source |
| HypothesisPowerGrowth.V | source |
| HypothesisPowerGrowth.hC | source |
| HypothesisPowerGrowth.hα | source |
| HypothesisPowerGrowth.hβ | source |
| HypothesisPowerGrowth.V_memLp | source |
| HypothesisPowerGrowth.V_ge_one | source |
| HypothesisPowerGrowth.V_integral_le | source |
| HypothesisPowerGrowth.H_zero_momentum_upper | source |
| HypothesisPowerGrowth.DpH_upper | source |
| HypothesisPowerGrowth.H_lower | source |
| Fact (0 < d) for both targets | ruled (plan.md section 7, explicit positive-dimension restriction) |
| hmon, HypothesisMonotone | source |
| HypothesisMonotone.monotone | source |
| p₁, first momentum | source |
| p₂, second momentum | source |
| m₁, first density | source |
| m₂, second density | source |
| m₁ ≥ 0 | source |
| m₂ ≥ 0 | source |
| hpow, Assumption 2 data | source |
| hhigh, Assumption 5 data | source |
| z′, second a.e. point | source |
| HypothesisHighestOrderFree.R | source |
| HypothesisHighestOrderFree.R_monotone on nonnegative arguments | source |
| HypothesisHighestOrderFree.R_ge_one there | source |
| HypothesisHighestOrderFree.bound with the same growth data | source |
| hreg, bounds (1.7)–(1.10) | source |
| SolutionRegularity.density_memLp | source |
| SolutionRegularity.gradient_memLp for each i | source |
| SolutionRegularity.timeDeriv_singular_nonneg | source |
| SolutionRegularity.timeDeriv_negPart_memLp | source |
| SolutionRegularity.shifted_energy_bounded | source |
| K, one finite bound | source |
| s, time shift | source |
| s ∈ [0,T] | source |
| y, spatial shift modulo the cube | source |
| integrability for each shift | source |
| integral ≤ K for each shift | source |
| hH, bound (1.11) | source |
| HJUpperIntegrability.timeDeriv_singular_nonneg | source |
| HJUpperIntegrability.posPart_memLp at density zero | source |
| IsVISolution.density_integrable | source |
| IsVISolution.density_nonneg | source |
| IsVISolution.value_bv | source |
| IsVISolution.variational | source |
| μ, arbitrary test density | source |
| υ, arbitrary test value of type TestFunction | source |
| IsVITestPair for μ and υ | source |
| IsVITestPair.density_continuous | source |
| IsVITestPair.density_periodic | source |
| IsVITestPair.density_nonneg | source |
| IsVITestPair.density_initial | source |
| IsVITestPair.value_terminal | source |
| 0 ≤ t for test density sign | source |
| t ≤ T for test density sign | source |
| a.e. strong measurability of viIntegrand | source |
| integrability of its negative part | source |
| integrability of viIntegrand as guard of the finite inequality | source |
| nonnegative full VI expression in the finite case | source |
| Membership witness Du | source |
| Membership witness ν | source |
| Membership witness u0 | source |
| Membership witness uEnd | source |
| Membership solution predicate on each side | source |
| Membership SolutionRegularity | source |
| Membership HJUpperIntegrability | source |
| φ, arbitrary test | source |
| TestFunction.toFun | source |
| TestFunction.contDiff, C¹ | source |
| TestFunction.periodic, spatially | source |
| k, arbitrary integer translation | standing |
| t, time | standing |
| x, spatial coordinate | standing |
| u, value | source |
| u0, initial trace | source |
| uEnd, terminal trace | source |
| IsBVCylinder.function_integrable | source |
| IsBVCylinder.gradient_integrable for each i | source |
| IsBVCylinder.weak_gradient against every φ in coordinate i | source |
| IsBVCylinder.timeDeriv_carried | source |
| IsBVCylinder.initialTrace_integrable | source |
| IsBVCylinder.terminalTrace_integrable | source |
| IsBVCylinder.green including both endpoints | source |
| i, spatial index | standing |
| A, arbitrary set tested for measure identities | standing |
| A measurable | standing |
| A disjoint from Q for the support test | standing |
| IsMFGSolution.density_integrable | source |
| IsMFGSolution.density_nonneg | source |
| IsMFGSolution.value_bv | source |
| IsMFGSolution.flux_integrable, each i | source |
| IsMFGSolution.energy_integrable, combined integrand | source |
| IsMFGSolution.hj_singular_nonneg | source |
| IsMFGSolution.hj_le | source |
| IsMFGSolution.hj_eq where m > 0 | source |
| IsMFGSolution.transport | source |
| IsMFGSolution.terminal_le | source |
| IsMFGSolution.energy_ineq | source |
| φ(T,x) = 0 for all x in transport | source |

Verdict: PASS

**Source and scope.** The line preceding Definition 1.7 (arXiv source line 377)
invokes Theorem 1.6. Lines 379–386 explicitly identify the two solution
descriptions under (1.7)–(1.11). This is the cited result. The note states d ≥ 1
and explains that the underlying VI-to-MFG result assumes it. It disclaims
dimension zero if included in ℕ and the greater generality of Lemma 2.2 alone.
There is no strict monotonicity, no Assumption 3 despite the assumed (1.11),
and no positivity gap for the initial datum.

**Note and Lean.** I checked both targets in
`examples/GomesUcer2026/lean/Papers/GomesUcer2026/Supplementary.lean:64–95`
against the Supplementary challenge at lines 529–553. The underlying definitions
match `Spec/Definitions.lean`. Both appear as passing in the current export.
The first iff preserves the entire tuple. The second unfolds `ValueClassU` through
`IsRegularMFGPair`, quantifying the same four witnesses with all five bounds on
each side. Witnesses may depend on the fixed data, m and u. Green’s identity
and the spatial weak derivative identity force the same measure, gradient and
traces up to the appropriate null sets for T > 0. No new constant is asserted.
A density outside nonnegative L^β makes both membership descriptions false.
In the first iff positivity is supplied on either solution side.

**Bounds.** A negative time derivative part in L^β′ forces nonnegative singular
part and controls the negative part of the density. The positive part in (1.11)
has the same singular sign requirement and uses H at zero density. The shifted
energy has a single K for every s and y. Fractional parts implement torus
translation, which preserves null sets for each fixed shift. The open integration
interval never evaluates m at a temporal endpoint, and at s = T it is empty.
Equivalence of the two vector norms changes the permissible K by a dimension
factor. Coordinate Lᵖ conditions suffice for finite d.

A periodic lift can be extended by zero at unused times. From joint Lebesgue
measurability take a countable dense family of measurable sections by Fubini, then
use continuity at a.e. z to recover every section, including at r = 0. Conversely
approximation by a countable dense grid gives joint measurability on the completion.
The dot functional is the actual derivative by hypothesis. Spatial coordinates
are finite in number. Equivalent vector norms give the same integrability, and
the normalized power bounds allow enlargement of C.

**Both implications.** Theorem 1.6 applies to any qualifying VI tuple. In the
other direction pair monotonicity at (Du,m) and (Dυ,μ) with the HJ signs and
equality on positive density. Integrate and use transport with υ−u_T, which
vanishes at T. Inequality (1.5) supplies the initial trace term. Adding the
nonnegative singular contribution and terminal defect gives (1.6). This uses
the signs +∫μ dν, −∫μυₜ, −∫m₀(υ(0)−u0), +∫μ(T)(u_T−uEnd). Substitution under
the four existential binders gives the second iff. Neither conclusion weakens
the claimed equivalence.

**Tests and total operations.** Continuous tests extend by clamping time. C¹
tests extend across an endpoint by a linear combination of reflections, for
example 3v(−t)−2v(−2t) near zero, with a cutoff farther away. This preserves
periodicity, values and first derivatives. Thus ambient tests lose no source
tests. Transport uses only terminal-zero tests, with no compact-support shortcut.
The signed integral includes both finite Jordan parts on the open cylinder.
Continuous tests are bounded there, traces are integrable, and all classical
derivatives have C¹ inputs. The energy integrand in (1.5) splits into the
integrable combined energy plus flux dotted with the bounded terminal gradient.
The HJ composite is integrable by equality on m > 0 and the lower bound −CV
and upper bound by the time density on vacuum.

For the first VI term, measurability and integrability of its negative part
exclude undefined differences and −∞. The real inequality is required precisely
in the finite case. Divergence can then mean only +∞ as in Remark 1.4.
Each shifted integral has its own integrability proof. The potential integral
is finite by L^β′, with β−1 > 0. No duality identification at infinity or
compactness from a mere L¹ bound is used.

**Nonvacuity.** Let T = d = 1, H = p²/2 − r, DₚH = p, C = α = β = 2,
V = 1 and R(r) = 1+r on nonnegative r. Monotonicity gives the sum of the
squared density difference and half the sum of densities times the squared
momentum difference. The deviation in 5 is r. All-zero solution and boundary
data satisfy every condition with K = 0. In (1.6) the time terms cancel,
leaving the integral of μ² + μ|Dυ|²/2. Tests exist, including μ = υ = 0.

## Mechanical checks

`mfg.py coherence` emitted no statement-specific warning. No argument-free local Prop
appears as a hidden assumption. Coherence reports a mismatch for this note’s generated
book entry and a stale ledger. I assessed the Statement and the current export.
