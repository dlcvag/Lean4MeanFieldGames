# GU-Distributional-HJ-Equivalence — fidelity audit

## Premises from the source

I checked literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex against
the PDF in that arXiv directory. Problem 1 uses any spatial dimension d in ℕ,
Q = (0,T) × 𝕋ᵈ, finite T > 0, Lebesgue measure and periodic space. H is Lebesgue
measurable, with H and its p-gradient jointly continuous in Euclidean p and r ≥ 0
at almost every space-time point.

Definition 1.1(2), (1.3), and §2.1 use a nonnegative L¹ density m and a BV value
u with absolutely continuous spatial derivative Du in L¹. Write duₜ = a dz + σ with
a in L¹ and σ singular. For h = H(z,Du,m) acting as a function distribution, test
−duₜ + h dz ≤ 0 against every nonnegative smooth test compactly supported inside Q.
The paper identifies this with a ≥ h a.e. and σ ≥ 0. Equality a = h a.e. on m > 0
is a separate requirement.

In particular every MFG solution must satisfy the distributional inequality.
Problem 1 allows every continuous nonnegative initial density and C¹ terminal cost.
The distributional comparison itself uses neither data nor transport.

For the growth application fix α, β > 1. Assumption 2 gives C > 0 and V in L^β′, V ≥ 1 a.e., ∫V^β′ ≤ C.
For almost every z, every vector p and every r ≥ 0, H(z,0,r) ≤
CV − r^(β−1)/C, H ≥ |p|^α/C − C(r^(β−1)+V) and |DₚH| ≤ C times the sum of
|p|^(α−1), r^((β−1)(α−1)/α) and V^((α−1)/α). Constants can increase uniformly.
The remaining MFG clauses are integrable flux and combined energy (1.2),
transport (1.4) for all terminal-zero C¹ tests, the terminal trace inequality
and the additional energy inequality (1.5).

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
| hT, T > 0 in the iff | standing |
| hu, IsBVCylinder | source |
| hH, composite in L¹ globally | ruled (plan.md section 7, explicitly restricted equivalence) |
| HJDistributional.integrable, global L¹ of the composite | ruled (plan.md section 7, stated restriction to integrable H) |
| HJDistributional.le, integral inequality | source |
| φ ≥ 0 everywhere | source |
| a, lower support cutoff | source |
| b, upper support cutoff | source |
| a > 0 | source |
| b < T | source |
| φ(t,x) ≠ 0 implies a ≤ t ≤ b | source |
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
| hpow, basic growth data | source |
| hsol, MFG solution | source |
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

**Source and scope.** The quoted sentence occurs at arXiv source lines 259–262.
Part 1 explicitly restricts the printed equivalence to a globally integrable
composite. Its extension to arbitrary H and m is legitimate because only this
one L¹ function enters the measure comparison. Part 2 verifies the restriction
for the solution class under Assumption 2. It supplies the integrability
justification for the printed equivalence there. The paper does not state a
separate global integrability theorem. The note identifies which part is proved
from growth and cites the existing integrability finding.

**Note and Lean.** Both signatures in
`examples/GomesUcer2026/lean/Papers/GomesUcer2026/Supplementary.lean:34–59`
match their namesakes at lines 507–524 of the Supplementary challenge. The
common definitions in `Spec/Definitions.lean` and the added ones in
`Spec/Supplementary.lean` agree with the challenge. The current export records
both targets passing. Part 1 has no solution, growth or sign premise on m. Part 2
assumes neither monotonicity nor the higher integrability bounds. Its conclusion
includes integrability as a field. In both, all data, traces and derivative
witnesses are fixed. No new constant or replacement of ν is permitted.

**Independent check.** Push the finite measure ν−h dz carried by Q onto the open
torus cylinder. Nonnegativity on smooth positive tests is equivalent to positivity
of that measure by regularity and approximation of compactly supported continuous
functions. The half-open cube maps bijectively with measurable inverse, so this
detects even singular mass on a face. Its Lebesgue parts are (a−h) dz and σ.
Positivity is equivalent to positivity of both, by mutual singularity. Ambient
volume in the Radon–Nikodym derivative causes no change since ν vanishes off Q.
Green’s identity defines the two traces with opposite endpoint signs. Without
the carried condition a negative boundary atom would escape the tests.

For the second assertion the composite is measurable by continuity and measurable
sections with m ≥ 0 a.e. On m > 0 use h = a. On vacuum use −CV ≤ h ≤ a. Thus
|h| ≤ |a| + CV a.e., in L¹ by finiteness of the cylinder, β > 1 and V in L^β′.
The other fields give exactly the two signs used in the reverse direction.
This proves the claimed solution-level interpretation without assuming it.

A periodic lift can be extended by zero at unused times. From joint Lebesgue
measurability take a countable dense family of measurable sections by Fubini, then
use continuity at a.e. z to recover every section, including at r = 0. Conversely
approximation by a countable dense grid gives joint measurability on the completion.
The dot functional is the actual derivative by hypothesis. Spatial coordinates
are finite in number. Equivalent vector norms give the same integrability, and
the normalized power bounds allow enlargement of C.

The support witness controls actual nonzero points. Its closed strip lies strictly
inside the time interval and contains the closure of that set on the torus. Conversely
a compactly supported test has such cutoffs. The zero test does too for T > 0.
Periodic extension and zero extension in time preserve nonnegativity. Convolution
with a positive smooth approximate identity gives uniform approximation with support
inside a slightly larger interior strip. This proves that C¹ and smooth tests give
the same order here. Compact support relative to a restricted volume alone would
not suffice.

The test is bounded, by periodicity and compactness of the strip modulo the lattice.
Thus the L¹ product and both integrals against the finite Jordan parts converge.
There is no derivative fallback, division, infinite-dimensional duality or L¹
compactness step.

**Boundary and vacuity checks.** Take d = T = 1, H = p²/2 − r, DₚH = p,
C = α = β = 2, V = 1 and all solution and boundary data zero. Both targets apply.
With H = 1 and the same zero BV data both sides of the first iff are false.
Without growth, −1/t on the unit cylinder shows why global integrability matters.
The BV and solution integrals use L¹ fields, bounded C¹ tests and bounded initial
and terminal data. For energy, expand only into the combined integrable energy
and the integrable flux paired with Du_T. The positive denominator β−1 and
`V_memLp` protect the normalization integral. No weak substitute for the iff occurs.

## Mechanical checks

`mfg.py coherence` emitted no statement-specific warning. No argument-free local Prop
appears as a hidden assumption. Coherence reports a mismatch for this note’s generated
book entry and a stale ledger. I assessed the Statement and the current export.
