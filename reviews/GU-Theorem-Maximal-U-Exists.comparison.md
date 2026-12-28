# Fidelity comparison: Maximal MFG solutions

Auditor: codex (OpenAI), 4 December 2026. No other panel comparison was read.

## Source premises reconstructed before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`
(read in the main checkout, since this worktree has no literature directory),
SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`.
I first read the local main.tex and checked its diff against the pinned arXiv
file: the relevant mathematical statements, assumptions and equations agree.
Problem 1, section 1, fixes a finite horizon T > 0, d-dimensional unit flat
torus, Q = (0,T) × T^d, a Lebesgue-measurable real Hamiltonian on
Q × R^d × [0,infinity), and its actual p-gradient. For almost every (t,x),
H and D_pH are jointly continuous in (p,m), including m=0. The prescribed
m_0 is continuous and nonnegative; u_T is C^1. There is no probability-mass
normalization or strict positivity assumption in this base setting.
The time and space null set is outside the quantifier over all (p,m).
Periodic coordinate representatives and Lebesgue measure represent the torus.
Section 2.1 uses interior BV traces, absolutely continuous spatial derivative
Du in L^1, and the Lebesgue/Jordan decomposition of the time derivative.
No arbitrary pointwise boundary values substitute for traces.

Theorem 1.8 (maximal-u-exists): under Assumptions 1,2,5, (I) for every
nonnegative m in L^beta with U(m) nonempty, if Assumptions 3 and 4 hold,
there is u* in U(m) dominating every member of S(m) a.e. Moreover for
every u in S(m), u belongs to U(m) iff it equals u* on {m>0} and its
initial trace equals that of u* on {m_0>0}. (II) independently of the
extra assumptions in (I), if 1+ and 6 hold, any two densities with
nonempty U classes agree a.e. No density-existence claim is made here.

For the four theorem statements, alpha,beta > 1 are finite real exponents;
beta-prime = beta/(beta-1). Assumption 1 is the monotonicity inequality for
almost every z and all pairs (p_i,m_i), m_i >= 0. Assumption 1+ makes it strict
when m_1 != m_2. Assumption 2 existentially supplies C > 0 and V in
L^(beta-prime), V >= 1 a.e., with integral V^(beta-prime) <= C, and, uniformly
in all p,m >= 0 a.e. in z, the upper bound at p=0, the D_pH growth bound,
and the coercive lower bound printed in (assH.upper.simple),
(assH.DpH.upper.simple), and (assH.lower.simple). Constants can be increased.
Assumption 3 bounds H(z,p,m)-H(z,p,0) with momentum exponent
alpha*(beta-1)/beta. Assumption 4 bounds H(z,p,0)-H(z',p,0) for iterated a.e.
z,z' and every p. Assumption 5 existentially supplies nondecreasing R >= 1
on nonnegative densities and bounds H(z,p,m)-H(z',p,0) by
C R(m) (|p|^alpha+V(z)+V(z'))^(1-1/C). Assumption 6 is the triple-deviation
bound with iterated a.e. z,zbar,ztilde, then all p,m. Assumption 7A is an
essential upper bound on H(z,0,0); 7B is m_0(x)>0 for every torus point.

Definition 1.3 tests against every continuous nonnegative mu with initial
trace m_0 and every C^1 v with terminal trace u_T. Its first integral is
extended, allowing +infinity but not -infinity; the other terms are finite.
Definition 1.1 requires m in L^1 nonnegative, u in BV, Du and mD_pH in L^1,
m(u_t^ac-D_pH·Du) in L^1, the distributional HJ inequality and equality on
{m>0}, the transport identity for every C^1 terminal-zero test, terminal
trace <= u_T, and the printed energy inequality. Distributional HJ implicitly
requires local integrability of H. The further bounds are m in L^beta,
Du in L^alpha, the negative time derivative in L^(beta-prime) (hence no
negative singular part), and one finite bound uniform over all shifts
s in [0,T] and y in the torus for integral from s to T of
m(t-s,x-y)|Du(t,x)|^alpha. The extra HJ bound is the positive part of
-u_t+H(z,Du,0) in L^(beta-prime). U(m) consists of MFG solutions with these
bounds; S(m) instead imposes the distributional HJ and terminal inequalities.

This section was written to disk before inspecting the notes or Lean.

## Source against note; interpretation of the setting

The bibliography key `gomesExistenceStructureFirstOrder2026` is the Gomes–Üçer
paper arXiv:2606.28378 in `bibliography/mfgv10_nn.bib`. The pinned source hash
was recomputed and matches. The notes quote the local snapshot's line numbers;
the arXiv file has a two-line offset here, not a different mathematical result.
The source labels identify the passages unambiguously.

The change to measurable sections is faithful. Here is an independent check,
including the boundary m=0. On the separable parameter space R^d × [0,infinity),
choose a countable dense set, measurable versions of the sections there, and
intersect their conull agreement sets with the set of continuity of H.
Continuous extension from that dense set gives a jointly measurable version
agreeing with H at **every parameter on one conull set of space-time points**.
Conversely, from completed product measurability, Fubini gives measurable
sections for almost every parameter. That parameter set is dense in the
half-space, because its restricted Lebesgue measure gives positive mass to
every relative neighborhood, including those at m=0. Choose a countable dense
subset of those parameters. Continuity and limits give measurability of every
other section. Thus neither direction needs Borel measurability of the original
H, or permits a parameter-dependent exceptional set when substituting Du,m.
The two bridge statements in `BridgeMeasurable.lean` have precisely these
conclusions. This is also the change recorded in `docs/SPEC_CHANGES.md`,
30 November 2026; it is not merely the previously accepted Borel restriction.

For a concrete distinguishing test take d=T=1 and
H(t,x,p,m)=p²-m+1_N(t), D_pH=2p, where N is a non-Borel subset of a null Cantor
set inside (0,1). This is admitted by `aemeasurable_H`, is continuous in (p,m)
with the actual derivative, and is not jointly Borel as a pointwise function.
Its null perturbation does not affect any a.e. bound. Values outside Q and at
negative densities are immaterial. Every source datum admits an extension
with the required global spatial periodicity: lift from the torus on Q and
set H=0 outside the time interval, for example. No time continuity across
its endpoints is required. Thus global periodicity is a convention of the
coordinate representation, not exclusion of a source datum; the note's
'slightly stronger' wording concerns arbitrary off-domain extensions only.

The source's 'its p-gradient' requires an actual derivative, including m=0.
Even if initially read only at m>0, joint continuity of H and D_pH to m=0
recovers that derivative there by the line-segment fundamental theorem of
calculus and locally uniform convergence. Keeping DpH as a separately named
function with a `HasFDerivAt` constraint is therefore sound. The finite
intersection of the three conull regularity fields supplies a common conull
set. Continuous m_0 and C^1 u_T on the torus are exactly their periodic lifts.
No normalization of the mass, positive lower bound on m_0, convexity, or
solution-existence assumption is smuggled into `ProblemSetting`.

## Representation checks and proof sketches

The cube [0,1)^d with restricted volume is a fundamental domain of the unit
torus, not a spatial boundary-value problem. Integer shifts encode the quotient.
The coordinate dot product remains the Euclidean pairing even though `Point`
has the sup norm. For d>=1, ||p||_infinity <= |p|_2 <= sqrt(d)||p||_infinity.
Consequently L^p membership and finite uniform shifted-energy bounds are
unchanged. Growth and deviation constants can be increased by finite factors
depending on d and the fixed exponents. If a deviation exponent 1-1/C also
changes, enlarge C to at least its old value and 1: its base is at least 2
(or 3 for the triple bound), so the exponent increase preserves the bound.
A3/A4 have nonnegative momentum exponents. The prescribed C is not claimed
to be the identical numeric Euclidean constant; the paper explicitly permits
increasing constants. This is an equivalent finite-dimensional coordinate
model, not an abstract-space generalization under plan section 14.

The measurable-section criterion is invariant under changes on a common null
set in space-time. H and DpH are pointwise data with a.e. parameter regularity,
not arbitrary equivalence classes on the *whole product*: modifying a single
parameter slice without maintaining continuity could destroy the setting and
is not an admissible representative change. No such change is used here.

## Definitions, integrals, and known traps in the theorem closure

I unfolded the definitions in `Spec/Definitions.lean`, not just their names.
Every bundled field used below is listed in the binder table. The following
checks are on their use under this theorem's positive horizon and growth data.

* **BV and traces:** the L^1 function, finite time measure and componentwise
  L^1 spatial gradient, tied together by weak spatial identities and Green's
  formula, characterize BV with absolutely continuous spatial derivative on
  the torus. Interior compactly supported time tests identify the time measure;
  independently chosen endpoint tests then identify the two traces. Periodic
  spatial tests detect and exclude an unaccounted jump across the seam. There
  is no arbitrary choice of gradient or trace. `timeDeriv_carried` excludes
  endpoint atoms and any signed measure off Q; applying it to all measurable
  subsets also excludes cancellation hidden in the total mass. The Jordan
  parts are consequently carried by Q. T>0 excludes the zero-horizon trace
  degeneracy. For S or U membership, traces exist, so `InitialTracesAgree`
  cannot be made vacuous by choosing a function without a trace.
* **Test functions:** the globally C^1 periodic tests restrict to the source's
  C^1 closed-cylinder tests without loss. A C^1 function on the closed interval
  times the torus has a C^1 extension past either time endpoint, by reflection
  with coefficients matching value and first derivative and a cutoff. A
  continuous density test extends by clamping time. This preserves endpoint
  data; positivity is imposed only on [0,T]. Thus no smooth approximation
  hypothesis or compact-support restriction replaces the original test class.
* **Signed and Bochner integrals:** continuous periodic tests are bounded on
  the closed finite cylinder. Integrating them against a finite time measure,
  or multiplying L^1 data and traces by them and their bounded derivatives,
  gives honest finite integrals. The MFG energy integrand is handled as
  m(u_t^ac-DpH·Du) plus mDpH·Du_T, not by falsely asserting that each term of
  the first expression is individually integrable. C^1 u_T gives bounded Du_T.
  The transport integrals use integrable m and flux. In the VI predicate the
  first integrand is a.e. strongly measurable with integrable negative part;
  the implication is tested when it is integrable. Otherwise its extended
  integral is +infinity, exactly Remark 1.4, not a Bochner fallback zero.
* **Power and derivative junk:** hC>0 and beta>1 rule out division by zero;
  alpha>1 and beta>1 make every `ENNReal.ofReal` exponent the intended positive
  finite exponent. Nonnegative density, V>=1 and nonnegative norm bases avoid
  negative-base real-power problems. `HasFDerivAt` fixes the actual p-gradient,
  and all `fderiv` calls on u_T or test functions have C^1 hypotheses. Du is
  a weak derivative witnessed by integral identities, not `fderiv` of BV u.
* **Hamiltonian integrability:** the standalone pair of HJ conditions need
  not define a distribution for arbitrary H (the owner's 26 November ruling
  is recorded in `docs/audits/2026-11-26-gu-definition-objections.md`). It does
  here. FTC in p and the DpH bound, followed by Young's inequality, yield
  |H(z,p,r)| <= C1 (|p|^alpha+r^(beta-1)+V(z)) for r>=0, with a larger finite
  constant. A common measurable Carathéodory version supplies measurability
  after substitution. All terms on the right are in L^1 when Du is in L^alpha
  and m is in L^beta, on the finite cylinder. At r=0 the same argument applies.
  Thus the density-plus-singular-part inequalities really are equivalent to
  the source's distributional condition here. The known counterexample
  H=-1/|t-1/2| does not satisfy this theorem's power-growth hypothesis with
  V in L^(beta-prime). No weakening of these theorem conclusions results.
* **Regularity and shifts:** the negative part of the time measure has an
  L^(beta-prime) density iff the singular part is nonnegative and the negative
  part of its a.c. density is in that space. The same decomposition accounts
  for the HJ positive part. At each fixed shift, translation modulo the cube
  preserves spatial null sets, and t maps to t-s on (s,T), so shifted energies
  are invariant under a.e. changes of representatives. There is a single K
  for all s in [0,T] and all y, not a bound depending on the shift and not an
  essential supremum. Each integral is explicitly integrable. At s=T the
  domain is empty, correctly giving zero; at s=0 it is the unshifted bound.
  Neither m(t-s) outside Q nor point values on temporal boundaries enter.
* **Known traps:** no density theorem mistakes support on a restricted measure
  for compact support inside an open set. There is no assertion that the dual
  of L^infinity is L^1, and no weak subsequence extracted from mere L^1
  boundedness in the statement. Vector values are finite-dimensional real
  coordinates; componentwise integrability is equivalent to vector
  integrability. No endpoint alpha=1, beta=1 or infinity is silently removed:
  the source explicitly fixes finite real alpha,beta>1.

These explanations check bodies, carriers, representative independence,
characterization and absence of arbitrary choices for the auxiliary definitions
in the ranges in which this theorem uses them. Supplied derivative witnesses
and an RN density representative do not strengthen the theorem: the former
are uniquely determined in their respective a.e./measure senses, and the
latter is used only under integrals or a.e. predicates. Nothing is evaluated
at a `Classical.choose` fallback point in the statement.

## Nonvacuity and dependence of witnesses

A direct common model for the assumptions is d=1, T=1,
H(t,x,p,r)=p²-r, DpH=2p, m_0=1, u_T=0, alpha=beta=2,
V=1 and C=4. The monotonicity expression is
(m_1-m_2)²+(m_1+m_2)(p_1-p_2)², strictly positive if the densities differ.
The three power bounds hold, integral V²=1<=4, A3 is the bound on r, A4
and the triple difference in A6 vanish, and A5 holds with R(r)=1+max(r,0).
Both alternatives 7A and 7B hold. The classical pair m=1, u=1-t has Du=0,
nu=-Lebesgue on Q, u0=1 and uEnd=0. It solves HJ and transport with equality,
and both sides of the MFG energy inequality are -1. It has the required
regularity, including zero shifted energy and zero HJ defect. Monotonicity
and integration by parts then give the VI inequality for every admissible
test. Thus the existence and conversion hypotheses are inhabited, and U(1)
is nonempty for the maximality hypotheses. This is a mathematical witness,
not a claim to have compiled a new Lean example.

C,alpha,beta,V (and R when present) are fixed before the conclusion. Witnesses
may depend on the fixed problem and admissible growth data. A bound K may
also depend on the particular solution but is independent of s,y. The source
makes no sharper quantitative independence assertion for these theorems.
The separately quantified competitor cannot influence the maximal witness.

## Mechanical checks and their limits

A local text comparison, stripping comments and whitespace, found the entire
challenge definition block identical to `Spec/Definitions.lean`. All four
challenge theorem signatures are identical to their solution-side signatures
in `MainTheorems.lean`. The challenge imports Mathlib and carries the expected
`sorry` proofs; the solution module imports its independent Spec and proof
modules, not the challenge. The audited targets are the full headline
conclusions, not a helper lemma or a supplied proof of the conclusion.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` was attempted.
It stopped before producing warnings: sandbox PermissionError opening
`~/WorkLocal/lean4mfg/memory.lock`. I did not bypass that lock,
rebuild, or claim a successful coherence run. I inspected the warning rule
`disguised_theorems` in `tools/coherence.py` and the complete local statement
definition closure in the standalone challenge instead. All local Prop-valued
predicates in this closure have explicit mathematical parameters; no
argument-free Prop constant or hidden theorem assumption was found. In
particular `hset`, `hmon`, `hpow`, and the extra hypothesis bundles contain
the fields tabulated below, not a field assuming the desired result. No
mechanical warning was actually emitted to address; the export-based warning
check remains unexecuted. The verdict below is a source/statement fidelity
judgment, not a fresh kernel-check or full-project coherence certificate.

## Binder and hypothesis table

Names in the first column are qualified to identify every bundled field.
The common parameter rows d,T,H,DpH,m₀,uT are reused as parameters in the
listed definitions; α,β are the growth fields, not new independently chosen
exponents. The constructor `.mk` takes exactly the listed fields. Local
integration variables merely range over the indicated measure spaces.

| Binder or hypothesis | Classification | Meaning / source |
|---|---|---|
| d : ℕ | standing | Finite spatial dimension; positive in the theorem, by Fact. |
| T : ℝ | source | The prescribed horizon; positivity is hset.horizon_pos. |
| H | source | The Hamiltonian of Problem 1. |
| DpH | source | Its actual momentum gradient, constrained below. |
| m₀ | source | Prescribed continuous nonnegative initial density. |
| uT | source | Prescribed C¹ terminal cost. |
| [Fact (0 < d)] | standing | Positive-dimensional flat torus convention, explicit in the note. |
| ProblemSetting.horizon_pos | standing | T>0, the nonempty-time convention of Problem 1. |
| ProblemSetting.periodic_H | standing | Torus lift, for every p,m>=0; global-time extension convention justified above. |
| ProblemSetting.aemeasurable_H | source | Measurable sections on Q; equivalent reading justified above; SPEC_CHANGES 30 November 2026. |
| ProblemSetting.continuous_H_pm | source | Continuity on the closed density half-space for a.e. z. |
| ProblemSetting.hasFDerivAt_H_p | source | The derivative of H is the dot functional of DpH, including density zero. |
| ProblemSetting.continuous_DpH_pm | source | Joint parameter continuity of the actual gradient for a.e. z. |
| ProblemSetting.initial_continuous | source | Problem 1: m₀ continuous. |
| ProblemSetting.initial_periodic | standing | The torus convention for m₀. |
| ProblemSetting.initial_nonneg | source | Problem 1: m₀>=0 at every point. |
| ProblemSetting.terminal_contDiff | source | Problem 1: uT is C¹. |
| ProblemSetting.terminal_periodic | standing | The torus convention for uT. |
| ProblemSetting.periodic_H: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.periodic_H: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.periodic_H: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.aemeasurable_H: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.aemeasurable_H: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.aemeasurable_H: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.continuous_H_pm: a.e. z with respect to cylMeasure T d | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.hasFDerivAt_H_p: a.e. z with respect to cylMeasure T d | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.continuous_DpH_pm: a.e. z with respect to cylMeasure T d | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.hasFDerivAt_H_p: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.hasFDerivAt_H_p: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.hasFDerivAt_H_p: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.continuous_H_pm: pm : Point d × ℝ with pm.2 ≥ 0 | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.continuous_DpH_pm: pm : Point d × ℝ with pm.2 ≥ 0 | source | Quantified as in the source clause; no additional assumption. |
| ProblemSetting.initial_nonneg: x : Point d | source | Quantified as in the source clause; no additional assumption. |
| dotFunctional: q : Point d | typing | q is the gradient vector; w is the direction on which the linear functional acts. |
| dotFunctional: w : Point d | typing | q is the gradient vector; w is the direction on which the linear functional acts. |
| dotFunctional sum: i : Fin d | typing | Finite coordinate contraction. |
| Periodic.IsPeriodic / Cylinder.IsPeriodicInSpace: X : Type* | typing | Codomain of the periodic function, instantiated to ℝ here. |
| Periodic.IsPeriodic: f : Point d → X | typing | Function whose periodicity is asserted. |
| Cylinder.IsPeriodicInSpace: f : SpaceTime d → X | typing | Space-time function whose spatial periodicity is asserted. |
| Periodic.IsPeriodic: k : Fin d → ℤ | standing | Every integer spatial translation and spatial point. |
| Periodic.IsPeriodic: x : Point d | standing | Every integer spatial translation and spatial point. |
| Cylinder.IsPeriodicInSpace: k : Fin d → ℤ | standing | Every integer spatial translation and spatial point. |
| Cylinder.IsPeriodicInSpace: x : Point d | standing | Every integer spatial translation and spatial point. |
| Cylinder.IsPeriodicInSpace: t : ℝ | standing | All times for the chosen extension; only cylinder values matter. |
| hset | source | The setting of Problem 1, expanded above. |
| hmon | source | Assumption 1+ for strong_exists; Assumption 1 otherwise. |
| hpow | source | An arbitrary admissible witness of Assumption 2, all fields expanded below. |
| HypothesisMonotone.monotone | source | Assumption 1, a.e. z then all p₁,m₁,p₂,m₂. |
| HypothesisPowerGrowth.C | source | Positive growth constant; fixed witness of Assumption 2. |
| HypothesisPowerGrowth.α | source | Fixed momentum exponent. |
| HypothesisPowerGrowth.β | source | Fixed density exponent. |
| HypothesisPowerGrowth.V | source | The potential in Assumption 2. |
| HypothesisPowerGrowth.hC | source | C>0. |
| HypothesisPowerGrowth.hα | source | α>1. |
| HypothesisPowerGrowth.hβ | source | β>1. |
| HypothesisPowerGrowth.V_memLp | source | V in L^(β/(β-1)). |
| HypothesisPowerGrowth.V_ge_one | source | The source normalization V>=1 a.e. |
| HypothesisPowerGrowth.V_integral_le | source | The source normalization integral V^β-prime<=C. |
| HypothesisPowerGrowth.H_zero_momentum_upper | source | Assumption 2 first bound, every nonnegative density, a.e. z. |
| HypothesisPowerGrowth.DpH_upper | source | Assumption 2 second bound, all p,m>=0, correct mixed power. |
| HypothesisPowerGrowth.H_lower | source | Assumption 2 coercive lower bound; no assumed conclusion. |
| SolutionRegularity.density_memLp | source | m in L^β. |
| SolutionRegularity.gradient_memLp | source | Du in L^α, coordinatewise. |
| SolutionRegularity.timeDeriv_singular_nonneg | source | Negative time singular measure is absent. |
| SolutionRegularity.timeDeriv_negPart_memLp | source | Negative density of the time derivative in L^β-prime. |
| SolutionRegularity.shifted_energy_bounded | source | One finite bound over every shift, with convergent integrals. |
| HJUpperIntegrability.timeDeriv_singular_nonneg | source | Negative time singular measure is absent. |
| HJUpperIntegrability.posPart_memLp | source | Positive HJ defect in L^β-prime at density zero. |
| IsBVCylinder.function_integrable | standing | u in L¹(Q). |
| IsBVCylinder.gradient_integrable | standing | Every coordinate of Du is integrable. |
| IsBVCylinder.weak_gradient | standing | Distributional spatial derivative identity for every periodic C¹ test. |
| IsBVCylinder.timeDeriv_carried | standing | Time derivative is a measure on the open cylinder, extended by zero. |
| IsBVCylinder.initialTrace_integrable | standing | L¹ initial interior trace. |
| IsBVCylinder.terminalTrace_integrable | standing | L¹ terminal interior trace. |
| IsBVCylinder.green | standing | Green formula identifies the time measure and both traces. |
| TestFunction.toFun | source | The scalar test function. |
| TestFunction.contDiff | source | C¹ on the closed cylinder through a global extension. |
| TestFunction.periodic | standing | Spatial periodicity of the test. |
| IsMFGSolution.density_integrable | source | m in L¹. |
| IsMFGSolution.density_nonneg | source | Nonnegative density a.e. for solutions; for VITestPair, pointwise on [0,T]. |
| IsMFGSolution.value_bv | source | BV with actual derivative and trace witnesses; expanded here. |
| IsMFGSolution.flux_integrable | source | m DpH in L¹, coordinatewise. |
| IsMFGSolution.energy_integrable | source | The source combined energy integrand in L¹. |
| IsMFGSolution.hj_singular_nonneg | source | Nonnegative singular time derivative. |
| IsMFGSolution.hj_le | source | The a.e. HJ inequality; distributional meaning justified above. |
| IsMFGSolution.hj_eq | source | HJ equality on positive density. |
| IsMFGSolution.transport | source | Transport identity for every terminal-zero test. |
| IsMFGSolution.terminal_le | source | Terminal inequality for the interior trace. |
| IsMFGSolution.energy_ineq | source | Source singular/terminal complementarity inequality. |
| IsDensity.memLp | source | Density in L^β. |
| IsDensity.nonneg | source | Density is nonnegative a.e. |
| HypothesisNoDensityHighOrder.bound | source | Assumption 3: density deviation at fixed z,p. |
| HypothesisHighestOrderFree.R | source | Assumption 5 witness on nonnegative densities; negative arguments unused. |
| HypothesisHighestOrderFree.R_monotone | source | R nondecreasing on [0,infinity). |
| HypothesisHighestOrderFree.R_ge_one | source | Source normalization R>=1. |
| HypothesisHighestOrderFree.bound | source | Assumption 5: iterated a.e. z,z′ then every p,m>=0. |
| HypothesisNoTimeSpaceHighOrder.bound | source | Assumption 4: iterated a.e. z,z′ then every p. |
| HypothesisSemiStrictMonotone.toHypothesisMonotone | source | Inherited Assumption 1; its monotone field is separately expanded. |
| HypothesisSemiStrictMonotone.strict | source | Assumption 1+, strict only when the nonnegative densities differ. |
| HypothesisJointHighOrderFree.bound | source | Assumption 6: iterated a.e. z,zb,zt then every p,m>=0. |
| hhigh | source | Assumption 5, including its witness R. |
| class membership / IsRegularMFGPair existential witnesses: m : STField d | source | Quantified as in the source clause; no additional assumption. |
| class membership / IsRegularMFGPair existential witnesses: u : STField d | source | Quantified as in the source clause; no additional assumption. |
| class membership / IsRegularMFGPair existential witnesses: Du : STGradient d | standing | Actual weak derivative and interior trace witnesses of u, not free auxiliary assumptions. |
| class membership / IsRegularMFGPair existential witnesses: ν : SignedMeasure (SpaceTime d) | standing | Actual weak derivative and interior trace witnesses of u, not free auxiliary assumptions. |
| class membership / IsRegularMFGPair existential witnesses: u0 : Field d | standing | Actual weak derivative and interior trace witnesses of u, not free auxiliary assumptions. |
| class membership / IsRegularMFGPair existential witnesses: uEnd : Field d | standing | Actual weak derivative and interior trace witnesses of u, not free auxiliary assumptions. |
| part I: Assumption 3 | source | Only a hypothesis of part I. |
| part I: Assumption 4 | source | Only a hypothesis of part I. |
| part I: ∀ m | source | The fixed density. |
| part I: IsDensity T β m | source | Nonnegative L^β density. |
| part I: ValueClassU … m nonempty | source | Some value function for that density exists. |
| part I: ∃ ustar | source | Chosen before any competitor. |
| part I: ustar ∈ ValueClassU … m | source | It is itself a regular MFG value function. |
| part I domination: ∀ u | source | Arbitrary competitor. |
| part I domination: u ∈ SubsolutionClassS … m | source | Any admissible subsolution, not only an MFG solution. |
| part I characterization: ∀ u | source | Unrestricted value function; S membership is part of the right side. |
| part II: HypothesisSemiStrictMonotone | source | Additional Assumption 1+. |
| part II: HypothesisJointHighOrderFree | source | Additional Assumption 6. |
| part II: ∀ m₁ | source | First candidate density. |
| part II: ∀ m₂ | source | Second candidate density. |
| part II: IsDensity T β m₁ | source | First candidate in L^β, nonnegative. |
| part II: IsDensity T β m₂ | source | Second candidate in L^β, nonnegative. |
| part II: ValueClassU … m₁ nonempty | source | First candidate has a value function. |
| part II: ValueClassU … m₂ nonempty | source | Second candidate has a value function. |
| HypothesisMonotone.monotone: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisMonotone.monotone: p₁ : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisMonotone.monotone: m₁ : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisMonotone.monotone: p₂ : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisMonotone.monotone: m₂ : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisMonotone.monotone: 0 ≤ m₁ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisMonotone.monotone: 0 ≤ m₂ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: p₁ : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: m₁ : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: p₂ : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: m₂ : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: 0 ≤ m₁ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: 0 ≤ m₂ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisSemiStrictMonotone.strict: m₁ ≠ m₂ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.V_ge_one: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.H_zero_momentum_upper: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.H_zero_momentum_upper: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.H_zero_momentum_upper: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.DpH_upper: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.DpH_upper: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.DpH_upper: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.DpH_upper: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.H_lower: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.H_lower: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.H_lower: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisPowerGrowth.H_lower: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| HypothesisNoDensityHighOrder.bound: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisNoDensityHighOrder.bound: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisNoDensityHighOrder.bound: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisNoDensityHighOrder.bound: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| HypothesisNoTimeSpaceHighOrder.bound: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisNoTimeSpaceHighOrder.bound: a.e. z′ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisNoTimeSpaceHighOrder.bound: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.bound: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.bound: a.e. z′ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.bound: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.bound: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.bound: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| HypothesisJointHighOrderFree.bound: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| HypothesisJointHighOrderFree.bound: a.e. zb | source | Quantified as in the source clause; no additional assumption. |
| HypothesisJointHighOrderFree.bound: a.e. zt | source | Quantified as in the source clause; no additional assumption. |
| HypothesisJointHighOrderFree.bound: p : Point d | source | Quantified as in the source clause; no additional assumption. |
| HypothesisJointHighOrderFree.bound: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisJointHighOrderFree.bound: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.R_monotone: r₁ : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.R_monotone: r₂ : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.R_monotone: 0 ≤ r₁ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.R_monotone: 0 ≤ r₂ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.R_monotone: r₁ ≤ r₂ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.R_ge_one: m : ℝ | source | Quantified as in the source clause; no additional assumption. |
| HypothesisHighestOrderFree.R_ge_one: 0 ≤ m | source | Quantified as in the source clause; no additional assumption. |
| IsBVCylinder.gradient_integrable: i : Fin d | standing | Finite-dimensional L¹ gradient, coordinatewise. |
| IsBVCylinder.weak_gradient: φ : TestFunction d | standing | All periodic C¹ tests and all spatial directions. |
| IsBVCylinder.weak_gradient: i : Fin d | standing | All periodic C¹ tests and all spatial directions. |
| IsBVCylinder.timeDeriv_carried: A : Set (SpaceTime d) | standing | Measure on Q extended by zero. |
| IsBVCylinder.timeDeriv_carried: MeasurableSet A | standing | Measure on Q extended by zero. |
| IsBVCylinder.timeDeriv_carried: Disjoint A (cylinder T d) | standing | Measure on Q extended by zero. |
| IsBVCylinder.green: φ : TestFunction d | standing | All C¹ tests, including independent endpoint values. |
| SolutionRegularity.gradient_memLp: i : Fin d | source | Quantified as in the source clause; no additional assumption. |
| SolutionRegularity.shifted_energy_bounded: ∃ K : ℝ | source | Quantified as in the source clause; no additional assumption. |
| SolutionRegularity.shifted_energy_bounded: ∀ s : ℝ | source | Quantified as in the source clause; no additional assumption. |
| SolutionRegularity.shifted_energy_bounded: s ∈ [0,T] | source | Quantified as in the source clause; no additional assumption. |
| SolutionRegularity.shifted_energy_bounded: ∀ y : Point d | source | Quantified as in the source clause; no additional assumption. |
| shiftedEnergy: α : ℝ | typing | Arguments of the explicitly displayed shifted-energy integrand, with the bounds above. |
| shiftedEnergy: m : STField d | typing | Arguments of the explicitly displayed shifted-energy integrand, with the bounds above. |
| shiftedEnergy: Du : STGradient d | typing | Arguments of the explicitly displayed shifted-energy integrand, with the bounds above. |
| shiftedEnergy: s : ℝ | typing | Arguments of the explicitly displayed shifted-energy integrand, with the bounds above. |
| shiftedEnergy: y : Point d | typing | Arguments of the explicitly displayed shifted-energy integrand, with the bounds above. |
| shiftedEnergy: z : SpaceTime d | typing | Arguments of the explicitly displayed shifted-energy integrand, with the bounds above. |
| SingularPartNonneg: ν : SignedMeasure (SpaceTime d) | standing | The singular time part is a nonnegative measure. |
| SingularPartNonneg: A : Set (SpaceTime d) | standing | The singular time part is a nonnegative measure. |
| SingularPartNonneg: MeasurableSet A | standing | The singular time part is a nonnegative measure. |
| TestFunction.timeDeriv / spaceGradient: φ : TestFunction d | typing | Evaluation of the classical derivatives of the given C¹ test. |
| TestFunction.timeDeriv / spaceGradient: z : SpaceTime d | typing | Evaluation of the classical derivatives of the given C¹ test. |
| TestFunction.spaceGradient: i : Fin d | typing | Coordinate of the spatial derivative. |
| integralSigned: ν : SignedMeasure (SpaceTime d) | typing | The Jordan-integral representation; finiteness is justified above. |
| integralSigned: f : STField d | typing | The Jordan-integral representation; finiteness is justified above. |
| timeDerivAC: ν : SignedMeasure (SpaceTime d) | standing | Radon–Nikodym density of the time measure with respect to volume. |
| betaConj: β : ℝ | typing | β/(β-1); applied only with hβ>1. |
| IsMFGSolution.flux_integrable: i : Fin d | source | Quantified as in the source clause; no additional assumption. |
| IsMFGSolution.transport: φ : TestFunction d | source | Quantified as in the source clause; no additional assumption. |
| IsMFGSolution.transport: ∀ x, φ (T,x)=0 | source | Quantified as in the source clause; no additional assumption. |
| IsMFGSolution.transport: x in the terminal-zero condition | source | Quantified as in the source clause; no additional assumption. |
| IsMFGSolution.hj_eq: a.e. z | source | Quantified as in the source clause; no additional assumption. |
| IsMFGSolution.hj_eq: 0 < m z | source | Quantified as in the source clause; no additional assumption. |
| classicalGradient: f : Field d | typing | Applied to the prescribed C¹ terminal cost. |
| classicalGradient: x : Point d | typing | Applied to the prescribed C¹ terminal cost. |
| classicalGradient: i : Fin d | typing | Applied to the prescribed C¹ terminal cost. |
| IsRegularMFGPair / U membership: IsMFGSolution with the displayed witnesses | source | Quantified as in the source clause; no additional assumption. |
| IsRegularMFGPair / U membership: SolutionRegularity with the same witnesses | source | Quantified as in the source clause; no additional assumption. |
| IsRegularMFGPair / U membership: HJUpperIntegrability with the same witnesses | source | Quantified as in the source clause; no additional assumption. |
| InitialTracesAgree: T | typing | The same horizon, initial density, and two value functions. |
| InitialTracesAgree: m₀ | typing | The same horizon, initial density, and two value functions. |
| InitialTracesAgree: u | typing | The same horizon, initial density, and two value functions. |
| InitialTracesAgree: w | typing | The same horizon, initial density, and two value functions. |
| InitialTracesAgree: ∀ u0 : Field d | source | Quantified as in the source clause; no additional assumption. |
| InitialTracesAgree: ∀ w0 : Field d | source | Quantified as in the source clause; no additional assumption. |
| InitialTracesAgree: IsInitialTrace T u u0 | source | Quantified as in the source clause; no additional assumption. |
| InitialTracesAgree: IsInitialTrace T w w0 | source | Quantified as in the source clause; no additional assumption. |
| InitialTracesAgree: a.e. x with respect to cubeMeasure d | source | Quantified as in the source clause; no additional assumption. |
| InitialTracesAgree: 0 < m₀ x | source | Quantified as in the source clause; no additional assumption. |
| IsInitialTrace: T | typing | Parameters whose trace relation is being tested. |
| IsInitialTrace: u | typing | Parameters whose trace relation is being tested. |
| IsInitialTrace: u0 | typing | Parameters whose trace relation is being tested. |
| IsInitialTrace: ∃ Du | standing | Existence of genuine derivative data with the specified initial trace. |
| IsInitialTrace: ∃ ν | standing | Existence of genuine derivative data with the specified initial trace. |
| IsInitialTrace: ∃ uEnd | standing | Existence of genuine derivative data with the specified initial trace. |
| IsInitialTrace: IsBVCylinder T u Du ν u0 uEnd | standing | Existence of genuine derivative data with the specified initial trace. |
| SubsolutionClassS membership: ∃ Du | standing | Derivative and trace witnesses, as for the value class. |
| SubsolutionClassS membership: ∃ ν | standing | Derivative and trace witnesses, as for the value class. |
| SubsolutionClassS membership: ∃ u0 | standing | Derivative and trace witnesses, as for the value class. |
| SubsolutionClassS membership: ∃ uEnd | standing | Derivative and trace witnesses, as for the value class. |
| SubsolutionClassS membership: IsBVCylinder | source | Quantified as in the source clause; no additional assumption. |
| SubsolutionClassS membership: SolutionRegularity | source | Quantified as in the source clause; no additional assumption. |
| SubsolutionClassS membership: HJUpperIntegrability | source | Quantified as in the source clause; no additional assumption. |
| SubsolutionClassS membership: SingularPartNonneg | source | Quantified as in the source clause; no additional assumption. |
| SubsolutionClassS membership: a.e. HJ inequality | source | Quantified as in the source clause; no additional assumption. |
| SubsolutionClassS membership: a.e. terminal trace inequality | source | Quantified as in the source clause; no additional assumption. |
| remaining a.e. inequality, membership and integral clauses: z : SpaceTime d: z | source | Bound or integrand evaluated with restricted cylinder Lebesgue measure, as explicitly printed in each field. |
| remaining boundary integral / inequality clauses: x : Point d | source | Boundary evaluation with cubeMeasure, not pointwise values of BV u. |

## Specific source–note–Lean comparison

Source Theorem 1.8, label `maximal-u-exists`, is a conjunction of two conditional
assertions under A1,A2,A5 and Problem 1. The note and Lean preserve that
structure. Part I alone assumes A3 and A4, then universally quantifies the
nonnegative L^β density and assumes its U class nonempty. Part II alone adds
A1+ and A6 and compares two densities whose U classes are nonempty. In
particular A3/A4 are not accidentally required for density uniqueness, and
no existence of a density is asserted from these structural hypotheses alone.

In part I, `ustar` belongs to U(m) and dominates **all of S(m)**, not merely
other MFG solutions. The second clause is an iff for every u, with membership
in S(m), a.e. equality on {m>0}, and initial trace equality on {m₀>0} on its
right-hand side. Although the paper phrases this for u in S(m), the unrestricted
iff is equivalent because U(m) is a subset of S(m): unfold the MFG predicate
and discard transport, complementarity and equality requirements. Conversely
the additional right-hand conditions are exactly the source characterization.
U is defined through MFG solutions; under the common hypotheses its VI
characterization follows from Theorem 1.6 and lemma `strong.is.weak`, with the
same five bounds. No characterization is silently dropped.

Uniqueness of the maximal value needs no extra conjunct. If u* and v* both
have the asserted properties, they lie in U(m), hence S(m), so each dominates
the other a.e.; their values coincide a.e. Their initial traces also coincide
by uniqueness of traces. This is uniqueness in BV, not pointwise uniqueness
of arbitrary functions outside Q. `InitialTracesAgree` quantifies all genuine
traces; membership supplies such traces, and T>0 ensures they are unique.
The universal trace clause cannot pass just because no trace exists.

Part II states a.e. equality m₁=m₂, the appropriate meaning of at most one
L^β density. It does not assert uniqueness of all values in vacuum. The
iterated a.e. quantifier orders in A4–A6 have been retained literally. No
hypothesis asserting their validity on a fixed-shift diagonal has been added.
The lower-bound nonvacuity model above supplies a density with nonempty U.
The chosen u* may depend on that density and the fixed problem/growth data,
but not on a later subsolution being compared. A6 uniqueness is a separate
universal assertion with no chosen competing density.

Verdict: PASS
Both parts of the source theorem, the full subsolution domination and iff
characterization, and the correct a.e. uniqueness claims are present without
excess assumptions.
