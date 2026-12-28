# Fidelity comparison: Problem setting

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

The definition to compare is precisely the data of Problem 1 above, not any
structural growth hypothesis or solution-existence assertion. Its gradient
must be the derivative of the very same H, not an independently chosen field.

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

## Binder and hypothesis table

Names in the first column are qualified to identify every bundled field.
The common parameter rows d,T,H,DpH,m₀,uT are reused as parameters in the
listed definitions; α,β are the growth fields, not new independently chosen
exponents. The constructor `.mk` takes exactly the listed fields. Local
integration variables merely range over the indicated measure spaces.

| Binder or hypothesis | Classification | Meaning / source |
|---|---|---|
| d : ℕ | typing | Dimension parameter of the coordinate type. No positivity-dependent result is asserted by the definition. |
| T : ℝ | source | The prescribed horizon; positivity is hset.horizon_pos. |
| H | source | The Hamiltonian of Problem 1. |
| DpH | source | Its actual momentum gradient, constrained below. |
| m₀ | source | Prescribed continuous nonnegative initial density. |
| uT | source | Prescribed C¹ terminal cost. |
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

## Note against Lean; separate definition verdicts

**Body — PASS.** All eleven `ProblemSetting` fields match the Statement's
bullets. The separate `ProblemSetting.mk` declaration is the constructor of
those fields, not an additional predicate with an undisclosed assumption.
`dotFunctional q` is the finite sum of q_i times the i-th coordinate projection,
so its evaluation at w is exactly sum_i q_i w_i. The continuous-linear-map
operations make this a genuine continuous linear functional. It is not the
sup-norm duality map or a numerical substitute for a derivative.

**Carrier/type — PASS.** H and DpH live on real coordinate extensions of the
cylinder and density half-space. Every datum on the source domain has such
an extension; only the intended domain is used for measurability, continuity
and differentiability. The finite-dimensional real coordinate carrier has
exactly the relevant linear/topological structure. The data structure itself
also makes sense at d=0 (the dot sum is empty); it asserts no PDE theorem at
that dimension. The headline theorems explicitly assume d>0. T>0 is an
actual field, so a zero or negative horizon cannot empty the regularity tests.

**Independence of representatives — PASS on the stated domain.** Periodic
lifts identify the torus data; changing off-domain extensions while retaining
the extension convention has no effect on the encoded source datum. H and
DpH are unchanged in meaning by changes on a common null set in z. Continuous
m₀,uT are pointwise source data, not freely modifiable a.e. representatives.
Arbitrary joint-product null modifications that destroy parameter continuity
are not claimed to preserve this structure. The linear functional is uniquely
defined from q, with no choice of coordinate representative beyond the fixed
coordinate model.

**Characterization — PASS.** This is equivalent to the source's regularity
and data setting under the coordinate extension convention, not just one
example of it. The measurable-section and actual-gradient equivalences were
proved in the sketches above. All source data can be represented, and a
structure satisfying these fields restricts to admissible source data.
The four bullet PDE equations in Problem 1 motivate the problem to be solved;
`ProblemSetting` rightly does not assert a solution exists or include them as
data assumptions. They are expressed by the separate solution definitions.

**Arbitrary choice/junk dependence — PASS.** Neither declaration uses
`Classical.choose`, a fallback derivative, a division, or an integral. The
normal continuous-linear-map construction is canonical. In particular a fake
DpH cannot be certified merely by `fderiv` returning zero: `HasFDerivAt`
requires differentiability with exactly the prescribed derivative. There are
no bundled fixed claims in disguise. The source's zero-density endpoint is
included in the derivative requirement.

**Nonvacuity and readability.** Take d=T=1, H=p²-m, DpH=2p, m₀=1, uT=0.
Every field holds directly. The earlier non-Borel null-perturbation example
also satisfies them, demonstrating that the intended Lebesgue cases really
are covered. All fields have direct mathematical descriptions; the constructor
and dot functional add no unexplained abstract generality. No weak theorem
target, L^infinity duality, L¹ compactness, or support-density assertion occurs.

## Mechanical checks and limitation

The entire challenge's definition block equals the solution Spec block after
removing comments and whitespace; no differing copy of `ProblemSetting` was
found. The source hash and bibliography citation were checked as stated above.
`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` failed before any
warnings, with a sandbox PermissionError opening
`~/WorkLocal/lean4mfg/memory.lock`. The lock was not bypassed.
Manual inspection of the closure (coordinate carriers, cube/cylinder measures,
periodicity, `dotFunctional`, and `ProblemSetting`) found no local argument-free
Prop constant of the kind tested by `tools/coherence.py:disguised_theorems`.
No actual mechanical warning was emitted; an export-based coherence check
was not completed. No rebuild or kernel-certification claim is made here.

Verdict: PASS
The note, the structure and constructor, and the dot functional faithfully
encode Problem 1's data in the declared coordinate model. The updated
measurability assumption includes the source's Lebesgue-measurable case.
