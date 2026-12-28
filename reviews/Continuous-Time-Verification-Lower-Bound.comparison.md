# Fidelity comparison

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before the note body or Lean

Only the note's front-matter citation metadata was opened before this section was written. No prior comparison was read.

Sources checked: `literature/books/GomesPimentelVoskanyan2016.pdf`, section 1.1.1, pp. 10–11, Theorem 1.1 and equations (1.4)–(1.14). The bibliography's `gomesContinuousTimeFinite2013` has no local paper under `literature/` (including hidden/ignored files); its exact finite-state assumptions cannot be verified here.

GPV fixes T>0, an initial time t∈[0,T], a state in R^d, bounded measurable controls v on [t,T], and a trajectory x with x'=v. The running Lagrangian L(x,v,t) is uniformly convex in v, and uT is bounded continuous. H(x,p,t)=sup_v[-p·v-L(x,v,t)]. A candidate ũ is C¹ on R^d×[t0,T], solves -ũ_t+H(x,Dũ,t)=0 and ũ(·,T)=uT. For every admissible trajectory, ũ(x,t)≤integral_t^T L(x(s),v(s),s)ds+uT(x(T)). If the control is v*=-D_p H(x*,Dũ(x*,t),t), so it attains Fenchel equality, and x* solves the corresponding state equation, equality holds and the candidate is the value function. There is no universal estimate constant or auxiliary existential witness in the verification identity. This printed source is a deterministic Euclidean verification theorem; it does not itself print the finite-state Markov equation analogue.

## Verdict and comparisons

Verdict: FAIL

This is a valid conditional finite-dimensional inequality, but the fidelity audit cannot certify the claimed source theorem. The named Gomes–Mohr–Souza 2013 paper is absent from literature; its section/page/theorem claim is unverified. The available GPV Theorem 1.1 assumes a Hamiltonian defined as the Legendre transform of L, yielding a bound for every admissible control and optimality of an attaining feedback. This declaration assumes only the relation along one supplied trajectory, for independently arbitrary H and L. The Fidelity section acknowledges the along-control substitution in the lower-bound note, but the note still claims the printed verification theorem, and neither note declares a source-free project lemma with the required `project-lemma` tag. Plan.md §7 permits such auxiliary statements once identified honestly; it does not allow silently counting them as the full source result.

The displayed Statement and actual Lean at `lean/MFG/FiniteState/Verification.lean` agree. The problem is source coverage and the stronger interpretation in “Why it matters,” not a counterexample to the conditional Lean conclusion. In particular, nonnegative initial weights are propagated, but they need not have unit total mass; “expected” cost is literal only after normalization.

## Binder table

`excess` here means that no inspected source/standing assumption or recorded ruling justifies the indicated reformulation; it does not assert that the condition is mathematically unnecessary. All conjunction fields of project-defined predicates used by the statement are exposed below.

| Binder or hypothesis | Classification | Evidence |
|---|---|---|
| `ι : Type*` | typing | Index carrier for the finite system; no order or coordinate geometry is required. |
| `[Fintype ι]` | excess | Finite-state replacement is not in the inspected GPV theorem; the cited 2013 paper is unavailable and no recorded ruling or project-lemma designation supplies the missing provenance. |
| `H : ℝ → ι → (ι → ℝ) → ℝ` | excess | An arbitrary H with no all-controls conjugacy condition is a larger data class than GPV (1.7); see counterexample. |
| `L : ℝ → ι → (ι → ℝ) → ℝ` | excess | An arbitrary running cost independent of H is not the Legendre pair assumed by GPV. |
| `α : ℝ → ι → ι → ℝ` | excess | Finite-state control-rate replacement; the exact cited source assumptions cannot be checked locally. |
| `m₀ : ι → ℝ` | excess | Weighted finite vector rather than the source starting state/probability measure; not normalized. |
| `T : ℝ` | source | Finite terminal horizon. |
| `u : ℝ → ι → ℝ` | excess | Finite-state candidate in the unverified source adaptation. |
| `m : ℝ → ι → ℝ` | excess | Finite-state forward trajectory in the unverified source adaptation. |
| `hT : 0 ≤ T` | ruled | plan.md section 14; harmless zero-duration extension, with the identity at T=0 proved below. |
| `hu` | excess | Pointwise differentiability and the finite-state HJ equation replace the source C¹ Euclidean solution; not a source-identified specialization. |
| `hu` time `t` | standing | Every time of the control interval is tested. |
| `hu` membership `t ∈ Icc 0 T` | standing | Only the specified time interval matters. |
| `hu` state `i` | typing | Every coordinate equation of a finite vector. |
| `hm : IsKolmogorovSolution α m₀ T m` | excess | Finite-state forward equation replacing the inspected source dynamics. |
| `hm.1 : m 0 = m₀` | source | Prescribed initial state distribution, as in the transport formulation GPV (1.16). |
| `hm.2` time `t` | standing | Forward equation on the same interval. |
| `hm.2` membership `t ∈ Icc 0 T` | standing | Forward equation on the same interval. |
| `hm.2` state `i` | typing | Coordinate of the forward vector. |
| `hm.2` derivative `HasDerivWithinAt (m · i) (∑ j, m t j * α t j i) ...` | excess | The finite-state generator formula is not stated in the available source; the 2013 citation cannot be verified. |
| `hα : ∀ t ∈ Icc 0 T, IsMarkovRateMatrix (α t)` | excess | Not an assumption of the Euclidean printed theorem; requires the missing finite-state provenance. |
| `hα` time `t` | standing | Every time on the specified interval. |
| `hα` membership `t ∈ Icc 0 T` | standing | Same time interval. |
| `IsMarkovRateMatrix` first conjunct: ∀ i j, i ≠ j → 0 ≤ α t i j | excess | Natural rate positivity but not verified from the cited finite-state source. |
| `IsMarkovRateMatrix` second conjunct: ∀ i, ∑ j, α t i j = 0 | excess | Natural mass-conservation condition but not verified from that source. |
| `hCostInt` | excess | Genuine integrability correctly prevents junk integrals, but belongs to the unrecorded conditional finite-state reformulation. |
| `stateDiff` value argument `u t` | typing | Explicit vector being differenced. |
| `stateDiff` state `i` | typing | Reference coordinate. |
| `stateDiff` coordinate `j` | typing | Returns u(t,j)−u(t,i), with no hidden premise. |
| `hm₀_nonneg : ∀ i, 0 ≤ m₀ i` | source | Nonnegative population weights in the source probability interpretation. |
| `hFenchel` | excess | Only the selected control is tested. GPV has a genuine Hamiltonian conjugate and therefore an inequality against every control; a local relation cannot establish the advertised unrestricted verification/optimality. |
| `hFenchel` time `t` | standing | Relation along every time of the chosen trajectory. |
| `hFenchel` membership `t ∈ Icc 0 T` | standing | Specified control interval. |
| `hFenchel` state `i` | typing | Coordinate relation. |
| `IsMarkovRateMatrix` off-diagonal row `i` | typing | Arbitrary row. |
| `IsMarkovRateMatrix` off-diagonal column `j` | typing | Arbitrary column. |
| `IsMarkovRateMatrix` premise `i ≠ j` | typing | Restricts the sign test to off-diagonal entries. |
| `IsMarkovRateMatrix` row-sum index `i` | typing | Every row is tested. |
| `hCostInt` integration variable `t` | typing | Real time variable. |
| `hCostInt` finite-sum coordinate `i` | typing | Total weighted running cost. |
| `hm.2` generator-sum coordinate `j` | typing | Every source state entering coordinate i. |
| Fenchel finite-sum coordinate `j` | typing | Coordinate of the rate/difference pairing. |
| Conclusion integral time `t` | typing | Lebesgue time variable. |
| Conclusion finite-sum coordinates `i` | typing | Same finite state space, in each sum. |
| `hm₀_nonneg` coordinate `i` | typing | Every initial population component. |

The instances are standard real-field, Lebesgue-measure, and finite-sum instances, not custom bundles. `IsKolmogorovSolution`, `IsMarkovRateMatrix`, and `stateDiff` are now defined in `lean/MFG/Spec/FiniteState/Basic.lean`; the note's explanation that they remain outside Spec is obsolete. `IsKolmogorovSolution` does not itself assert positivity, unit mass, or a Markov property; the explicit fields above are all its fields. No omitted bundle field supplies global Fenchel duality.

## Concrete counterexample to the claimed verification/optimality coverage

Take two states, T=1, m₀=(1,0), candidate u(t)=(0,0), H(t,i,p)=0, and for each row a set L_i(a)=(a_j−1)²−1, where j is the other state. Choose alpha identically zero and m(t)=m₀. Then L_i(0)=0, all Markov and Kolmogorov requirements hold, all derivatives are zero, the running cost is integrable, and the along-control Fenchel expression is identically zero. Thus BOTH audited declarations apply, giving cost zero along alpha.

Now use the admissible constant competitor beta=[[-1,1],[1,-1]]. Its probability trajectory from m₀ is ((1+exp(−2t))/2,(1−exp(−2t))/2). Each state has cost L_i(beta_i)=−1, so its total running plus terminal cost is −1. Hence u(0)=0 is not a lower bound for every admissible control, and alpha is not optimal, despite satisfying the audited along-control equality. This is not a counterexample to the actual conditional formulas (their Fenchel hypotheses fail for beta); it is a counterexample to interpreting those formulas alone as the source's complete verification theorem. The running cost is smooth, coercive, strictly convex in the off-diagonal rate, and bounded below. The genuine Hamiltonian at p=0 is 1, whereas the declarations permit H=0. The absent all-controls/conjugacy link is exactly the missing ingredient.

## Independent mathematical check, quantifiers, and endpoints

Set S(t)=sum_i m_i(t)u_i(t). Product differentiation and zero row sums give S'(t)=sum_i m_i(t)[H_i(t,Delta_i u(t))+sum_j alpha_ij(t)(u_j(t)−u_i(t))]. Markov positivity propagates m₀≥0; multiplying the supplied Fenchel inequality by m_i(t) therefore gives −S′≤the running cost. Integrating gives exactly the Lean lower bound. Explicit derivative witnesses imply continuity of S. The code uses a genuine fundamental-theorem inequality with the explicitly integrable cost, so it need not assume continuity of alpha or of the cost derivative. At T=0, hm.1 identifies m(0)=m₀ and the integral is zero; the conclusion is equality. This proves the §14 zero-duration generalization used in the table.

There are no existential constants, controls, or estimates in the conclusion. Every H,L,alpha,m₀,T,u,m is universally quantified. In particular, the declaration does not construct an attaining feedback, quantify over all competitors at once, identify H as the conjugate of L, or conclude that u is a value function. It supplies one useful inequality/identity to a future complete verification theorem.

## Definitions and nonvacuity

Definition body: PASS for the coordinate difference, generator conditions, and forward equation as finite-state mathematical definitions. Carrier/type: PASS for real vectors indexed by a finite type. Representative independence: PASS; there are no a.e. classes or chosen representatives. Characterization: PASS for those elementary definitions, but FAIL if “optimal feedback” is inferred solely from the local Fenchel relation, as the counterexample shows. Arbitrary choice: PASS; there is no `Classical.choose` or junk-value branch.

The counterexample supplies a nonzero-mass satisfiable instance, and the trivial one-state H=L=alpha=u=0, m=m₀=1 is another. Empty index types make all sums zero and do not create false conclusions. `HasDerivWithinAt` avoids an unproved differentiability premise hidden by totalized `deriv`; the degenerate T=0 case is handled algebraically. `hCostInt` excludes the nonintegrable-integral default. No division by zero, L∞ dual identification, L¹ compactness claim, compact-support/density issue, or Banach-space assumption occurs. All explicit hypotheses are readable in ordinary finite-state ODE language.

## Mechanical warnings and scope

The batch's read-only `python3 tools/mfg.py coherence` produced no target-specific or zero-argument-Prop warning. Global generated-book/status staleness, three unrelated open-task warnings, and the aggregate upstream-note backlog do not supply or remove the missing global conjugacy hypothesis. No challenge was provided, no build was performed, and this FAIL is a fidelity/source-coverage objection, not a formal proof of the negation of the displayed conditional Lean theorem.
