# Fidelity comparison: Discrete-Time-Finite-State-MFG-Solution

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

The cited 2010 paper is absent under literature/. Checked the authors' preprint, https://arxiv.org/pdf/0903.1620, §1, Definitions 1-2 and equations (1)-(5), pp. 2-3, against bibliography key gomesDiscreteTimeFinite2010. It fixes d>1 states, a positive integer horizon N, initial probability pi0 and terminal cost VN. For each step n<N, the value vector is expected cost under a Nash-minimizing stochastic transition matrix, and the next population is pi times that same matrix. The operator notation G,K is introduced from the Nash minimizer, with uniqueness assumed there. Thus a completely arbitrary pair of update operators only defines an abstract forward/backward recurrence; any identification with a game must account for the optimization and stochasticity.

Verdict: FAIL — the equations match the note, but the claimed source correspondence omits the own-row-cost restriction; the supplied counterexample cannot be represented by its cost interface.

## Binder and expanded-predicate table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| universe of ι | typing | State-label universe. |
| ι : Type | typing | Relabels finitely many states. |
| Fintype ι | standing | Finitely many states. |
| N : Nat | source | Discrete horizon; the zero case is a documented extension. |
| c : Nat → ι → (ι → real) → (ι → real) → real | source | Own-row expected running cost corresponds to the source subclass under Assumption 7; the restriction relative to the full game is assessed below. |
| m0 : ι → real | source | Initial vector; source probability membership is not encoded. |
| uN : (ι → real) → ι → real | ruled | `plan.md` section 14: concrete terminal-coupling generalization, checked pointwise below; fixed terminal costs are constant maps. |
| u : Nat → ι → real | source | Value sequence. |
| m : Nat → ι → real | source | Population sequence. |
| P : Nat → ι → ι → real | source | Chosen transitions. |
| m 0 = m0 | source | Initial condition. |
| u N = uN (m N) | ruled | `plan.md` section 14, same explicit terminal-coupling generalization. |
| k : Nat in kernel condition | source | Each step. |
| k < N in kernel condition | source | Only transitions before the terminal time. |
| IsMarkovKernel (P k) | source | Stochastic chosen transitions. |
| row i in expanded IsMarkovKernel | source | Every origin state. |
| destination j in row nonnegativity | source | Every destination. |
| 0 ≤ P k i j | source | Expanded ProbSimplex constraint. |
| destination j in row sum | typing | Finite-sum binder. |
| sum_j P k i j = 1 | source | Expanded ProbSimplex normalization. |
| k : Nat in Bellman condition | source | Every decision step. |
| k < N in Bellman condition | source | Before terminal time. |
| i : ι in Bellman condition | source | Every state, including unoccupied states. |
| chosen-row Bellman equality | source | Realizes the value with the selected optimal row. |
| j in chosen-row continuation sum | source | Next-state expectation. |
| p : ι → real | source | Every competing transition row. |
| p ∈ ProbSimplex ι | source | Admissible alternative probabilities. |
| j in competitor nonnegativity | source | Each component. |
| 0 ≤ p j | source | Expanded admissibility constraint. |
| j in competitor sum | typing | Finite sum. |
| sum_j p j = 1 | source | Expanded admissibility normalization. |
| Bellman inequality against every p | source | Optimality within the own-row cost model. |
| j in competitor continuation sum | source | Expected next value. |
| k : Nat in forward condition | source | Every transition step. |
| k < N in forward condition | source | Before terminal time. |
| j : ι in forward condition | source | Destination. |
| i in forward sum | source | Origin. |
| m (k+1) j = sum_i m k i * P k i j | source | Forward population update. |

There are no bundled project structures; IsMarkovKernel and ProbSimplex have been completely expanded. No positivity, normalization or rate bound on m0 is present. Time-dependent c is explicitly announced in the note: at each fixed k the same Bellman equation applies. This adds no assertion of existence. Similarly, once m(N) is fixed, uN(m(N)) is an ordinary terminal vector; the terminal-coupling generalization uses the same finite-step optimality conditions. These pointwise checks justify the concrete generalizations under section 14, but do not justify discarding the broader source model's dependence on other rows of P.

## Source against note

The inspected author source defines costs c_ij(pi,P) that can depend on the entire transition matrix. Its Nash condition replaces one row while keeping the others fixed. It explicitly singles out own-row dependence as **Assumption 7**, rather than the definition of every game. The Lean type c(k,i,p,m) has no argument for the other rows at all. It covers that subclass (taking c as the expected one-step cost), and not the full source definition. The note claims to match the paper's problem and announces time dependence, but does not state that the general inter-row interaction model has been restricted to this subclass. No recorded ruling in `docs/SPEC_CHANGES.md` authorizes that narrowing; the 23 November entry only moves these definitions unchanged into Spec.

**Counterexample to full-source coverage.** With two states, take running costs c_1j(pi,P)=P_21 for both destinations j, and c_2j(pi,P)=0; terminal values are zero. Then the expected running cost in state 1 is P_21, since the first row sums to one. Fix pi and the first row p=(1,0), and compare a matrix whose second row is (1,0) with one whose second row is (0,1). The source costs in state 1 are respectively 1 and 0, with exactly the same k,i,p,pi. No single function of the Lean arguments can equal both. Both matrices are Nash minimizers for these costs (each row's own deviation leaves that state's cost unchanged), so this is not a case excluded by requiring optimality. The source model has two corresponding one-step value/transition triples at the same population, while the given own-row cost interface cannot reproduce the model's cost function.

The bibliography identifies the journal article, but its PDF is absent under literature/ and the publisher fetch was denied. The comparison above is explicitly against the checked author version, not a claim to have verified the journal's numbered Problem 1 or its page numbers. The restriction needs either an accurate subclass attribution or confirmation against an available final source; it cannot currently receive an unconditional fidelity pass.

## Note against Lean and separate definition verdicts

All five groups of conjuncts in `lean/MFG/Spec/FiniteState/Basic.lean` match the displayed note. The selected P row is both feasible and a minimizer, since equality is required at that row and the inequality quantifies every simplex competitor. There is no totalized infimum or unachieved minimum. The forward equation uses the same P with the correct index order.

- Body: PASS for the explicitly displayed own-row Bellman/forward equations.
- Carrier/type: FAIL for the unrestricted source-game attribution: the cost carrier cannot encode its permitted other-row dependence.
- Representative independence: PASS. Ordinary sequences and matrices are extensional; irrelevant values outside the horizon are unconstrained as stated.
- Characterization: FAIL for the claim of matching the whole source definition. It characterizes an own-row equation system; for probability-valued MFG solutions one also needs the external initial-simplex condition.
- Arbitrary choice: PASS. P is supplied as data and checked for optimality, not chosen by a default argmin.

**Population-domain check.** Let N=1, ι=Fin 2, c=0, uN=0, u=0, m=0, m0=0, and P be the identity at every step. Every Lean conjunct holds, but m has total mass zero. Thus the predicate alone does not characterize probability-valued populations. The note discloses this omission, so it is a scope caveat rather than a hidden junk-value bug; it must be kept when naming the object a game solution. With m0 a Dirac probability and the same zero costs/identity kernel, one gets a genuine non-vacuous game instance. Induction using row stochasticity preserves nonnegativity and unit mass once m0 is a probability.

At N=0 only the endpoint conditions remain, as appropriate for the degenerate equation extension. Empty ι makes the componentwise equations vacuous and supplies no population distribution; a probability m0 excludes it. There are no derivatives, integrals, division, hidden fixed Prop claims or analytic compactness arguments. The issue is source-model scope, not Lean proof soundness or a missing existence theorem. The location claim outside Spec is stale.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
