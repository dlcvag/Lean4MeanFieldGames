# Fidelity comparison: Discrete-Time-Verification-Lower-Bound

Auditor: codex. Date: 2026-11-24.

## Source reconstruction (premises first)

Written before opening the note statement, Lean, or challenge. The cited journal article `gomesDiscreteTimeFinite2010` is absent from `literature/` (including hidden/ignored files), and its bibliography `file` field is empty. The authors' primary preprint [Discrete mean field games](https://arxiv.org/pdf/0903.1620), sections 1, 2, and 6.2, was therefore checked as supplementary evidence; it does not satisfy the local-source requirement or certify the final journal version.

Source setup: fix finite states, finite horizon, probability distributions, row-stochastic controls and real terminal costs. A backward value equals the minimum row-cost plus next-value expectation; population laws follow the forward update. Thus comparison with every alternative row and telescoping against its nonnegative law gives the verification lower bound. This last implication is my reconstruction, not an identified printed verification theorem.

## Binder and hypothesis classification

All main binders are universal. Source labels refer to the equations and probability conventions checked in the supplementary primary preprint, not to a verified final journal Proposition 1. `IsMarkovKernel` and its nested `ProbSimplex` have been unfolded below; they are conjunctions/predicates, not opaque assumptions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Type universe bookkeeping. |
| `ι : Type u_1` | ruled | plan.md section 14: finite scalar algebra is invariant under state relabeling; empty case checked below. |
| `[Fintype ι]` | standing | Finite state sums. |
| `N : ℕ` | ruled | plan.md section 14: telescoping includes the zero-step identity. |
| `c : ℕ → ι → (ι → ℝ) → ℝ` | ruled | plan.md section 14: time-indexed concrete costs in a finite-sum inequality; proof below. |
| `u : ℕ → ι → ℝ` | source | Backward values/subvalues. |
| `m : ℕ → ι → ℝ` | ruled | plan.md section 14: homogeneous extension from probability to nonnegative finite weights; proof below. |
| `α : ℕ → ι → ι → ℝ` | source | Transition control sequence. |
| `hα : ∀ k<N, IsMarkovKernel (α k)` | source | Stochasticity at each operative step. |
| `hα.k : ℕ` | source | Every time index. |
| `hα` premise `k<N` | source | Finite horizon. |
| `IsMarkovKernel.i : ι` | source | Every row. |
| `ProbSimplex` row field `∀ j, 0≤α k i j` | standing | Nonnegative transition probabilities. |
| `ProbSimplex.j : ι` | source | Every destination. |
| `ProbSimplex` row field `sum_j α k i j=1` | standing | Row normalization; retained probability-model requirement. |
| `hm₀_nonneg : ∀ i, 0≤m 0 i` | ruled | plan.md section 14: nonnegative weights suffice; normalization is not used. |
| `hm₀_nonneg.i : ι` | source | Every initial state. |
| `hm_step` | source | Forward pushforward equation. |
| `hm_step.k : ℕ` | source | Every time step. |
| `hm_step` premise `k<N` | source | Only operative steps. |
| `hm_step.j : ι` | source | Every destination. |
| `hu_le` | source | Bellman inequality evaluated against the specified policy row. |
| `hu_le.k : ℕ` | source | Every time step. |
| `hu_le` premise `k<N` | source | Only operative steps. |
| `hu_le.i : ι` | source | Every departure state. |

## Source fidelity and counterexample to a stronger reading

The cited journal file is absent from `literature/`; its claimed Proposition 1, pp.311–312 cannot be checked there. The available authors' preprint labels a continuity-of-minimizers statement Proposition 1. Since the final version has not been inspected, a changed numbering remains possible, but the note's assertion that this matches a printed verification theorem is unsupported. If intended as a derived project lemma, it needs the `project-lemma` tag and no-printed-source disclosure under section 7, both absent.

The target is a fixed-policy inequality. It is insufficient by itself to establish the motivation's claim about *every* admissible policy: for two states, N=1, m(0)=(1,0), α=identity, u(0)=(1,1), u(1)=0, c(0,i,p)=p_i, and m(1)=m(0), all hypotheses hold and both sides equal 1. The policy that swaps the states has expected cost 0, below the initial pairing 1. The same `u` fails the Bellman inequality for that alternative policy. Thus a global Bellman subsolution (inequality for every probability row) must be supplied when applying this lemma uniformly to controls. This is a counterexample to interpreting the fixed-policy hypotheses as a full verification theorem, not to the correct quantified inequality.

## Note against Lean; definitions and independent proof

The literal Statement matches `lean/MFG/FiniteState/Verification.lean:45`: same transition orientation, initial nonnegativity, k<N inequalities, and terminal value at N. No challenge was requested or found for this declaration. The note's explanation that its predicates are outside Spec is stale: `docs/SPEC_CHANGES.md`, 23 November 2026 definition move, records them now in `lean/MFG/Spec/FiniteState/Basic.lean`.

`ProbSimplex` is precisely nonnegative real coordinates with sum one. `IsMarkovKernel` requires membership row by row, so it characterizes the standard transition matrix without extra existence assumptions, quotient representatives, or choices. Its carrier is all finite real matrices with the predicate selecting stochastic ones; neither its body nor carrier has a fallback value.

Induction with nonnegative matrix entries proves m(k)>=0 through N. Put D_k=sum_i m_i(k)u_i(k) and R_k=sum_i m_i(k)c(k,i,α_i(k)). Multiply each step inequality by m_i(k)>=0 and sum. Finite-sum interchange and the forward equation yield D_k<=R_k+D_(k+1); telescoping gives the conclusion. No normalization is needed in this argument, so it proves the homogeneous extension and nonautonomous cost version independently under section 14's concrete finite-algebra setting. Normalized rows are retained for their control interpretation, not disguised mathematical work.

## Vacuity, junk values, endpoints, and constants

Two-state identity kernels, any fixed nonnegative m, and c=u=0 give a satisfiable nontrivial-horizon example. N=0 is an equality; empty ι gives zero sums. All terms are finite real sums. There are no improper integrals, derivatives, inverses, or existential constants. Conclusion bounds the fixed input data, and values of the sequences after N are irrelevant. The compact-support, L-infinity-dual, vector-completeness and L1-weak-compactness traps do not arise.

Verdict: FAIL

The finite-sum inequality is mathematically correct and matches Lean, but the required source verification and project-lemma provenance are missing. The fixed-policy theorem must also be distinguished from the stronger all-policies reading, with the explicit counterexample above.

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` completed on 2026-11-24 and printed no warning for this note or declaration, including no nullary-Prop warning. It failed globally because the built book and status editions are stale; three unrelated GPSM15/GPSM16 open-task warnings and 388 missing upstream notes were reported. This audit inspected current Lean text and cached exports; it did not rebuild, run audit/approve/review, or write an approval record.
