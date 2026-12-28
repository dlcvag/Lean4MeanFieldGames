# Fidelity comparison: Discrete-Time-Verification-Equality

Auditor: codex. Date: 2026-11-24.

## Source reconstruction (premises first)

Written before opening the note statement, Lean, or challenge. The cited journal article `gomesDiscreteTimeFinite2010` is absent from `literature/` (including hidden/ignored files), and its bibliography `file` field is empty. The authors' primary preprint [Discrete mean field games](https://arxiv.org/pdf/0903.1620), sections 1, 2, and 6.2, was therefore checked as supplementary evidence; it does not satisfy the local-source requirement or certify the final journal version.

Source setup: finite horizon and states, nonnegative probability vectors, stochastic transition rows, and real terminal values. Every optimal row attains the backward minimum; its forward law propagates that row. Multiplying and telescoping yields equality of initial value and running-plus-terminal expected cost. This is my derivation from the source equations, not a separately located verification theorem.

## Binder and hypothesis classification

Source classifications below identify the supplementary primary preprint's model equations; they do not assert that the missing final journal Proposition 1 has been verified. All outer variables are universal. No project bundle or structure occurs.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Type universe bookkeeping. |
| `ι : Type u_1` | ruled | plan.md section 14: finite scalar algebra is unchanged by relabeling states; proof below includes the empty case. |
| `[Fintype ι]` | standing | Finite state space. |
| `N : ℕ` | ruled | plan.md section 14: finite-sum algebra extends to N=0, when both sides are equal. |
| `c : ℕ → ι → (ι → ℝ) → ℝ` | ruled | plan.md section 14: concrete time-indexed running costs in the finite-sum identity; proof below. |
| `u : ℕ → ι → ℝ` | source | Backward values on the finite horizon; values past N are irrelevant. |
| `m : ℕ → ι → ℝ` | ruled | plan.md section 14: linear-algebra identity holds for arbitrary real weights, including signed weights; proof below. |
| `P : ℕ → ι → ι → ℝ` | ruled | plan.md section 14: scalar finite-sum identity does not require stochasticity; proof below. |
| `hm_step` | source | Forward equation, required at every step and destination. |
| `hm_step.k : ℕ` | source | Universally quantified time step. |
| `hm_step` premise `k < N` | source | Horizon restriction. |
| `hm_step.j : ι` | source | Every destination state. |
| `hu_eq` | source | Backward cost equality for the specified row. |
| `hu_eq.k : ℕ` | source | Every time step. |
| `hu_eq` premise `k < N` | source | Horizon restriction. |
| `hu_eq.i : ι` | source | Every initial state for the step. |

## Source against note and counterexample to the claimed interpretation

FAIL on source fidelity, not on the finite-sum identity. No local copy of the cited final source can substantiate the asserted exact match to Section 2, Proposition 1, pp.311–312. The supplementary preprint's Proposition 1 is continuity of the Nash minimizer under assumptions 4–5, a different result; numbering might have changed in publication, so this is evidence requiring verification, not proof of what the unavailable journal text says. The note must not claim a checked exact match on this evidence. It also lacks the `project-lemma` tag and explicit no-printed-source disclosure required by plan.md section 7 if this is instead an independently derived telescoping identity.

A concrete counterexample to the unrestricted probabilistic interpretation is the one-state, one-step data m(0)=-1, P(0)=2, m(1)=-2, terminal u(1)=3, cost c=5, and u(0)=11. All theorem hypotheses hold and the conclusion is -11=-5-6. These are neither probability laws nor stochastic controls, and the expression is not an expected cost. The mathematical Statement correctly allows these numbers; its summary and motivation require the additional probabilistic setting when calling it expected cost. This example refutes equivalence to a probability-model verification statement, not the displayed algebraic equality. No counterexample to that true equality is claimed.

## Note against Lean; independent proof

The Statement matches `lean/MFG/FiniteState/Verification.lean:99` and the independent target in `Challenges/MFG/FiniteState/Verification.lean:24`, including k<N and the terminal k=N term. The challenge imports only Mathlib. Let D_k=sum_i m_i(k)u_i(k), R_k=sum_i m_i(k)c(k,i,P_i(k)). Multiplying the backward equality by m_i(k), summing and interchanging the two finite sums gives D_k=R_k+D_(k+1), using the forward equation. Summing k=0,...,N-1 telescopes. This independent proof justifies all section 14 scalar-algebra extensions in the table and establishes the exact mathematical identity.

## Vacuity, definitions, witnesses, and known traps

N=0 gives equality without step assumptions. For a nontrivial probability example take two states, identity P, constant probability m, zero c, and zero u. Empty ι yields zero sums, a legitimate algebraic boundary case. All sums are finite real sums; no division, integral, derivative, infinite sum, quotient representative, arbitrary choice, or hidden project predicate occurs. There is no existential constant or witness and no assertion of existence of an optimal control. Full optimality follows only after separately showing the lower bound against every admissible policy. Scalar-duality, compact-support, vector-target and weak-L1-compactness traps are inapplicable.

Verdict: FAIL

The algebraic statement and its challenge are correct, but the required local source is missing and the asserted printed attribution cannot be certified. Treating this as a project telescoping lemma needs the explicit provenance treatment required by section 7; its probability interpretation also needs the stated additional setting.

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` completed on 2026-11-24 and printed no warning for this note or declaration, including no nullary-Prop warning. It failed globally because the built book and status editions are stale; three unrelated GPSM15/GPSM16 open-task warnings and 388 missing upstream notes were reported. This audit inspected current Lean text and cached exports; it did not rebuild, run audit/approve/review, or write an approval record.
