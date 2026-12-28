# Fidelity comparison: Finite-State-Kolmogorov-Solution

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

The 2013 article is absent under literature/. Checked https://arxiv.org/pdf/1203.3173, §2.1 equation (1), p. 4. A prescribed time-dependent rate matrix beta has nonnegative off-diagonal entries and diagonal beta_ii=-sum_{j!=i} beta_ij. The population theta takes values in the probability simplex, starts at theta0, and satisfies theta_i'=sum_j theta_j beta_ji on the time interval. Time differentiation must be genuine, not a totalized deriv=0 on a discontinuous path. At endpoints the classical interval interpretation is one-sided. A predicate for the equation alone may factor out initial data and admissibility, but must say that explicitly.

Verdict: PASS — the note accurately specifies the initial-value ODE predicate and discloses the external stochastic admissibility and degenerate-time cases.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| universe of ι | typing | Index universe. |
| ι : Type | typing | Relabels the state set. |
| Fintype ι | standing | Finitely many states. |
| Q : real → ι → ι → real | source | Time-dependent matrix coefficients, source index first. |
| m0 : ι → real | source | Initial vector. |
| T : real | source | Interval endpoint; admissible positive durations are distinguished below. |
| m : real → ι → real | source | Candidate trajectory, extended off its interval. |
| m 0 = m0 | source | Initial condition. |
| t : real | source | Every time in the interval. |
| t ∈ Icc 0 T | source | Temporal domain of the equation. |
| i : ι | source | Every destination component. |
| s : real in the differentiated function | typing | Dummy time argument of m_i. |
| j : ι in the drift sum | source | Origin state contributing to component i. |
| HasDerivWithinAt m_i (sum_j m_j Q_ji) (Icc 0 T) t | source | Genuine derivative equation, one-sided at endpoints. |

No project bundle is used. In particular, Markov-rate and initial-simplex membership are not hidden fields.

## Comparisons and definition verdicts

The note explicitly presents an **equation predicate** and states that Q being a rate matrix and m0 being a distribution are supplied separately. In that stated scope, its initial condition and derivative equation are exactly the Lean conjunction in `lean/MFG/Spec/FiniteState/Basic.lean`. The incoming index order Q(t,j,i) is correct, with no sign reversal. `HasDerivWithinAt` asserts an actual derivative; it is not an equality involving totalized `deriv`.

On the source's Markov/probability domain this is precisely the Kolmogorov initial-value equation. On arbitrary matrices and initial vectors it deliberately remains a matrix ODE predicate, not a certificate that a population is a probability. This factorization is not a claim that the stochastic standing assumptions follow from the predicate. It has an identified use: `kolmogorov_sum_eq_initial` in `lean/MFG/FiniteState/Kolmogorov.lean` assumes only zero row sums, and the separate nonnegativity/simplex results supply the stronger Markov and initial-data conditions. The note accurately announces this split.

- Body: PASS. Correct initial condition and all componentwise derivative equations.
- Carrier/type: PASS as the explicitly stated equation predicate. Real-line extensions avoid dependent interval types; only interval values are used.
- Representative independence: PASS for restrictions of actual functions to [0,T]. Equality on the closed interval gives the same within derivatives and initial condition. This is not an a.e.-trajectory notion.
- Characterization: PASS for the source differential equation with its external data admissibility, not for an unconditional stochastic process.
- Arbitrary choice: PASS. No `choose`, default integral or default derivative is used.

For Q=0 and m(t)=m0, the predicate is satisfied. A discontinuous path cannot pass a nondegenerate interval's derivative requirements. For T<0 the differential condition is empty and only the initial condition remains; for T=0 every proposed derivative within the singleton is accepted. Both edge behaviors are explicitly disclosed in the note. At T>0 both endpoints have genuine relative derivatives. A negative constant m0 with Q=0 is an equation solution but not a population: it is excluded by the separately stated source probability condition, not by this predicate. No existence or uniqueness is smuggled in, and no continuity of Q is silently required merely to state a classical solution. The target is the equation definition itself; support, duality, vector-reflexivity and weak-L1 traps do not arise.

The author-preprint equation is (1) in §2.1; exact journal numbering in the note was not verified. Its non-Spec location sentence is stale. Neither changes the formula verified here.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
