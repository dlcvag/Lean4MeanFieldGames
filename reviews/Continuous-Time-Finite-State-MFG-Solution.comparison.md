# Fidelity comparison: Continuous-Time-Finite-State-MFG-Solution

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

Source check before opening note body or Lean: the bibliography entry gomesContinuousTimeFinite2013 exists, but its paper is absent from literature/. Supplementary primary source inspected: https://arxiv.org/pdf/1203.3173, sections 2.6, 2.8, 2.10. This online check does not satisfy the repository requirement to keep a checkable cited copy in literature/. The local GPV source is literature/books/GomesPimentelVoskanyan2016.pdf, section 1.1.5, Theorem 1.3, printed p. 13; it treats continuous-space PDEs, not finite-state ODEs.

For finite d, T>0, probability initial vector theta0, and terminal cost psi, solutions have probability trajectories theta and real value trajectories u. Equations (12)–(13) impose theta_i'=sum_j theta_j alpha*_i(Delta_j u,theta,j), -u_i'=h(Delta_i u,theta,i), theta(0)=theta0 and u(T)=psi(theta(T)). The rates come from the same optimization defining h. This coupling between h and rates is essential.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| ι : Type* | typing | Finite state indexing type; universe polymorphism adds no mathematical assumption. |
| [Fintype ι] | source | Finitely many states. |
| H : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ℝ | excess | Unrestricted data rather than a Hamiltonian tied to optimal transition rates; no concrete recorded ruling for this broader MFG interpretation. |
| Q : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ | excess | Unrestricted independent rate data; neither Markov property nor control/Hamiltonian relation is in the definition. |
| m₀ : ι → ℝ | excess | No probability-distribution condition, unlike the source solution concept. |
| uT : (ι → ℝ) → ι → ℝ | source | Terminal cost as a function of terminal distribution. |
| T : ℝ | excess | No nonnegative horizon condition; negative horizons have no source MFG interpretation. |
| u : ℝ → ι → ℝ | source | Value trajectory, extended outside the horizon. |
| m : ℝ → ι → ℝ | excess | No probability-valued trajectory condition. |
| m 0 = m₀ | source | Initial datum. |
| u T = uT (m T) | source | Terminal condition. |
| t in HJ clause | source | Every time in the horizon. |
| t ∈ Icc 0 T in HJ clause | source | Time-domain guard. |
| i in HJ clause | source | Every state. |
| HasDerivWithinAt u_i H_i ... | source | Classical HJ equation after setting H=-h for the minimization convention. |
| t in Kolmogorov clause | source | Every time in the horizon. |
| t ∈ Icc 0 T in Kolmogorov clause | source | Time-domain guard. |
| i in Kolmogorov clause | source | Every state. |
| HasDerivWithinAt m_i (sum_j m_j Q_ji) ... | source | Forward equation with incoming rates indexed j,i. |
| j in the incoming-rate sum | typing | Finite summation index. |
| s in scalar trajectory functions | typing | Dummy differentiation variable. |
| stateDiff vector argument and base state | source | Value vector u(t) and state i or j. |
| stateDiff output coordinate k | source | Difference u_k-u_i or u_k-u_j. |

## Comparison and checks

Source → note: the local GPV text concerns a continuous-space model and cannot verify the finite-state citation. The cited 2013 journal paper is absent from literature/. The supplemental preprint check establishes a cost-derived rate/Hamiltonian relation and probability-valued trajectories; it does not validate the note's journal section/equation/page locator. In the preprint the minimization Hamiltonian h has -u'=h. The displayed Lean equation is consistent after defining H=-h, but that identification, rather than algebra on an unchanged symbol h, is required.

Note → Lean: the four conjuncts at `lean/MFG/Spec/FiniteState/Basic.lean:106` are exactly those printed. The indices in the forward equation are correct: incoming mass comes from state j with its own stateDiff. There is no hidden probability, Markov or positivity bundle. The note acknowledges omission of those conditions, so the predicate is an equation-system component that could be used inside a complete solution concept. It is not by itself that source solution concept; the Statement still names it as such.

Definition verdicts: body PASS for the explicit ODE-system conjunction; carrier FAIL as a source MFG solution predicate; representative independence PASS for pointwise trajectories restricted to the closed horizon, not for mere a.e. trajectory classes; characterization FAIL; arbitrary-choice check PASS for T>0 but vacuity check FAIL for negative horizons. HasDerivWithinAt genuinely requires differentiability on a positive-length interval, so there is no `deriv` fallback bug.

Counterexample: on a one-state space take T=1, H=0, Q=0, uT=0, u(t)=0 and m(t)=m₀=-1. Both derivatives are zero, both endpoint conditions hold, and Q is even a Markov generator. Every Lean conjunct holds. Nevertheless m is negative and has total mass -1, so this is not a population distribution and not a source MFG solution. This separates the defined equation predicate from the claimed source concept without using a degenerate horizon. Even starting from a probability vector does not fix unrestricted Q: on one state take Q=1, m₀=1, m(t)=exp(t), H=0 and u=0; all equation clauses hold but mass is not conserved.

For T<0 all differential clauses are vacuous, leaving two endpoint conditions. For T=0 derivatives within the singleton are not unique; the endpoint conditions alone determine the compared values there. Both facts are disclosed in Fidelity but the Statement lacks a source-domain qualification. With T>0, valid rates and probability data the standard zero-cost, zero-rate constant solution demonstrates nonvacuity. No integrals, division, compact support, scalar duality or L1 weak compactness are used. A repair can name this an ODE-system predicate and state the necessary source-domain assumptions beside its MFG interpretation; it need not force every theorem to duplicate an entire optimization construction.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: FAIL — the formula matches the note, but the unrestricted predicate does not characterize a finite-state MFG solution from the cited source.
