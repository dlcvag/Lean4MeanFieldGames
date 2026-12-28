# Fidelity comparison: Finite-State-Lasry-Lions-Monotone-On

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

The continuous-time paper is absent under literature/. Checked https://arxiv.org/pdf/1203.3173, §2.8, Assumption 1, equation (17), p. 9: for all two population vectors, sum_i(theta_i-eta_i)(psi_i(theta)-psi_i(eta)) >=0. GPV, local book p. 13 equation (1.22), instead uses strict positivity for distinct probability densities; these conditions must be distinguished. The finite-state weak monotonicity predicate should quantify every pair in its stated domain and use the same sign. No convexity or differentiability of the coupling is part of the bare inequality.

Verdict: PASS — the finite-dimensional pairing predicate matches its stated source interpretation and its Lean body.

## Binder table

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| universe of ι | typing | Index universe. |
| ι : Type | typing | Relabels finite coordinates. |
| Fintype ι | standing | Finite state space, so the pairing is a finite sum. |
| K : Set (ι → real) | ruled | `plan.md` section 14: finite-dimensional functional analysis on a specified domain; justification below. |
| F : (ι → real) → ι → real | source | Real coupling/operator. Only its restriction to K matters. |
| m1 : ι → real | source | First compared distribution/vector. |
| m1 ∈ K | ruled | `plan.md` section 14: domain restriction, specializing to the source simplex. |
| m2 : ι → real | source | Second compared distribution/vector. |
| m2 ∈ K | ruled | `plan.md` section 14: same domain for both inputs. |
| 0 ≤ pairing | source | The defining pairing condition. |
| i : ι in the sum | typing | Finite pairing index. |

There is no project structure with hidden hypotheses.

## Comparisons and definition verdicts

The note and `IsLasryLionsMonotoneOn` in `lean/MFG/Spec/FiniteState/Basic.lean` both quantify all m1,m2 in K and require nonnegativity of the same finite pairing. The sign agrees with the 2013 source's terminal-coupling condition (17), checked in §2.8 of the author version. GPV (1.22) is strict, and the note explicitly calls this the non-strict form. It is therefore not asserting that the weak predicate by itself meets the strict uniqueness condition.

The note's Why-it-matters claim about existence must be read with the separate hypotheses of an existence theorem (e.g. continuity and a suitable compact convex domain). Monotonicity alone is not an existence theorem, and none is encoded in this definition. The published page pinpoints were not independently checked because the journal PDFs are absent.

**Section-14 domain generalization, independently checked.** The finite pairing is the ordinary dual pairing of real coordinate space, independent of a norm choice or enumeration. Restricting F to any set K yields the usual operator-monotonicity condition on that set; taking K equal to the probability simplex gives the source condition verbatim. No proof of uniqueness on arbitrary K is asserted. Finite-state variational inequalities use precisely such a domain parameter. No convexity, closure, differentiability or probability hypothesis is needed to define the pairing condition. For an actual non-vacuous witness on every K, F(m)=m yields sum_i (m1_i-m2_i)^2: it is nonnegative, and strictly positive for distinct vectors since at least one coordinate differs. These arguments justify the elementary finite-dimensional generality without relying on an abstract bundle.

- Body: PASS. Correct sign, paired differences and quantifier scope.
- Carrier/type: PASS. Real finite-dimensional operator and an explicitly specified domain.
- Representative independence: PASS. Extensional functions and finite sums; no a.e. quotient. Values of F outside K are immaterial.
- Characterization: PASS. This is exactly the relevant pairing definition, not just a necessary bound on selected pairs.
- Arbitrary choice: PASS. No constants, selected witnesses or default operations appear.

F=0 satisfies the weak condition, but fails the strict condition on any K with two points. Empty and singleton domains make the relevant comparisons trivial; this is legitimate and does not prove two distinct equilibria coincide without first placing them in K. On an empty state type there is only one coordinate vector, so there are no distinct pairs. No derivative, integral, division, L-infinity duality, compact-support boundary claim or L1 compactness argument occurs. This is a definition rather than a substituted uniqueness target. The note's old location outside Spec is stale; the generated Spec location is current.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
