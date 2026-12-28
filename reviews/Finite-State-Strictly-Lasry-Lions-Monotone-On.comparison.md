# Fidelity comparison: Finite-State-Strictly-Lasry-Lions-Monotone-On

Auditor: codex. Date: 2026-11-28. No other system's comparison was read.

## Source premises reconstructed before inspecting Lean bodies

GPV, local `literature/books/GomesPimentelVoskanyan2016.pdf`, p. 13 equation (1.22), quantifies every pair of distinct probability densities and requires strictly positive coupling pairing. A finite counting-measure version replaces the integral by a finite sum. By contrast, the 2013 paper https://arxiv.org/pdf/1203.3173 §2.8 also uses a quantitative gamma>0 condition for running costs; qualitative strict monotonicity must not be equated with that uniform lower bound. The bare strict predicate needs no derivative or convexity assumptions.

Verdict: PASS — the strict finite-dimensional pairing predicate matches its stated source interpretation and its Lean body.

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
| m1 ≠ m2 | source | Strict monotonicity compares distinct inputs. |
| 0 < pairing | source | The defining strict pairing condition. |
| i : ι in the sum | typing | Finite pairing index. |

There is no project structure with hidden hypotheses.

## Comparisons and definition verdicts

The note and `IsStrictlyLasryLionsMonotoneOn` in `lean/MFG/Spec/FiniteState/Basic.lean` both quantify all distinct m1,m2 in K and require strict positivity of sum_i (F_i(m1)-F_i(m2))(m1_i-m2_i). This is the finite counting-measure counterpart of GPV (1.22), visually checked on printed p. 13. There is no missing distinctness premise and no replacement of < by ≤. The source's strict inequality is qualitative, not an existential uniform quadratic bound.

The secondary citation to the 2013 paper should not be used to identify this definition with its quantitative running-cost hypothesis: the checked author version, §2.8 (19), assumes a positive uniform gamma. Exact published Assumption/page numbering was unavailable. GPV is sufficient primary support for the qualitative strict definition actually stated.

**Section-14 domain generalization, independently checked.** The finite pairing is the ordinary dual pairing of real coordinate space, independent of a norm choice or enumeration. Restricting F to any set K yields the usual operator-monotonicity condition on that set; taking K equal to the probability simplex gives the source condition verbatim. No proof of uniqueness on arbitrary K is asserted. Finite-state variational inequalities use precisely such a domain parameter. No convexity, closure, differentiability or probability hypothesis is needed to define the pairing condition. For an actual non-vacuous witness on every K, F(m)=m yields sum_i (m1_i-m2_i)^2: it is nonnegative, and strictly positive for distinct vectors since at least one coordinate differs. These arguments justify the elementary finite-dimensional generality without relying on an abstract bundle.

- Body: PASS. Correct sign, paired differences and quantifier scope.
- Carrier/type: PASS. Real finite-dimensional operator and an explicitly specified domain.
- Representative independence: PASS. Extensional functions and finite sums; no a.e. quotient. Values of F outside K are immaterial.
- Characterization: PASS. This is exactly the relevant pairing definition, not just a necessary bound on selected pairs.
- Arbitrary choice: PASS. No constants, selected witnesses or default operations appear.

F=0 fails this condition on any two-point K, whereas F=id passes. Strictness implies the weak condition because the pairing for equal inputs is zero. Empty and singleton domains make the relevant comparisons trivial; this is legitimate and does not prove two distinct equilibria coincide without first placing them in K. On an empty state type there is only one coordinate vector, so there are no distinct pairs. No derivative, integral, division, L-infinity duality, compact-support boundary claim or L1 compactness argument occurs. This is a definition rather than a substituted uniqueness target. The note's old location outside Spec is stale; the generated Spec location is current.


## Mechanical warnings and scope of this audit

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this declaration and no argument-free Prop warning in its closure. Its two failures concern stale generated book editions; its five task-status warnings concern other papers. These do not certify or refute this statement. The relevant definition closure was inspected directly. No other comparison, seeded-answer fixture, audit-record command, or git-writing command was used. This is a fidelity audit, not a new build or proof-check receipt.
