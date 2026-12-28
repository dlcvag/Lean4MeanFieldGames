# Controlled Trajectory — fidelity comparison

## Source premises and quantifiers

Tran, Chapter 2, §2.1, `literature/books/Tran2021/chapter2-HJ.tex:43–72`.
Fix Euclidean state space $\mathbb R^n$ and a compact metric control space $V$.
The drift $b:\mathbb R^n\times V\to\mathbb R^n$ is jointly continuous. Some
$C>0$ bounds its norm at every state and control and bounds its Lipschitz
constant in the state uniformly over controls. For every measurable
$v:[0,\infty)\to V$ and every initial state $x$, the solution is a path on
the same half-line. Its equation is $y(t)=x+\int_0^t b(y(s),v(s))\,ds$
at every $t\ge0$. The measurable control need not be continuous. Only
forward time enters. The finite-time integrals must exist in the
ordinary mathematical sense.

Lines 45–50 give the initial condition and differential equation. Lines 69–72 specify their integral meaning, including the initial time. This tests a proposed path for fixed data and does not choose a particular solution.

## Predicate and binder check

The Statement at `vault/PDEBase/Control/Controlled-Trajectory.md:14–24` gives the three conjuncts in `lean/PDEBase/Spec/Control/DiscountedValue.lean:32–37`, in order. There is no challenge for this definition. The relocation is recorded in `docs/SPEC_CHANGES.md:771–786`.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, state dimension | source |
| `V : Type*`, the carrier of control values | ruled (plan.md section 14, The setting). No topology on this carrier enters the integral test. |
| `b`, the curried drift | source |
| `x`, the initial state | source |
| `v`, the given control as a total function of real time | source |
| `y`, the candidate path as a total function of real time | source |
| `ContinuousOn y (Ici 0)` | standing (consequence of the integral identity for genuine locally integrable velocity) |
| Integrability clause, each real endpoint `t` | source |
| Integrability clause, `0 ≤ t` | source |
| `IntervalIntegrable` of the velocity from zero to that endpoint | standing (existence of the ordinary integral in the source) |
| Integrability integrand argument `τ` | source |
| Equation clause, each real endpoint `t` | source |
| Equation clause, `0 ≤ t` | source |
| Equation at that endpoint | source |
| Integration variable `τ` in the equation | source |

**Body — PASS.** On each compact forward interval, the primitive of an integrable Euclidean velocity is absolutely continuous. Thus the source identity entails the first conjunct and the ODE almost everywhere. At zero the integral vanishes and the identity imposes the initial condition. Explicit interval integrability prevents a divergent or nonmeasurable velocity from satisfying the equation via Lean's zero integral.

**Carrier — PASS.** The state is exactly Euclidean, including the harmless singleton in dimension zero. Any control or path on the half-line extends to real time by composition with the positive part. Restriction of a total function recovers precisely the data the source uses. The generalization to any set of control values is valid because the test uses only the composed Euclidean velocity. Measurability of the control and the hypotheses on its drift are imposed by applications, as explained at lines 28 and 36–40 of the note.

**Representatives — PASS.** No quotient occurs. Changing either total function at negative times preserves the predicate. Changing the control on a null set also preserves integrability and each integral. The state is evaluated pointwise at every forward endpoint, as in the source. Two continuous states agreeing almost everywhere on the half-line agree everywhere there.

**Characterization — PASS.** Every path satisfying the predicate satisfies Tran's integral equation with genuine integrals. Conversely a source solution has those integrals on every compact interval, hence is continuous and satisfies every conjunct. This works for each admissible control and gives the predicate used to form the discounted value.

**Arbitrary choices — PASS.** The predicate evaluates the supplied curve. No solution selector, basis-dependent coordinate convention or default extension occurs.

With one control value and zero drift, the constant path at any initial state satisfies all three conditions. A different forward starting point fails the equation at zero. There is no division, totalized derivative, compact-support condition, duality claim or compactness inference. The three clauses read directly as conditions on an integral solution.

The `mfg.py coherence` check printed no statement warnings. It exited 1 because `docs/ledger.csv` was stale and separately reported 436 upstream declarations without notes across the project. The `mfg.py audit-form` check passed for this comparison.

Verdict: PASS
