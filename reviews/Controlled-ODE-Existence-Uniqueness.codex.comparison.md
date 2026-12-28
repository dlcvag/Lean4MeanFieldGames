# Controlled ODE Existence Uniqueness — fidelity comparison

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

Lines 66–72 assert that each pair $(x,v)$ has one such trajectory on the entire half-line. Uniqueness compares paths for the same state, drift and control at each forward time. The trajectory may depend on all those data. No terminal time or prescribed time regularity of the control occurs.

## Comparison with the note and both targets

Items 1–3 in `vault/PDEBase/Control/Controlled-ODE-Existence-Uniqueness.md:15–25` give global forward existence, a time estimate and forward uniqueness for the same initial state and control. The declarations at `lean/PDEBase/Control/ControlledODEExistence.lean:129–135,224–235` and `Challenges/PDEBase/Control/ControlledODEExistence.lean:39–45,54–65` have the same hypotheses and conclusions. The first target gives item 1. The second uses a single witness for all three items. Its estimate comes from Chapter 2, lines 76–79. Neither statement assumes a solution.

Rows marked “both” occur in each target, with the ambient instances at lines 52–54 of the solution and 25–27 of the challenge. All type classes here come from Mathlib. No project bundle occurs.

| Binder or hypothesis | Classification |
|---|---|
| Both, `n : ℕ` | source |
| Both, `V : Type*` | source |
| Both, `MetricSpace V` | source |
| Both, `CompactSpace V` | source |
| Both, `MeasurableSpace V` | typing (supplies the sigma-algebra for a measurable control) |
| Both, `BorelSpace V` | standing (Borel sets of the metric control space) |
| Both, `b`, drift | source |
| Both, `C : ℝ`, uniform constant | source |
| Both, `v`, fixed control | source |
| Both, `hb_cont`, joint continuity of the uncurried drift | source |
| Both, `hb_bound`, uniform speed bound | source |
| Both, `z` in the bound | source |
| Both, `a` in the bound | source |
| Both, `hb_lip`, uniform Lipschitz bound in state | source |
| Both, `z₁` in the Lipschitz bound | source |
| Both, `z₂` in the Lipschitz bound | source |
| Both, `a` in the Lipschitz bound | source |
| Both, `hv : Measurable v` | source (time measurability convention discussed below) |
| Both, explicit `x`, arbitrary starting state | source |
| Both, existential `y`, one path for all forward times | source |
| Both, continuity of the witness on the closed half-line | standing (consequence of the source integral equation) |
| Both, `t` in the witness equation | source |
| Both, `0 ≤ t` in that equation | source |
| Both, `τ` in that integral | source |
| Second, `t` in the speed estimate | source |
| Second, `s` in the speed estimate | source |
| Second, `0 ≤ t` in the estimate | source |
| Second, `0 ≤ s` in the estimate | source |
| Second, `z`, arbitrary comparison curve | source |
| Second, continuity of `z` on the closed half-line | standing (every source solution has it) |
| Second, comparison equation for `z` | source |
| Second, `t` in the comparison equation | source |
| Second, `0 ≤ t` in that equation | source |
| Second, `τ` in the comparison integral | source |
| Second, `t` at which equality is concluded | source |
| Second, `0 ≤ t` at which equality is concluded | source |

**Control domain and measurability.** A half-line control extends by composing with the continuous map $t\mapsto\max(t,0)$ into the half-line. Its values on negative times do not affect the equations. Tran's line 63 leaves the time sigma-algebra implicit. The note explicitly gives the Borel structure on $V$ and leaves the time convention implicit too. Lean's `Measurable v` means Borel measurable on real time. If the source uses Lebesgue-measurable controls, the pointwise distinction is real: the indicator of a non-Borel subset of a null Cantor set is Lebesgue measurable. Nevertheless every such control into a compact metric space has a Borel version equal to it almost everywhere. Indeed, approximate it by measurable simple maps into a countable dense subset, replace the countably many preimage sets by Borel versions and take the pointwise limit wherever it exists, using $v(0)$ elsewhere. For every curve, the two composed velocities then agree away from the same null set. Every integral identity for every endpoint, and hence the entire existence and uniqueness conclusion for the given control, transfers. The note's extension argument at line 39 addresses the time domain; the representative argument supplies the additional equivalence for completed Lebesgue time.

**Witness and constants.** The witness depends on $b,v,x$ and the ambient spaces. The witness is chosen before the comparison curve and all endpoint quantifiers. Its restriction is unique, so the selected speed-bound certificate cannot alter the forward path. The time Lipschitz constant is the given drift bound, uniform in control, data and time. Agreement is pointwise at every forward time, including zero, and places no constraint on negative-time values. With a genuine integrable velocity its primitive is continuous, so the comparison includes every source solution.

**Integrability and endpoints.** For either continuous curve and $T\ge0$ the paired state and control are measurable on $(0,T]$. The composition with the continuous drift is measurable there and its norm is bounded on an interval of finite length. This is precisely `intervalIntegrable_controlled_rhs` at `lean/PDEBase/Control/ControlledODE.lean:36–59`. Neither the witness equation nor the uniqueness test can use the zero default of a nonintegrable integrand. At zero the equation gives $y(0)=x$. With any supplied control, evaluating the bound at $v(0)$ forces $C\ge0$. The added case $C=0$ forces zero drift and constant forward trajectories. An empty control space admits no such $v$.

For example $V$ a singleton, one spatial dimension, $b=1$, $C=1$ gives $y(t)=x+t$ on the half-line and attains the time bound. Picard iterates from $x$ converge uniformly on bounded time intervals by the successive bounds $(Ct)^k/k!$ for $k\ge1$. Dominated convergence gives the integral identity, and the integral Grönwall estimate with equal starting points gives uniqueness. The mathematical Statement and both targets thus cover the printed assertion and its time estimate. No totalized derivative, zero division, duality, compact-support or weak compactness assumption enters.

The `mfg.py coherence` check printed no statement warnings. It exited 1 because `docs/ledger.csv` was stale and separately reported 436 upstream declarations without notes across the project. The `mfg.py audit-form` check passed for this comparison.

Verdict: PASS
