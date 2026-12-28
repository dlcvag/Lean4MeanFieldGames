# Controlled ODE Trajectory Estimates — fidelity comparison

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

Lines 76–85 assert (a) the time difference estimate $|y(t)-y(s)|\le C|t-s|$ for all $t,s\ge0$, and (b) for every second initial state $z$ and the same control, $|y_x(t)-y_z(t)|\le e^{Ct}|x-z|$ for all $t>0$. Lines 91–105 use the speed bound in (a) and the state Lipschitz constant in (b). Neither constant depends on the control, initial points or times. At zero (b) holds by the initial conditions.

## Comparison with the note and targets

Parts (a) and (b) of `vault/PDEBase/Control/Controlled-ODE-Trajectory-Estimates.md:15–25` match the two signatures at `Challenges/PDEBase/Control/ControlledODE.lean:27–36,43–58` and `lean/PDEBase/Control/ControlledODE.lean:65–74,87–101`. The note describes the dropped hypotheses and the additional endpoint at lines 35–43. The targets use raw Euclidean curves and their integral identities. No project structure or bundled field enters.

| Binder or hypothesis | Classification |
|---|---|
| Both, `n : ℕ` | source |
| Both, `V : Type*`, space of control values | ruled (plan.md section 14, The setting). Once actual velocities are integrable, the estimates use no structure on the control space. |
| Both, `b`, drift | source |
| Both, `C : ℝ`, the same constant in the input and output bounds | source |
| Both, `hb_bound`, uniform speed bound | standing |
| Both, state `z` in the speed bound | standing |
| Both, control value `a` in the speed bound | standing |
| Both, `v`, a fixed control | source |
| Both, initial point `x` | source |
| (a), `y`, trajectory from `x` | source |
| (a), `hy_int`, interval integrability along `y` | standing (genuine integral in the source solution identity) |
| (a), `t` in `hy_int` | source |
| (a), `0 ≤ t` in `hy_int` | source |
| (a), `τ` in `hy_int` | source |
| (a), `hy_eq`, integral identity for `y` | source |
| (a), `t` in `hy_eq` | source |
| (a), `0 ≤ t` in `hy_eq` | source |
| (a), `τ` in `hy_eq` | source |
| (a), endpoint `t` | source |
| (a), endpoint `s` | source |
| (a), `ht : 0 ≤ t` | source |
| (a), `hs : 0 ≤ s` | source |
| (b), `hC : 0 ≤ C` | standing (follows from Tran's positive bound, also from the speed bound at the given control) |
| (b), `hb_lip`, uniform Lipschitz bound in the state | standing |
| (b), `z₁` in `hb_lip` | standing |
| (b), `z₂` in `hb_lip` | standing |
| (b), `a` in `hb_lip` | standing |
| (b), second initial point `z` | source |
| (b), `yx`, trajectory from `x` | source |
| (b), `yz`, trajectory from `z` | source |
| (b), `hyx_int`, interval integrability along `yx` | standing (genuine source integral) |
| (b), `t` in `hyx_int` | source |
| (b), `0 ≤ t` in `hyx_int` | source |
| (b), `τ` in `hyx_int` | source |
| (b), `hyz_int`, interval integrability along `yz` | standing (genuine source integral) |
| (b), `t` in `hyz_int` | source |
| (b), `0 ≤ t` in `hyz_int` | source |
| (b), `τ` in `hyz_int` | source |
| (b), `hyx_eq`, identity for `yx` with control `v` | source |
| (b), `t` in `hyx_eq` | source |
| (b), `0 ≤ t` in `hyx_eq` | source |
| (b), `τ` in `hyx_eq` | source |
| (b), `hyz_eq`, identity for `yz` with the same control `v` | source |
| (b), `t` in `hyz_eq` | source |
| (b), `0 ≤ t` in `hyz_eq` | source |
| (b), `τ` in `hyz_eq` | source |
| (b), endpoint `t` | source |
| (b), `ht : 0 ≤ t` | ruled (plan.md section 14, The setting). At the additional endpoint the bound is equality by both initial conditions. |

**Why the generalization works.** Subtract the two identities for $y$ at $s$ and $t$. Genuine local integrability gives additivity on adjacent intervals and reversal when $t<s$. Bounding the norm of the remaining integral by $C$ times the interval length proves (a) in either order. It gives continuity for either trajectory in (b). Subtract their identities at the same time and apply the state Lipschitz bound at the common value $v(r)$. The continuous function $w(r)=\|y_x(r)-y_z(r)\|$ satisfies $w(t)\le\|x-z\|+C\int_0^t w(r)\,dr$. Integral Grönwall gives the stated exponential. This proof covers all integrable velocities with the stated bounds. Compactness and topology of $V$, joint continuity of $b$, and measurability of $v$ are immaterial once integrability along the given paths is supplied. Under the printed hypotheses, integrability for a continuous path follows from boundedness and measurability on finite intervals. Conditions on negative-time extensions are immaterial. This formulation serves the uniqueness and value regularity applications cited at line 29 of the note.

**Constants and boundary cases.** Neither conclusion chooses a witness. Both hold for every choice of the given trajectories. The same fixed $C$ works independently of both initial states, the control, the paths and the times. Equal times in (a) give $0\le0$. At zero in (b), both initial conditions give equality. Equal starting points give uniqueness on the entire half-line. Evaluating the speed bound at $v(0)$ gives $C\ge0$, including for (a). If $C=0$, both trajectories are constant. With $n=1$, one control value, $C=1$, $b=1$ and $y_x(t)=x+t$, every hypothesis holds and (a) is sharp.

All displayed interval integrals have explicit integrability assumptions. The source proof's derivative bound at line 96 is needed only almost everywhere for a measurable control. The integral formulation avoids any appeal to a derivative at a point of nondifferentiability. There is no division or compact support, duality or weak-convergence inference. The Euclidean norm and the exponential factor express both claims of the lemma directly. The `mfg.py coherence` check printed no statement warnings. It exited 1 because `docs/ledger.csv` was stale and separately reported 436 upstream declarations without notes across the project. The `mfg.py audit-form` check passed for this comparison.

Verdict: PASS
