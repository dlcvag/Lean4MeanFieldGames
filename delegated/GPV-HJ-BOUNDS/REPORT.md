# Report: GPV-HJ-BOUNDS

## Finding: task description mismatch and existing coverage in `PDEBase.Control`

Reading `GomesPimentelVoskanyan2016.pdf` (printed pp. 20–22, PDF pp. 20–22; PDF offset = 0) and `paper_registry/inventory/GomesPimentelVoskanyan2016-classified.csv` reveals that **Propositions 3.2, 3.3, and 3.4 are not maximum-principle bounds for classical Hamilton–Jacobi solutions on the torus**:

- **Proposition 3.2 (Section 3.2.1, printed p. 20):** Existence of a minimizer $\mathbf{x} \in W^{1,2}([t, T])$ for the deterministic optimal control problem (3.9),
  $$u(x, t) = \inf_{\mathbf{x}} \int_t^T \left(\frac{|\dot{\mathbf{x}}(s)|^2}{2} - V(\mathbf{x}(s))\right) ds + u_T(\mathbf{x}(T)).$$
- **Proposition 3.3 (Section 3.2.1, printed p. 21):** $C^2$ regularity, Euler–Lagrange equation $\ddot{\mathbf{x}} + D_x V(\mathbf{x}) = 0$, and Hamiltonian dynamics $\dot{\mathbf{p}} = D_x H(\mathbf{p}, \mathbf{x})$, $\dot{\mathbf{x}} = -D_p H(\mathbf{p}, \mathbf{x})$ for a $W^{1,2}([t, T])$ minimizer of (3.9).
- **Proposition 3.4 (Section 3.2.2, printed p. 22):** Dynamic programming principle for the value function (3.9).

The task title (*"Bounds for Hamilton–Jacobi equations by the maximum principle"*) and notes (pointing to `TorusModel.lean`, `WeakMaximumPrinciple.lean`, and `SecondOrderTest.lean`) appear to have been generated assuming Propositions 3.2–3.4 continued Section 3.1 (Proposition 3.1, Comparison principle, p. 19), whereas Section 3.2 begins immediately on p. 20 with deterministic control theory (and `GomesPimentelVoskanyan2016-classified.csv` classifies all three under `Control`).

## What the library already has

All three propositions are already covered in much greater generality in `lean/PDEBase/Control/` (for general Tonelli Lagrangians on $\mathbb{R}^d$):

1. **Proposition 3.2 (p. 20 — Tonelli existence of minimizers):**
   Already proved in `lean/PDEBase/Control/TonelliExistence.lean` as `PDEBase.Control.exists_minimizer`.
2. **Proposition 3.3 (p. 21 — Euler–Lagrange equation, momentum, and Hamiltonian ODEs):**
   - Weak Euler–Lagrange equation and Lipschitz momentum via the du Bois-Reymond lemma for $W^{1,r}$ minimizers: `lean/PDEBase/Control/FirstVariation.lean` (`PDEBase.Control.euler_lagrange_weak`, `PDEBase.Control.momentum_exists`).
   - Classical $C^2$ Euler–Lagrange system and Hamiltonian ODEs: `lean/PDEBase/Control/EulerLagrange.lean` (`PDEBase.Control.euler_lagrange_equations`, `PDEBase.Control.hamiltons_ode`).
   - (Note: the quadratic-Lagrangian bootstrap from $W^{1,2}$ minimizer to $C^2$ trajectory specifically for $L(x, v) = \frac{1}{2}|v|^2 - V(x)$ with $V \in C^1$ follows from `momentum_exists` since $p = -\dot{\mathbf{x}}$ is continuous and hence $C^1$; if a dedicated quadratic specialization in `PDEBase.Control` is wanted, it belongs under `PDEBase/Control/` rather than `PDEBase/HamiltonJacobi/ClassicalBounds.lean`.)
3. **Proposition 3.4 (p. 22 — Dynamic programming principle):**
   Already proved in `lean/PDEBase/Control/DynamicProgramming.lean` as `PDEBase.Control.value_dpp`.

## Action taken

Following the task rules (*"If it exists, the target is a thin restatement, or is dropped with a line in the report saying where it is"* and *"Don't create a file for a result you leave out"*):

- Dropped all three results from `lean/PDEBase/HamiltonJacobi/ClassicalBounds.lean`.
- Created neither `lean/PDEBase/HamiltonJacobi/ClassicalBounds.lean` nor `docs/proposals/GPV-HJ-BOUNDS.md`.
- No new definitions were introduced, and no Lean builds were required since no Lean files were added or modified.
- **Recommendation for the owner:** Close `GPV-HJ-BOUNDS` (or replace it with a task targeting the actual maximum-principle / comparison bounds in GPV, e.g. §6.1 or §3.3–3.4, if that was the intent, or a thin `PDEBase/Control/` specialization of Proposition 3.3's $W^{1,2} \to C^2$ bootstrap if needed).
