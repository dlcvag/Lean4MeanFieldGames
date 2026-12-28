# Report: HEAT-BLOWUP-INTERVAL

## What was stated and proved

All three results were stated in `docs/proposals/HEAT-BLOWUP-INTERVAL.md` and proved in `lean/PDEBase/Parabolic/SemilinearBlowUp.lean` (namespace `PDEBase.Parabolic`), with exact matching signatures and zero `sorry`:

1. **`PDEBase.Parabolic.riccati_blowup_time_lt`** (`Riccati-Blowup-Time-Bound`):
   For $T \ge 0$, $\lambda > 0$, $c > 0$, if $\eta$ is continuous on $[0, T]$ and differentiable on $(0, T)$ with $\eta'(t) \ge -\lambda \eta(t) + c \eta(t)^2$ and $c \eta(0) > \lambda$, then
   $$T < \frac{1}{\lambda} \log\!\left(\frac{c \eta(0)}{c \eta(0) - \lambda}\right).$$
   (Evans, §9.4.1, proof of Theorem 1, inequality (5), printed pp. 548–549.)

2. **`PDEBase.Parabolic.semilinear_heat_blowup_time_lt`** (`Semilinear-Heat-Blowup-Time-Bound`):
   On $(0, \pi)$ (first Dirichlet eigenfunction $w_1(x) = \frac{1}{2}\sin x$, $\lambda_1 = 1$, threshold $\int_0^\pi g(x)\sin x\,dx > 2$), any classical solution of $u_t - u_{xx} = u^2$ on $[0, T] \times [0, \pi]$ with zero Dirichlet boundary values at $0$ and $\pi$ and initial datum $g$ satisfies
   $$T < \log\!\left(\frac{I}{I - 2}\right), \qquad I = \int_0^\pi g(x)\sin x\,dx.$$
   (Evans, §9.4.1, Theorem 1 and existence-time bound, printed pp. 548–549, specialized to $U = (0, \pi)$.)

3. **`PDEBase.Parabolic.semilinear_heat_no_global_solution_interval`** (`Semilinear-Heat-No-Global-Solution-Interval`):
   If $\int_0^\pi g(x)\sin x\,dx > 2$, then there cannot exist a classical solution of $u_t - u_{xx} = u^2$ on $[0, T] \times [0, \pi]$ with zero Dirichlet boundary values and initial datum $g$ for all $T > 0$.

## What Mathlib / the library already had

- Mathlib did not have the Riccati blow-up inequality or Kaplan eigenfunction blow-up; the ODE proof uses Mathlib's `monotoneOn_of_deriv_nonneg` and `Real.log_lt_log`.
- `PDEBase.Parabolic.EnergyUniqueness` already provided `continuousOn_slice`, `continuousOn_intervalIntegral`, and `hasDerivAt_intervalIntegral`, which were reused directly.

## Differences from Evans

- Specialized from a general bounded smooth domain $U \subset \mathbb{R}^n$ to $U = (0, \pi)$ as specified in the task and Section 14 of `plan.md`.
- Nonnegativity of $g$ and $u$ is not required for the quadratic nonlinearity $u^2$ (both weighted Cauchy–Schwarz and monotonicity of $\xi(t) = e^t \eta(t)$ hold for arbitrary real-valued solutions), so omitting the sign hypothesis strictly strengthens the nonexistence and existence-time bounds (and in particular rules out nonnegative solutions).

## New definitions / left out / uncertainties

- **New definitions:** None (all public signatures use Mathlib types only).
- **Left out:** None.
- **Checks run:**
  - `lake build PDEBase.Parabolic.SemilinearBlowUp check_axioms` — passed with zero style warnings.
  - `lake exe check_axioms PDEBase.Parabolic.SemilinearBlowUp` — `check_axioms: OK (91 declarations)`.
  - `python3 tools/mfg.py check` — passed (`check_replay: OK`, `check_axioms: OK`, `coherence: 456 notes, 0 problems`).
- **Uncertainties:** None.
