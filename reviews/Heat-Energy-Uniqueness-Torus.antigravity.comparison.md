Verdict: PASS

# Audit Comparison: Heat-Energy-Uniqueness-Torus

- **Note:** `vault/PDEBase/Parabolic/Heat-Energy-Uniqueness-Torus.md`
- **Lean declaration:** `PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness`
- **Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniquenessTorus` (`Challenges/PDEBase/Parabolic/EnergyUniquenessTorus.lean:26-34`), using `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` (`lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60`)
- **Fingerprint:** `f38d2207f620e3ab20c9d9ab54e2e2b8429f50c3fdeb89449e42cecc0191ba9f`
- **Source:** Project lemma (`project-lemma` tag in front matter; no printed source). Background analogue: Evans (2010), *Partial Differential Equations*, 2nd ed., §2.3.4, Theorem 10, printed pp. 62–63 (`literature/books/foundations/Evans2010.pdf`).

## Source Reconstruction

In Evans (2010), §2.3.4, Theorem 10 (printed pp. 62–63) treats a bounded open set $U \subset \mathbb{R}^n$ with $C^1$ boundary and prescribed data on the parabolic boundary $\Gamma_T = (\overline{U} \times \{0\}) \cup (\partial U \times [0, T])$. Evans does not print a periodic / torus version of Theorem 10. The note carries the `project-lemma` tag in its front matter, and its Fidelity section states plainly that no source prints this result and that Evans is background only (`plan.md` section 7, 22 November 2026 ruling).

## Proof Sketch (`project-lemma` verification)

Let $w = u - v$. Because $u$ and $v$ lie in `ClassicalSolution 0 1 T f` (i.e. $C^2_1([0, T] \times [0, 1])$ with $u_t - u_{xx} = f$ and $v_t - v_{xx} = f$ on $(0, T) \times (0, 1)$), their difference $w$ lies in `ClassicalSolution 0 1 T (fun _ _ => 0)`, with $w(0, x) = 0$ for all $x \in [0, 1]$ and $1$-periodic `w.value t`, `w.dx t` on $\mathbb{R}$ for every $t \in [0, T]$. In particular, for every $t \in [0, T]$, $w(t, 1) = w(t, 0)$ and $w_x(t, 1) = w_x(t, 0)$.

Define the spatial $L^2$-energy on the period cell $[0, 1]$:
$$e(t) = \int_0^1 w(t, x)^2\,dx \qquad (t \in [0, T]).$$
Since $w$ and $w_t$ are continuous on $[0, T] \times [0, 1]$ and $\partial_t w(t, x) = w_t(t, x)$ for $(t, x) \in (0, T) \times [0, 1]$, $e$ is continuous on $[0, T]$ and differentiable on $(0, T)$ with
$$e'(t) = 2\int_0^1 w(t, x) w_t(t, x)\,dx.$$
Since $w_t = w_{xx}$ on $(0, T) \times (0, 1)$ and both sides are continuous on $[0, T] \times [0, 1]$, we have $w_t(t, x) = w_{xx}(t, x)$ for all $(t, x) \in (0, T) \times [0, 1]$. Integrating by parts in $x$ on $[0, 1]$ yields
$$e'(t) = 2\bigl(w(t, 1) w_x(t, 1) - w(t, 0) w_x(t, 0)\bigr) - 2\int_0^1 w_x(t, x)^2\,dx = -2\int_0^1 w_x(t, x)^2\,dx \le 0,$$
where the boundary terms cancel by $1$-periodicity of $w(t, \cdot)$ and $w_x(t, \cdot)$. Therefore $e$ is nonincreasing on $[0, T]$, so $0 \le e(t) \le e(0) = \int_0^1 w(0, x)^2\,dx = 0$ for every $t \in [0, T]$. By continuity of $w(t, \cdot)$ on $[0, 1]$, $w(t, y) = 0$ for all $t \in [0, T]$ and $y \in [0, 1]$. Finally, for any $x \in \mathbb{R}$, setting $y = x - \lfloor x \rfloor \in [0, 1)$ and using $1$-periodicity of `u.value t` and `v.value t` on $\mathbb{R}$ gives $u(t, x) = u(t, y) = v(t, y) = v(t, x)$.

## Comparison

1. **Project-lemma compliance (`plan.md` section 7, 22 November 2026 ruling):**
   - Front matter carries `project-lemma`; Fidelity states plainly that no source prints this result and that Evans is background only; Title, Statement, and Fidelity agree; and the proof sketch above verifies the statement as written.
2. **Note against Lean:**
   - Every binder, quantifier, and every field of `ClassicalSolution 0 1 T f` matches `Challenges/PDEBase/Parabolic/EnergyUniquenessTorus.lean:26-34` and `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60` verbatim.
   - As Fidelity explicitly explains, `ClassicalSolution 0 1 T f` ties `dx` to the spatial derivative on $(0, 1)$ (and by continuity at $0$ and $1$), whereas `hu` and `hv` assume `Function.Periodic (u.dx t) 1` on all of $\mathbb{R}$; any genuine $1$-periodic $C^2_1$ lift on $\mathbb{R}$ satisfies this via its actual spatial derivative on $\mathbb{R}$. Meanwhile, `Function.Periodic (u.value t) 1` on $\mathbb{R}$ is genuinely used to extend equality from $[0, 1]$ to every $x \in \mathbb{R}$.
3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** Pointwise equality `u.value t x = v.value t x` with no existential constants or witnesses.
   - **Vacuity:** Witnessed by `zeroSolution 0 1 T` (for $f = 0$) and by smooth $1$-periodic homogeneous solutions such as $u(t, x) = v(t, x) = e^{-4\pi^2 t}\cos(2\pi x)$.
   - **Junk values:** Derivatives use `HasDerivAt` rather than `fderiv`; no integrals, suprema, infima, or divisions appear.
4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Heat-Energy-Uniqueness-Torus`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{T : ℝ}` | ruled (plan.md section 7) | Terminal time $T$ for the unprinted periodic project lemma (22 November 2026 ruling). |
| `(hT : 0 < T)` | ruled (plan.md section 7) | Positivity $T > 0$ (part of the project lemma). |
| `{f : ℝ → ℝ → ℝ}` | ruled (plan.md section 7) | Forcing term $f$ (part of the project lemma). |
| `(u v : ClassicalSolution 0 1 T f)` | ruled (plan.md section 7) | Two solutions on $[0, T] \times [0, 1]$ in $C^2_1$ (`docs/SPEC_CHANGES.md`, 1 December 2026; project-lemma ruling, 22 November 2026). |
| `ClassicalSolution.value` (for `u`, `v`) | ruled (plan.md section 7) | Real-valued solution $(t, x) \mapsto u(t, x)$ on $\mathbb{R} \times \mathbb{R}$. |
| `ClassicalSolution.dx` (for `u`, `v`) | typing | Witness function for first spatial derivative $u_x$. |
| `ClassicalSolution.dxx` (for `u`, `v`) | typing | Witness function for second spatial derivative $u_{xx}$. |
| `ClassicalSolution.dt` (for `u`, `v`) | typing | Witness function for time derivative $u_t$. |
| `ClassicalSolution.cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u$ on $[0, T] \times [0, 1]$ ($C^2_1$ ruling of 1 December 2026; project-lemma under `plan.md` section 7). |
| `ClassicalSolution.dx_cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u_x$ on $[0, T] \times [0, 1]$ ($C^2_1$ ruling of 1 December 2026). |
| `ClassicalSolution.dxx_cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u_{xx}$ on $[0, T] \times [0, 1]$ ($C^2_1$ ruling of 1 December 2026). |
| `ClassicalSolution.dt_cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u_t$ on $[0, T] \times [0, 1]$ ($C^2_1$ ruling of 1 December 2026). |
| `ClassicalSolution.has_dx` (for `u`, `v`) | ruled (plan.md section 7) | Links `dx` to $\partial_x u$ on $[0, T] \times (0, 1)$ (project lemma). |
| `ClassicalSolution.has_dxx` (for `u`, `v`) | ruled (plan.md section 7) | Links `dxx` to $\partial_x u_x$ on $[0, T] \times (0, 1)$ (project lemma). |
| `ClassicalSolution.has_dt` (for `u`, `v`) | ruled (plan.md section 7) | Links `dt` to $\partial_t u$ on $(0, T) \times [0, 1]$ (project lemma). |
| `ClassicalSolution.equation` (for `u`, `v`) | ruled (plan.md section 7) | Heat equation $u_t - u_{xx} = f$ on $(0, T) \times (0, 1)$ (project lemma). |
| `(hu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)` | ruled (plan.md section 7) | Spatial $1$-periodicity of `u.value` and `u.dx` on $\mathbb{R}$ for $t \in [0, T]$ (project lemma). |
| `(hv : ∀ t ∈ Set.Icc 0 T, Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)` | ruled (plan.md section 7) | Spatial $1$-periodicity of `v.value` and `v.dx` on $\mathbb{R}$ for $t \in [0, T]$ (project lemma). |
| `(hinitial : ∀ x ∈ Set.Icc 0 1, u.value 0 x = v.value 0 x)` | ruled (plan.md section 7) | Initial equality at $t = 0$ on the period cell $[0, 1]$ (project lemma). |
| `(t : ℝ)` and `t ∈ Set.Icc 0 T` | ruled (plan.md section 7) | Time variable for the uniqueness conclusion on $[0, T] \times \mathbb{R}$ (project lemma). |
