Verdict: PASS

# Audit Comparison: Heat-Backwards-Uniqueness-Torus

- **Note:** `vault/PDEBase/Parabolic/Heat-Backwards-Uniqueness-Torus.md`
- **Lean declaration:** `PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness`
- **Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniquenessTorus` (`Challenges/PDEBase/Parabolic/EnergyUniquenessTorus.lean:39-47`), using `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` (`lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60`)
- **Fingerprint:** `01d3205aa434ce0338e1e368518ca633ab4c92713f01477d3fd212d1cba7054f`
- **Source:** Project lemma (`project-lemma` tag in front matter; no printed source). Background analogue: Evans (2010), *Partial Differential Equations*, 2nd ed., §2.3.4, Theorem 11, printed pp. 62–65 (`literature/books/foundations/Evans2010.pdf`).

## Source Reconstruction

In Evans (2010), §2.3.4, Theorem 11 (printed pp. 64–65) is proved on a bounded open set $U \subset \mathbb{R}^n$ with $C^1$ boundary and homogeneous lateral Dirichlet boundary conditions $u = \tilde{u} = g$ on $\partial U \times [0, T]$. Evans does not print a periodic / torus version of Theorem 11. The note carries the `project-lemma` tag in its front matter, and its Fidelity section states plainly that no source prints this result and that Evans is background only (`plan.md` section 7, 22 November 2026 ruling).

## Proof Sketch (`project-lemma` verification)

Let $w = u - v$. By linearity, $w$ satisfies `ClassicalSolution 0 1 T (fun _ _ => 0)` (in $C^2_1([0, T] \times [0, 1])$ with $w_t - w_{xx} = 0$ on $(0, T) \times (0, 1)$), $w(T, x) = 0$ for all $x \in [0, 1]$, and for each $t \in [0, T]$ both $w(t, \cdot)$ and $w_x(t, \cdot)$ are $1$-periodic on $\mathbb{R}$. In particular, for all $r \in [0, T]$, $w(r, 1) = w(r, 0)$ and $w_x(r, 1) = w_x(r, 0)$.

Consider the reflected-time pairing
$$p(s) = \int_0^1 w(s, x) w(T - s, x)\,dx \qquad (s \in [0, T]).$$
Continuity of $w$ and $w_t$ on $[0, T] \times [0, 1]$ justifies differentiating under the integral sign on $(0, T)$:
$$p'(s) = \int_0^1 \bigl(w_t(s, x) w(T - s, x) - w(s, x) w_t(T - s, x)\bigr)\,dx.$$
Since $w_t = w_{xx}$ on $(0, T) \times (0, 1)$ and both sides are continuous on $[0, T] \times [0, 1]$, $w_t(r, x) = w_{xx}(r, x)$ for all $r \in (0, T)$ and $x \in [0, 1]$. Integrating by parts in $x$ on $[0, 1]$, the boundary terms
$$\bigl[w_x(s, x) w(T - s, x)\bigr]_0^1 \qquad \text{and} \qquad \bigl[w(s, x) w_x(T - s, x)\bigr]_0^1$$
vanish by $1$-periodicity of $w$ and $w_x$, while the remaining gradient integrals cancel, leaving $p'(s) = 0$ for all $s \in (0, T)$. Hence $p(T/2) = p(0) = \int_0^1 w(0, x) w(T, x)\,dx = 0$. Since $p(T/2) = \int_0^1 w(T/2, x)^2\,dx$ and $w(T/2, \cdot)$ is continuous on $[0, 1]$, we have $w(T/2, y) = 0$ for all $y \in [0, 1]$. Iterating this halving step on $[0, T/2^k]$ yields $w(T/2^k, y) = 0$ for every $k \ge 0$, and continuity gives $w(0, y) = 0$ on $[0, 1]$.

Applying forward periodic energy monotonicity ($e(t) = \int_0^1 w(t, x)^2\,dx$, $e'(t) = 2[w w_x]_0^1 - 2\int_0^1 w_x(t, x)^2\,dx = -2\int_0^1 w_x(t, x)^2\,dx \le 0$, $e(0) = 0$) gives $w(t, y) = 0$ for all $t \in [0, T]$ and $y \in [0, 1]$. Finally, for any $x \in \mathbb{R}$, setting $y = x - \lfloor x \rfloor \in [0, 1)$ and using $1$-periodicity of `u.value t` and `v.value t` on $\mathbb{R}$ gives $u(t, x) = u(t, y) = v(t, y) = v(t, x)$.

## Comparison

1. **Project-lemma compliance (`plan.md` section 7, 22 November 2026 ruling):**
   - Front matter carries `project-lemma`; Fidelity states plainly that no source prints this result and that Evans is background only; Title, Statement, and Fidelity match; and the proof sketch above verifies the statement as written.
2. **Note against Lean:**
   - Every binder, quantifier, and every field of `ClassicalSolution 0 1 T (fun _ _ => 0)` matches `Challenges/PDEBase/Parabolic/EnergyUniquenessTorus.lean:39-47` and `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60` verbatim.
   - As Fidelity explicitly notes, `ClassicalSolution 0 1 T (fun _ _ => 0)` ties `dx` to the spatial derivative on $(0, 1)$ (and by continuity at $0$ and $1$), whereas `hu` and `hv` assert `Function.Periodic (u.dx t) 1` on all of $\mathbb{R}$; any genuine $1$-periodic $C^2_1$ function on $\mathbb{R}$ satisfies this via its actual spatial derivative everywhere on $\mathbb{R}$. Meanwhile, `Function.Periodic (u.value t) 1` on $\mathbb{R}$ is genuinely required for the conclusion $\forall x \in \mathbb{R}, u(t, x) = v(t, x)$.
3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** Pointwise equality `u.value t x = v.value t x` with no existential constants or witnesses.
   - **Vacuity:** Witnessed by `zeroSolution 0 1 T` and nontrivial $1$-periodic homogeneous solutions such as $u(t, x) = v(t, x) = e^{-4\pi^2 t}\cos(2\pi x)$.
   - **Junk values:** Derivatives use `HasDerivAt` rather than `fderiv`; no integrals, suprema, infima, or divisions appear.
4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Heat-Backwards-Uniqueness-Torus`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{T : ℝ}` | ruled (plan.md section 7) | Terminal time $T$ for the unprinted periodic project lemma (22 November 2026 ruling). |
| `(hT : 0 < T)` | ruled (plan.md section 7) | Positivity $T > 0$ (part of the project lemma). |
| `(u v : ClassicalSolution 0 1 T (fun _ _ => 0))` | ruled (plan.md section 7) | Two homogeneous solutions on $[0, T] \times [0, 1]$ in $C^2_1$ (`docs/SPEC_CHANGES.md`, 1 December 2026; project-lemma ruling, 22 November 2026). |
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
| `ClassicalSolution.equation` (for `u`, `v`, with `f = 0`) | ruled (plan.md section 7) | Homogeneous heat equation $u_t - u_{xx} = 0$ on $(0, T) \times (0, 1)$ (project lemma). |
| `(hu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u.value t) 1 ∧ Function.Periodic (u.dx t) 1)` | ruled (plan.md section 7) | Spatial $1$-periodicity of `u.value` and `u.dx` on $\mathbb{R}$ for $t \in [0, T]$ (project lemma). |
| `(hv : ∀ t ∈ Set.Icc 0 T, Function.Periodic (v.value t) 1 ∧ Function.Periodic (v.dx t) 1)` | ruled (plan.md section 7) | Spatial $1$-periodicity of `v.value` and `v.dx` on $\mathbb{R}$ for $t \in [0, T]$ (project lemma). |
| `(hterminal : ∀ x ∈ Set.Icc 0 1, u.value T x = v.value T x)` | ruled (plan.md section 7) | Terminal equality at $t = T$ on the period cell $[0, 1]$ (project lemma). |
| `(t : ℝ)` and `t ∈ Set.Icc 0 T` | ruled (plan.md section 7) | Time variable for the uniqueness conclusion on $[0, T] \times \mathbb{R}$ (project lemma). |
