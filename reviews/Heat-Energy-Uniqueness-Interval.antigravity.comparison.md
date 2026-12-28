Verdict: PASS

# Audit Comparison: Heat-Energy-Uniqueness-Interval

- **Note:** `vault/PDEBase/Parabolic/Heat-Energy-Uniqueness-Interval.md`
- **Lean declaration:** `PDEBase.Parabolic.EnergyUniqueness.uniqueness`
- **Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniqueness` (`Challenges/PDEBase/Parabolic/EnergyUniqueness.lean:27-33`), using `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` (`lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60`)
- **Fingerprint:** `1dce7cf244ad8b8e8073781a83d20f4a0decd0a702438f0cd84f996561d4a7fc`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §2.3.4, Theorem 10, printed pp. 62–63 (`literature/books/foundations/Evans2010.pdf`).

## Source Reconstruction

In Evans (2010), §2.3.4 (printed pp. 62–63):
- **Standing assumptions (§2.3.4, p. 62):** $U \subset \mathbb{R}^n$ is open and bounded with $C^1$ boundary $\partial U$, terminal time $T > 0$, $U_T = U \times (0, T]$, and parabolic boundary $\Gamma_T = (\overline{U} \times \{0\}) \cup (\partial U \times [0, T])$.
- **Problem (40) (p. 62):** $u_t - \Delta u = f$ in $U_T$, with $u = g$ on $\Gamma_T$.
- **Theorem 10 (Uniqueness, p. 63):** There exists only one (at most one, as established by setting $w = u - \tilde{u}$ for two solutions) solution $u \in C^2_1(\overline{U}_T)$ of the initial/boundary-value problem (40).

## Comparison

1. **Source against note (stepping-stone restriction and fidelity):**
   - Evans states Theorem 10 on a bounded open set $U \subset \mathbb{R}^n$ with $C^1$ boundary; the Lean target restricts to a bounded one-dimensional interval $U = (a, b) \subset \mathbb{R}$. Under the owner's 22 November 2026 stepping-stone ruling (`plan.md` section 7), this restriction is valid because the title, Statement, and Fidelity section all disclose the bounded interval setting and state that it proves less than Evans's higher-dimensional theorem. (In passing, Fidelity informally refers to a "smooth boundary" in Evans's Theorem 10 whereas Evans p. 62 requires $\partial U$ to be $C^1$; this does not affect the 1D interval statement or its fidelity.)
   - `ClassicalSolution` requires $u, u_x, u_{xx}, u_t$ to be continuous on $[0, T] \times [a, b]$ (per `docs/SPEC_CHANGES.md`, 1 December 2026, replacing an earlier joint $C^2$ field), matching Evans's regularity class $C^2_1(\overline{U}_T)$ in Theorem 10.
   - Instead of fixing a single boundary datum $g$ on $\Gamma_T$ and stating "at most one solution", Lean takes two solutions $u, v$ with the same forcing $f$ and equal initial ($t = 0$, $x \in [a, b]$) and lateral ($t \in [0, T]$, $x \in \{a, b\}$) traces and concludes $u = v$ on $[0, T] \times [a, b]$. This is mathematically equivalent and asserts uniqueness only, not existence.
   - Imposing $u_t - u_{xx} = f$ on $(0, T) \times (a, b)$ rather than $(0, T] \times (a, b)$ is slightly weaker as a hypothesis (equivalent when $f$ is continuous on $[0, T] \times [a, b]$), so uniqueness under it is at least as strong; the energy proof $e(t) = \int_a^b (u - v)^2\,dx$ uses the PDE only on $(0, T)$ and still yields $u = v$ on $[0, T] \times [a, b]$ by continuity at $t = 0, T$.

2. **Note against Lean:**
   - Every parameter, quantifier, regularity condition, PDE condition, initial condition, lateral boundary condition, and conclusion domain in `Challenges/PDEBase/Parabolic/EnergyUniqueness.lean:27-33` and `ClassicalSolution` (`lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60`) matches the English Statement verbatim (including time-first coordinates `(t, x)`).
   - For $a < b$ and $0 < T$, uniform limits of difference quotients ensure that any $u \in C^2_1([0, T] \times [a, b])$ satisfies `has_dx`, `has_dxx` on $[0, T] \times (a, b)$ and `has_dt` on $(0, T) \times [a, b]$, so `ClassicalSolution` imposes no hidden extra regularity.

3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** Pointwise equality `u.value t x = v.value t x`; no existential constants or witnesses appear.
   - **Vacuity:** Witnessed by `zeroSolution a b T` (for $f = 0$), by `exists_classicalSolution` for any smooth function with its induced forcing $f$, and by nontrivial homogeneous modes such as $u(t, x) = v(t, x) = e^{-(\pi/(b-a))^2 t}\sin(\pi(x - a)/(b - a))$. Equating traces of two given solutions avoids any boundary compatibility obstruction.
   - **Junk values:** Derivatives use `HasDerivAt` rather than `fderiv`; no integrals, suprema, infima, or divisions appear.

4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Heat-Energy-Uniqueness-Interval`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{a b : ℝ}` | ruled (plan.md section 7) | Endpoints of the 1D bounded interval $(a, b) \subset \mathbb{R}$, a stepping-stone restriction of Evans's $U \subset \mathbb{R}^n$ disclosed in title, Statement, and Fidelity (22 November 2026 ruling). |
| `(hab : a < b)` | ruled (plan.md section 7) | Nondegeneracy $a < b$ of the bounded spatial interval $(a, b)$ under the 22 November 2026 stepping-stone ruling. |
| `{T : ℝ}` | source | Terminal time $T$ in Evans §2.3.4, Theorem 10 (p. 63). |
| `(hT : 0 < T)` | source | Standing positivity assumption $T > 0$ in Evans §2.3.4 (p. 62). |
| `{f : ℝ → ℝ → ℝ}` | source | Forcing term $f$ in Evans problem (40) (p. 62). |
| `(u v : ClassicalSolution a b T f)` | source | Two solutions in Evans's class $C^2_1(\overline{U}_T)$ (Theorem 10, p. 63; matches `C^2_1` after 1 December 2026 in `docs/SPEC_CHANGES.md`). |
| `ClassicalSolution.value` (for `u`, `v`) | source | Solution function $(t, x) \mapsto u(t, x)$ on the cylinder (note: time-first coordinates). |
| `ClassicalSolution.dx` (for `u`, `v`) | typing | Witness function for first spatial derivative $u_x$. |
| `ClassicalSolution.dxx` (for `u`, `v`) | typing | Witness function for second spatial derivative $u_{xx}$. |
| `ClassicalSolution.dt` (for `u`, `v`) | typing | Witness function for time derivative $u_t$. |
| `ClassicalSolution.cont` (for `u`, `v`) | source | Continuity of $u$ on $[0, T] \times [a, b]$, part of $C^2_1(\overline{U}_T)$ in Evans Theorem 10. |
| `ClassicalSolution.dx_cont` (for `u`, `v`) | source | Continuity of $u_x$ on $[0, T] \times [a, b]$, part of $C^2_1(\overline{U}_T)$ in Evans Theorem 10. |
| `ClassicalSolution.dxx_cont` (for `u`, `v`) | source | Continuity of $u_{xx}$ on $[0, T] \times [a, b]$, part of $C^2_1(\overline{U}_T)$ in Evans Theorem 10. |
| `ClassicalSolution.dt_cont` (for `u`, `v`) | source | Continuity of $u_t$ on $[0, T] \times [a, b]$, part of $C^2_1(\overline{U}_T)$ in Evans Theorem 10. |
| `ClassicalSolution.has_dx` (for `u`, `v`) | source | Links `dx` to the spatial derivative $\partial_x u$ on $[0, T] \times (a, b)$. |
| `ClassicalSolution.has_dxx` (for `u`, `v`) | source | Links `dxx` to $\partial_x u_x$ on $[0, T] \times (a, b)$. |
| `ClassicalSolution.has_dt` (for `u`, `v`) | source | Links `dt` to $\partial_t u$ on $(0, T) \times [a, b]$ (implied by $C^2_1$ via uniform limits up to $x = a, b$). |
| `ClassicalSolution.equation` (for `u`, `v`) | source | Heat equation $u_t - u_{xx} = f$ on $(0, T) \times (a, b)$ (from (40) on $(0, T]$). |
| `(hinitial : ∀ x ∈ Set.Icc a b, u.value 0 x = v.value 0 x)` | source | Equal initial values $u(0, x) = v(0, x)$ on $\overline{U} \times \{0\} \subset \Gamma_T$ from (40). |
| `(hboundary : ∀ t ∈ Set.Icc 0 T, u.value t a = v.value t a ∧ u.value t b = v.value t b)` | source | Equal lateral Dirichlet boundary values $u = v$ on $\partial U \times [0, T] \subset \Gamma_T$ from (40). |
| `(t : ℝ)` and `t ∈ Set.Icc 0 T` | source | Time variable for the uniqueness conclusion on $[0, T] \times [a, b]$ (extension from $U_T$ by continuity). |
