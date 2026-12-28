Verdict: PASS

# Audit Comparison: Heat-Backwards-Uniqueness-Interval

- **Note:** `vault/PDEBase/Parabolic/Heat-Backwards-Uniqueness-Interval.md`
- **Lean declaration:** `PDEBase.Parabolic.EnergyUniqueness.backwards_uniqueness`
- **Challenge:** `Challenges.PDEBase.Parabolic.EnergyUniqueness` (`Challenges/PDEBase/Parabolic/EnergyUniqueness.lean:39-45`), using `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` (`lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60`)
- **Fingerprint:** `6698297fa70806a22ad692528ddbfb3620c4986fcb78192c5101b1ee82c9543d`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §2.3.4, Theorem 11, printed pp. 62–65 (`literature/books/foundations/Evans2010.pdf`).

## Source Reconstruction

In Evans (2010), §2.3.4 (printed pp. 62–65):
- **Standing assumptions (§2.3.4, p. 62):** $U \subset \mathbb{R}^n$ is open and bounded with $C^1$ boundary $\partial U$, $T > 0$, $U_T = U \times (0, T]$, and $\overline{U}_T = \overline{U} \times [0, T]$.
- **Equations (42)–(43) (p. 63):** $u_t - \Delta u = 0$ and $\tilde{u}_t - \Delta \tilde{u} = 0$ in $U_T$, with $u = \tilde{u} = g$ on $\partial U \times [0, T]$ for some boundary function $g$.
- **Theorem 11 (Backwards uniqueness, p. 64):** Suppose $u, \tilde{u} \in C^2(\overline{U}_T)$ solve (42)–(43). If $u(x, T) = \tilde{u}(x, T)$ for all $x \in U$, then $u \equiv \tilde{u}$ within $U_T$.

## Proof Sketch for the $C^2_1$ Generalization (`docs/SPEC_CHANGES.md`, 1 December 2026)

Let $w = u - v \in C^2_1([0, T] \times [a, b])$ satisfy $w_t - w_{xx} = 0$ on $(0, T) \times (a, b)$, $w(T, x) = 0$ for $x \in [a, b]$, and $w(t, a) = w(t, b) = 0$ for $t \in [0, T]$. Consider the reflected-time pairing
$$p(s) = \int_a^b w(s, x) w(T - s, x)\,dx \qquad (s \in [0, T]).$$
Because $w$ and $w_t$ are continuous on the compact rectangle $[0, T] \times [a, b]$ and $\partial_s w(s, x) = w_t(s, x)$ for $s \in (0, T)$ and $x \in [a, b]$, differentiation under the integral sign gives, for every $s \in (0, T)$,
$$p'(s) = \int_a^b \bigl(w_t(s, x) w(T - s, x) - w(s, x) w_t(T - s, x)\bigr)\,dx.$$
Since $w_t - w_{xx} = 0$ on $(0, T) \times (a, b)$ and $w_t, w_{xx}$ are continuous on $[0, T] \times [a, b]$, $w_t(r, x) = w_{xx}(r, x)$ for all $r \in (0, T)$ and $x \in [a, b]$. Integrating by parts in $x$ on $[a, b]$ using $w(r, a) = w(r, b) = 0$ yields
$$p'(s) = -\int_a^b w_x(s, x) w_x(T - s, x)\,dx + \int_a^b w_x(s, x) w_x(T - s, x)\,dx = 0.$$
Thus $p$ is constant on $[0, T]$, so $p(T/2) = p(0) = \int_a^b w(0, x) w(T, x)\,dx = 0$. Since $p(T/2) = \int_a^b w(T/2, x)^2\,dx$ and $w(T/2, \cdot)$ is continuous on $[a, b]$, we obtain $w(T/2, x) = 0$ for all $x \in [a, b]$. Iterating on $[0, T/2^k]$ gives $w(T/2^k, x) = 0$ for all $k \ge 0$, whence $w(0, x) = 0$ on $[a, b]$ by continuity at $t = 0$. Forward energy monotonicity ($e(t) = \int_a^b w(t, x)^2\,dx$ satisfies $e'(t) = -2\int_a^b w_x(t, x)^2\,dx \le 0$ and $e(0) = 0$) then forces $w(t, x) = 0$ for all $(t, x) \in [0, T] \times [a, b]$. No second time derivative or mixed space-time derivative is used.

## Comparison

1. **Source against note (stepping-stone restriction and $C^2_1$ generalization):**
   - Evans states Theorem 11 on a bounded open set $U \subset \mathbb{R}^n$ with $C^1$ boundary; the Lean target restricts to a bounded one-dimensional interval $U = (a, b) \subset \mathbb{R}$. Under the owner's 22 November 2026 stepping-stone ruling (`plan.md` section 7), this restriction is valid because the title, Statement, and Fidelity section all disclose the bounded interval setting and state that it proves less than Evans's higher-dimensional theorem.
   - Evans Theorem 11 assumes joint $C^2(\overline{U}_T)$ regularity, whereas `ClassicalSolution` requires only $C^2_1([0, T] \times [a, b])$ ($u, u_x, u_{xx}, u_t$ continuous on $[0, T] \times [a, b]$). Per the owner's 1 December 2026 ruling in `docs/SPEC_CHANGES.md`, this weakening of the regularity hypothesis (which strengthens the theorem) is intentional and proved above without joint $C^2$.
   - Terminal equality on $[a, b]$ and the conclusion on $[0, T] \times [a, b]$ are equivalent to Evans's $U$ and $U_T$ by continuity on the closed rectangle; imposing $u_t - u_{xx} = 0$ on $(0, T) \times (a, b)$ rather than $(0, T] \times (a, b)$ is likewise equivalent by continuity of $u_t$ and $u_{xx}$.
   - Rather than introducing an auxiliary lateral boundary function $g$ and requiring $u = \tilde{u} = g$, the theorem equates the lateral traces `u.value t a = v.value t a` and `u.value t b = v.value t b` for $t \in [0, T]$, which is equivalent.

2. **Note against Lean:**
   - Every parameter, quantifier, regularity condition, PDE condition, terminal condition, lateral boundary condition, and conclusion domain in `Challenges/PDEBase/Parabolic/EnergyUniqueness.lean:39-45` and `ClassicalSolution` (`lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean:40-60`) matches the English Statement verbatim (including time-first coordinate convention `(t, x)`).
   - For $a < b$ and $0 < T$, any function in $C^2_1([0, T] \times [a, b])$ automatically satisfies `has_dx`, `has_dxx` at $t \in \{0, T\}$ and `has_dt` at $x \in \{a, b\}$ by taking uniform limits of difference quotients, so the bundled `HasDerivAt` slices do not add hidden regularity beyond $C^2_1([0, T] \times [a, b])$.

3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** The conclusion is a pointwise equality `u.value t x = v.value t x`; no existential witnesses or norm constants appear.
   - **Vacuity:** Non-vacuous, inhabited by `u = v = 0` and by nontrivial solutions such as $u(t, x) = v(t, x) = e^{-(\pi/(b-a))^2 t}\sin(\pi(x - a)/(b - a))$ on $[0, T] \times [a, b]$. Equating traces of two given solutions introduces no incompatible boundary compatibility condition.
   - **Junk values:** Derivatives are witnessed via `HasDerivAt` (never `fderiv`). No integrals, suprema, infima, or divisions appear in the statement.

4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Heat-Backwards-Uniqueness-Interval`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{a b : ℝ}` | ruled (plan.md section 7) | Endpoints of the 1D bounded interval $(a, b) \subset \mathbb{R}$, a stepping-stone restriction of Evans's $U \subset \mathbb{R}^n$ disclosed in title, Statement, and Fidelity (22 November 2026 ruling). |
| `(hab : a < b)` | ruled (plan.md section 7) | Nondegeneracy $a < b$ of the bounded spatial interval $(a, b)$ under the 22 November 2026 stepping-stone ruling. |
| `{T : ℝ}` | source | Terminal time $T$ in Evans §2.3.4, Theorem 11 (p. 64). |
| `(hT : 0 < T)` | source | Standing positivity assumption $T > 0$ in Evans §2.3.4 (p. 62). |
| `(u v : ClassicalSolution a b T (fun _ _ => 0))` | ruled (docs/SPEC_CHANGES.md) | Two homogeneous solutions in $C^2_1([0, T] \times [a, b])$; strictly weaker regularity hypothesis than Evans Theorem 11's $C^2(\overline{U}_T)$ per the owner's 1 December 2026 ruling. |
| `ClassicalSolution.value` (for `u`, `v`) | source | Solution function $(t, x) \mapsto u(t, x)$ on the cylinder (note: time-first coordinates). |
| `ClassicalSolution.dx` (for `u`, `v`) | typing | Witness function for first spatial derivative $u_x$. |
| `ClassicalSolution.dxx` (for `u`, `v`) | typing | Witness function for second spatial derivative $u_{xx}$. |
| `ClassicalSolution.dt` (for `u`, `v`) | typing | Witness function for time derivative $u_t$. |
| `ClassicalSolution.cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u$ on $[0, T] \times [a, b]$ (part of $C^2_1$ under the 1 December 2026 ruling, weaker than Evans Theorem 11's $C^2$). |
| `ClassicalSolution.dx_cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u_x$ on $[0, T] \times [a, b]$ (part of $C^2_1$ under the 1 December 2026 ruling, weaker than $C^2$). |
| `ClassicalSolution.dxx_cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u_{xx}$ on $[0, T] \times [a, b]$ (part of $C^2_1$ under the 1 December 2026 ruling, weaker than $C^2$). |
| `ClassicalSolution.dt_cont` (for `u`, `v`) | ruled (docs/SPEC_CHANGES.md) | Continuity of $u_t$ on $[0, T] \times [a, b]$ (part of $C^2_1$ under the 1 December 2026 ruling, weaker than $C^2$). |
| `ClassicalSolution.has_dx` (for `u`, `v`) | source | Links `dx` to the spatial derivative $\partial_x u$ on $[0, T] \times (a, b)$ (implied by $C^2_1([0, T] \times [a, b])$). |
| `ClassicalSolution.has_dxx` (for `u`, `v`) | source | Links `dxx` to $\partial_x u_x$ on $[0, T] \times (a, b)$ (implied by $C^2_1([0, T] \times [a, b])$). |
| `ClassicalSolution.has_dt` (for `u`, `v`) | source | Links `dt` to $\partial_t u$ on $(0, T) \times [a, b]$ (implied by $C^2_1([0, T] \times [a, b])$ via uniform limit up to $x = a, b$). |
| `ClassicalSolution.equation` (for `u`, `v`, with `f = 0`) | source | Homogeneous heat equation $u_t - u_{xx} = 0$ on $(0, T) \times (a, b)$ (equivalent to $(0, T] \times (a, b)$ by continuity). |
| `(hterminal : ∀ x ∈ Set.Icc a b, u.value T x = v.value T x)` | source | Terminal equality $u(T, x) = v(T, x)$ at $t = T$ in Evans Theorem 11 (p. 64). |
| `(hboundary : ∀ t ∈ Set.Icc 0 T, u.value t a = v.value t a ∧ u.value t b = v.value t b)` | source | Equal lateral Dirichlet boundary values $u = v$ on $\{a, b\} \times [0, T]$ from (42)–(43) (p. 63). |
| `(t : ℝ)` and `t ∈ Set.Icc 0 T` | source | Time variable for the uniqueness conclusion on $[0, T] \times [a, b]$ (extension from $U_T$ by continuity). |
