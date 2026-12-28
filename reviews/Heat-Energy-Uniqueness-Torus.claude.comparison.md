# Claude audit: Heat-Energy-Uniqueness-Torus

Auditor: claude (anthropic), 15 December 2026. Fingerprint f38d2207f620e3ab20c9d9ab54e2e2b8429f50c3fdeb89449e42cecc0191ba9f.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the background source
first, as if the statement were new.

## Premises first

No printed source: the note is tagged `project-lemma` and its Fidelity section says that no source
prints this result and that Evans is background only. The background is Evans (2010), §2.3.4,
Theorem 10, printed p. 63: on bounded open $U \subset \mathbb R^n$ with $C^1$ boundary, $T > 0$, at most
one solution $u \in C^2_1(\bar U_T)$ of $u_t - \Delta u = f$ in $U_T$, $u = g$ on $\Gamma_T$, by the energy
$e(t) = \int_U w^2$. The intended periodic analogue: on $\mathbb T^1 = \mathbb R/\mathbb Z$, two classical
($C^2_1$ in space-time, $C^1$ in space across the identification) solutions with the same forcing and
the same initial values coincide for all $t \in [0,T]$; no lateral data, since the torus has no
boundary.

## Source against note

Project lemma, plainly declared (tag, Fidelity section); the `sources` field names Evans only as the
background whose Theorem 10 this adapts, which the Fidelity section states explicitly. The torus is
represented by 1-periodic lifts; regularity is checked on the cell $[0,1]$ by `ClassicalSolution 0 1 T f`;
periodicity of the value and of $u_x$ on $\mathbb R$ at each time is what makes the lift a $C^1$ function
on the circle (without periodicity of $u_x$, a periodic lift could have a corner at the integers, as
$|\sin \pi x|$ does, and would not be a classical solution on the torus). Only the one-dimensional
torus is claimed, and the title and Statement say so.

**Proof sketch (my own).** Let $w = u - v$: $w_t = w_{xx}$ on $(0,T) \times (0,1)$, hence on
$(0,T) \times [0,1]$ by continuity; $w(0,\cdot) = 0$ on $[0,1]$. Periodicity of `value` and `dx` gives
$w(t,1) = w(t,0)$ and $w_x(t,1) = w_x(t,0)$, where $w_x$ at $0$ and $1$ is the continuous extension
(`dx_cont`) and the periodic `dx` field has the same values there. With $e(t) = \int_0^1 w^2$,
$e'(t) = 2[w w_x]_0^1 - 2\int_0^1 w_x^2 = -2\int_0^1 w_x^2 \le 0$, so $e \equiv 0$ and $w = 0$ on
$[0,T] \times [0,1]$; periodicity of $w(t,\cdot)$ extends this to every $x \in \mathbb R$. True.

## Note against Lean

Lean `PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness`, challenge
`Challenges.PDEBase.Parabolic.EnergyUniquenessTorus`, same signature as the note's generated block.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `T : ℝ` | source | terminal time (background: Evans's $T$) |
| `hT : 0 < T` | standing | "$T > 0$ is given" |
| `f : ℝ → ℝ → ℝ` | source | forcing; cancels in $w$ |
| `u v : ClassicalSolution 0 1 T f` | ruled (plan.md section 7, project lemmas, 22 November 2026) | two $C^2_1$ solutions on the period cell; sketch above |
| field `value` | source | $u$ |
| field `dx` | source | $u_x$ |
| field `dxx` | source | $u_{xx}$ |
| field `dt` | source | $u_t$ |
| fields `cont`, `dx_cont`, `dxx_cont`, `dt_cont` | source | $C^2_1$ continuity on $[0,T] \times [0,1]$ |
| fields `has_dx`, `has_dxx`, `has_dt` | source | derivative links (space on $(0,1)$, time on $(0,T)$) |
| field `equation` | source | $u_t - u_{xx} = f$ on $(0,T) \times (0,1)$ |
| `hu : ∀ t ∈ Icc 0 T, Periodic (u.value t) 1 ∧ Periodic (u.dx t) 1` | ruled (plan.md section 7, project lemmas, 22 November 2026) | $u(t,\cdot)$ is a $C^1$ function on the circle; replaces Dirichlet data |
| `hv : ∀ t ∈ Icc 0 T, Periodic (v.value t) 1 ∧ Periodic (v.dx t) 1` | ruled (plan.md section 7, project lemmas, 22 November 2026) | the same for $v$ |
| `hinitial : ∀ x ∈ Icc 0 1, u.value 0 x = v.value 0 x` | source | equal initial data (the bottom of $\Gamma_T$) |
| conclusion `∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x = v t x` | source | $u = v$ on $[0,T] \times \mathbb T^1$ (all lifts) |

**Constants and witnesses.** None.

## Vacuity, junk values, definitions

- Vacuity: satisfiable (`zeroSolution 0 1 T`; $e^{-4\pi^2 t}\cos 2\pi x$ with $f = 0$, whose value and
  derivative are 1-periodic).
- Junk values: `HasDerivAt` witnesses only; `Function.Periodic` is a plain equation. No `deriv`,
  integral or division.
- Definitions: `ClassicalSolution` is $C^2_1$ on the cell since $0 < 1$ and $T > 0$. The `dx` field is
  tied to the derivative only on $(0,1)$; asking it to be periodic on $\mathbb R$ is satisfiable by
  taking the lift's actual derivative, and at $0,1$ it carries the matching condition of $C^1$ on the
  circle.
- Readability: standard ("1-periodic in $x$").
- Weak target: no; it is the intended one-dimensional periodic uniqueness theorem.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
