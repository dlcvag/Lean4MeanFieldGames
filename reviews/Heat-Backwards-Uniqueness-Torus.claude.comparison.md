# Claude audit: Heat-Backwards-Uniqueness-Torus

Auditor: claude (anthropic), 15 December 2026. Fingerprint 01d3205aa434ce0338e1e368518ca633ab4c92713f01477d3fd212d1cba7054f.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the background source
first, as if the statement were new.

## Premises first

No printed source: the note is tagged `project-lemma` and its Fidelity section says that no source
prints this result and that Evans is background only. Background: Evans (2010), §2.3.4, Theorem 11,
printed p. 64: on bounded open $U$ with $C^1$ boundary, $T > 0$, if $u, \tilde u \in C^2(\bar U_T)$ solve
the homogeneous heat equation in $U_T$ with the same boundary values on $\partial U \times [0,T]$ (no
condition at $t = 0$) and $u(\cdot,T) = \tilde u(\cdot,T)$ on $U$, then $u = \tilde u$ in $U_T$. The
intended periodic analogue: on $\mathbb T^1$, two classical homogeneous solutions with equal values at
time $T$ coincide on $[0,T]$; no lateral data.

## Source against note

Project lemma, plainly declared (tag and Fidelity); Evans is cited as background only. The regularity
class is $C^2_1$ on the cell rather than Evans's $C^2$, larger, as the Fidelity section says
(`docs/SPEC_CHANGES.md`, 1 December 2026). Periodicity of value and $u_x$ encodes $C^1$ on the circle,
as in the companion forward note. Only $\mathbb T^1$ is claimed.

**Proof sketch (my own).** $w = u - v$ solves $w_t = w_{xx}$ on $(0,T) \times [0,1]$ (by continuity), with
$w(T,\cdot) = 0$ on $[0,1]$, and $w(t,\cdot)$, $w_x(t,\cdot)$ take equal values at $0$ and $1$ by
periodicity. For $p(s) = \int_0^1 w(s)\,w(T-s)$, $p'(s) = [w_x(s)w(T-s) - w(s)w_x(T-s)]_0^1 = 0$ for
$0 < s < T$. So $\int_0^1 w(T/2)^2 = p(T/2) = p(0) = 0$; iterating on $[0,T/2^k]$ and passing to the limit
gives $w(0,\cdot) = 0$, and the forward periodic uniqueness gives $w = 0$ on $[0,T] \times [0,1]$, hence on
$[0,T] \times \mathbb R$ by periodicity. No second time derivative is used. True.

## Note against Lean

Lean `PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness`, challenge
`Challenges.PDEBase.Parabolic.EnergyUniquenessTorus`, same signature as the note's generated block.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `T : ℝ` | source | terminal time |
| `hT : 0 < T` | standing | "$T > 0$" |
| `u v : ClassicalSolution 0 1 T (fun _ _ => 0)` | ruled (docs/SPEC_CHANGES.md, 1 December 2026) | homogeneous $C^2_1$ solutions on the period cell, a larger class than Evans's $C^2$; sketch above |
| field `value` | source | $u$ |
| field `dx` | source | $u_x$ |
| field `dxx` | source | $u_{xx}$ |
| field `dt` | source | $u_t$ |
| fields `cont`, `dx_cont`, `dxx_cont`, `dt_cont` | source | continuity on $[0,T] \times [0,1]$ |
| fields `has_dx`, `has_dxx`, `has_dt` | source | derivative links |
| field `equation` with `f = 0` | source | $u_t - u_{xx} = 0$ on $(0,T) \times (0,1)$ |
| `hu : ∀ t ∈ Icc 0 T, Periodic (u.value t) 1 ∧ Periodic (u.dx t) 1` | ruled (plan.md section 7, project lemmas, 22 November 2026) | $u(t,\cdot)$ is $C^1$ on the circle; replaces lateral data |
| `hv : ∀ t ∈ Icc 0 T, Periodic (v.value t) 1 ∧ Periodic (v.dx t) 1` | ruled (plan.md section 7, project lemmas, 22 November 2026) | the same for $v$ |
| `hterminal : ∀ x ∈ Icc 0 1, u.value T x = v.value T x` | source | $u(\cdot,T) = \tilde u(\cdot,T)$ |
| conclusion `∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x = v t x` | source | $u = \tilde u$ at all earlier times, all lifts |

**Constants and witnesses.** None.

## Vacuity, junk values, definitions

- Vacuity: satisfiable (`zeroSolution 0 1 T`; $e^{-4\pi^2 t}\cos 2\pi x$).
- Junk values: none; `HasDerivAt` witnesses, no `deriv`, integral or division.
- Definitions: `ClassicalSolution 0 1 T 0` is $C^2_1$ on the cell for $T > 0$; periodic `dx` is
  satisfiable by the lift's actual derivative.
- Readability: standard.
- Weak target: no.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
