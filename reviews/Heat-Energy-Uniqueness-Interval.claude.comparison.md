# Claude audit: Heat-Energy-Uniqueness-Interval

Auditor: claude (anthropic), 15 December 2026. Fingerprint 1dce7cf244ad8b8e8073781a83d20f4a0decd0a702438f0cd84f996561d4a7fc.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family). It is written from scratch from the source,
replacing the earlier claude comparison, which was not read.

## Premises first (from the source)

Evans, *Partial Differential Equations*, second edition (2010), §2.3.4(a), printed pp. 62-63.
Standing: $U \subset \mathbb R^n$ open and bounded, $\partial U$ of class $C^1$, $T > 0$,
$U_T = U \times (0, T]$, $\Gamma_T = \bar U_T \setminus U_T$ the parabolic boundary. Problem (40):
$u_t - \Delta u = f$ in $U_T$, $u = g$ on $\Gamma_T$, for given $f$, $g$. Theorem 10: there exists only
one solution $u \in C^2_1(\bar U_T)$ of (40), where $C^2_1$ means $u, Du, D^2u, u_t$ continuous on
$\bar U_T$. Quantifiers: for all data $f, g$, any two solutions in the class coincide. The proof is the
energy $e(t) = \int_U w^2$, $e' = -2\int |Dw|^2 \le 0$, $e(0) = 0$. No constants.

## Source against note

The note restricts to $n = 1$, $U = (a, b)$ (named in the title, "on an interval", and in the
Fidelity section, which says Evans treats general bounded $U$): a stepping stone, ruled under the
paragraph "Restricted statements" of plan.md section 7 (22 November 2026). It phrases "only one
solution with data $g$" as "two solutions with equal initial and lateral traces coincide", which is the
same assertion (the common $g$ is the common trace), and imposes the equation for $0 < t < T$ rather
than $(0, T]$, a weaker hypothesis. Regularity is exactly $C^2_1$ up to the boundary in one dimension.
The conclusion, equality on the closed cylinder, is the source's $u = \tilde u$ in $U_T$ extended by
continuity. Nothing else is restricted or lost.

## Note against Lean

Lean `PDEBase.Parabolic.EnergyUniqueness.uniqueness`, challenge
`Challenges.PDEBase.Parabolic.EnergyUniqueness`, same signature as the note's generated block. The
class `ClassicalSolution a b T f` is in `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`, time first.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `a b T : ℝ` | ruled (plan.md section 7, Restricted statements, 22 November 2026) | $U = (a,b)$ and the terminal time; restriction to one dimension, stated in title and Fidelity |
| `hab : a < b` | standing | $U$ nonempty bounded open |
| `hT : 0 < T` | standing | "$T > 0$ is given" |
| `f : ℝ → ℝ → ℝ` | source | the forcing $f$; no regularity needed since it cancels |
| `u v : ClassicalSolution a b T f` | source | two solutions of $u_t - u_{xx} = f$ in $C^2_1(\bar U_T)$ |
| field `value` | source | $u$ |
| field `dx` | source | $u_x$ |
| field `dxx` | source | $u_{xx}$ |
| field `dt` | source | $u_t$ |
| field `cont` | source | $u$ continuous on $[0,T] \times [a,b]$ ($C^2_1$) |
| field `dx_cont` | source | $u_x$ continuous on the closed rectangle |
| field `dxx_cont` | source | $u_{xx}$ continuous on the closed rectangle |
| field `dt_cont` | source | $u_t$ continuous on the closed rectangle |
| field `has_dx` (for $t \in [0,T]$, $x \in (a,b)$) | source | $u_x$ is the spatial derivative |
| field `has_dxx` (for $t \in [0,T]$, $x \in (a,b)$) | source | $u_{xx}$ is the derivative of $u_x$ |
| field `has_dt` (for $t \in (0,T)$, $x \in [a,b]$) | source | $u_t$ is the time derivative; at $x = a, b$ it follows from $C^2_1$ by passing to the limit in $u(t_2,x)-u(t_1,x) = \int_{t_1}^{t_2} u_t$ |
| field `equation` (for $t \in (0,T)$, $x \in (a,b)$) | source | $u_t - u_{xx} = f$ in $U_T$, on the open part only (weaker) |
| `hinitial : ∀ x ∈ Icc a b, u.value 0 x = v.value 0 x` | source | equal data on the bottom of $\Gamma_T$ |
| `hboundary : ∀ t ∈ Icc 0 T, u(t,a) = v(t,a) ∧ u(t,b) = v(t,b)` | source | equal data on the lateral part of $\Gamma_T$ |
| conclusion `∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u t x = v t x` | source | $u = \tilde u$ |

**Proof sketch (my own).** $w = u - v$ has $w_t = w_{xx}$ on $(0,T) \times (a,b)$, hence by continuity on
$(0,T) \times [a,b]$; $w = 0$ at $t = 0$ and at $x = a, b$. $e(t) = \int_a^b w^2$ is continuous on $[0,T]$
and, for $0 < t < T$, $e'(t) = 2\int w w_{xx} = 2[w w_x]_a^b - 2\int w_x^2 \le 0$ (differentiation under
the integral by continuity of $w_t$ on the compact rectangle; integration by parts by continuity of
$w_x$ up to $x = a, b$). So $0 \le e(t) \le e(0) = 0$, and continuity gives $w \equiv 0$ on the closed
rectangle. True.

**Constants and witnesses.** None.

## Vacuity, junk values, definitions

- Vacuity: satisfiable (`zeroSolution a b T` with $f = 0$; $e^{-(\pi/(b-a))^2 t}\sin(\pi(x-a)/(b-a))$).
- Junk values: derivatives are `HasDerivAt` witnesses, not `deriv`/`fderiv`; no integral or division.
- Definitions: `ClassicalSolution` is Evans's $C^2_1(\bar U_T)$ for $a < b$, $T > 0$, which the
  hypotheses `hab`, `hT` guarantee here; the 1 December 2026 entry in `docs/SPEC_CHANGES.md` records the
  change from joint $C^2$ to $C^2_1$.
- Readability: standard.
- Weak target: no; full uniqueness on the closed cylinder.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
