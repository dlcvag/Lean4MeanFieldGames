# Claude audit: Heat-Backwards-Uniqueness-Interval

Auditor: claude (anthropic), 15 December 2026. Fingerprint 6698297fa70806a22ad692528ddbfb3620c4986fcb78192c5101b1ee82c9543d.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family). It is written from scratch from the source,
replacing the earlier claude comparison, which was not read.

## Premises first (from the source)

Evans, *Partial Differential Equations*, second edition (2010), §2.3.4(b), printed pp. 63-65. Standing:
$U \subset \mathbb R^n$ open and bounded, $\partial U$ of class $C^1$, $T > 0$, $U_T = U \times (0,T]$.
(42), (43): $u_t - \Delta u = 0$ and $\tilde u_t - \Delta \tilde u = 0$ in $U_T$, $u = \tilde u = g$ on
$\partial U \times [0,T]$; explicitly no condition at $t = 0$. Theorem 11: if $u, \tilde u \in C^2(\bar U_T)$
solve (42), (43) and $u(\cdot,T) = \tilde u(\cdot,T)$ on $U$, then $u = \tilde u$ within $U_T$. Homogeneous
equation; quantifiers over all such pairs; no constants. Proof by log-convexity of $e(t) = \int w^2$.

## Source against note

- Restriction: $n = 1$, $U = (a,b)$, named in the title ("on an interval") and in Fidelity; ruled under
  "Restricted statements" of plan.md section 7 (22 November 2026).
- Generalization: the class is $C^2_1$ up to the boundary rather than joint $C^2(\bar U_T)$, a larger
  class; recorded in `docs/SPEC_CHANGES.md` (1 December 2026) and stated in the Fidelity section. My own
  proof sketch below shows the statement stays true for this class.
- Equal lateral data: "$u(t,a) = v(t,a)$, $u(t,b) = v(t,b)$ for $t \in [0,T]$" is the source's common $g$.
- Equation for $0 < t < T$ only, rather than on $(0,T]$: a weaker hypothesis.
- Conclusion on the closed cylinder: the source's "within $U_T$" extended by continuity to $t = 0$ and
  $x = a, b$, which is the stronger and equivalent form.

## Note against Lean

Lean `PDEBase.Parabolic.EnergyUniqueness.backwards_uniqueness`, challenge
`Challenges.PDEBase.Parabolic.EnergyUniqueness`, same signature as the note's generated block.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `a b T : ℝ` | ruled (plan.md section 7, Restricted statements, 22 November 2026) | $U = (a,b)$, one dimension, stated in title and Fidelity |
| `hab : a < b` | standing | $U$ nonempty bounded open |
| `hT : 0 < T` | standing | "$T > 0$" |
| `u v : ClassicalSolution a b T (fun _ _ => 0)` | ruled (docs/SPEC_CHANGES.md, 1 December 2026) | homogeneous solutions; class $C^2_1$ larger than the source's $C^2$; sketch below |
| field `value` | source | $u$ |
| field `dx` | source | $u_x$ |
| field `dxx` | source | $u_{xx}$ |
| field `dt` | source | $u_t$ |
| field `cont` | source | $u \in C(\bar U_T)$ |
| field `dx_cont` | source | $u_x$ continuous up to the boundary |
| field `dxx_cont` | source | $u_{xx}$ continuous up to the boundary |
| field `dt_cont` | source | $u_t$ continuous up to the boundary |
| field `has_dx` | source | $u_x$ is the spatial derivative on $[0,T] \times (a,b)$ |
| field `has_dxx` | source | $u_{xx}$ is the derivative of $u_x$ on $[0,T] \times (a,b)$ |
| field `has_dt` | source | $u_t$ is the time derivative on $(0,T) \times [a,b]$; at $x = a,b$ it follows from continuity of $u_t$ up to the boundary |
| field `equation` with `f = 0` | source | $u_t - u_{xx} = 0$, on $(0,T) \times (a,b)$ (weaker than on $(0,T]$) |
| `hterminal : ∀ x ∈ Icc a b, u.value T x = v.value T x` | source | $u(\cdot,T) = \tilde u(\cdot,T)$ |
| `hboundary : ∀ t ∈ Icc 0 T, u(t,a) = v(t,a) ∧ u(t,b) = v(t,b)` | source | common lateral data $g$ on $\partial U \times [0,T]$ |
| conclusion `∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u t x = v t x` | source | $u = \tilde u$ in $U_T$ (closed form by continuity) |

**Proof sketch for the $C^2_1$ class (my own).** $w = u - v$ solves $w_t = w_{xx}$ on $(0,T) \times [a,b]$
(by continuity), with $w = 0$ at $x = a, b$ and at $t = T$. Let $p(s) = \int_a^b w(s,x)\,w(T-s,x)\,dx$ on
$[0,T]$: continuous, and for $0 < s < T$,
$p'(s) = \int w_{xx}(s)w(T-s) - w(s)w_{xx}(T-s) = [w_x(s)w(T-s) - w(s)w_x(T-s)]_a^b = 0$, using only
$u_x, u_{xx}, u_t$ continuous up to the boundary. So $\int_a^b w(T/2)^2 = p(T/2) = p(0) = 0$, hence
$w(T/2,\cdot) = 0$. Repeating on $[0, T/2^k]$ gives $w(T/2^k,\cdot) = 0$ for all $k$, so $w(0,\cdot) = 0$ by
continuity, and the energy uniqueness theorem gives $w \equiv 0$ on $[0,T] \times [a,b]$. No second time
derivative is used, so the larger class is harmless. True.

**Constants and witnesses.** None.

## Vacuity, junk values, definitions

- Vacuity: satisfiable (`zeroSolution a b T`; $e^{-(\pi/(b-a))^2 t}\sin(\pi(x-a)/(b-a))$).
- Junk values: `HasDerivAt` witnesses only; no `deriv`, integral or division.
- Definitions: `ClassicalSolution` is $C^2_1$ for $a < b$, $T > 0$, guaranteed here.
- Readability: standard.
- Weak target: no; the full backwards uniqueness, on a larger class.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
