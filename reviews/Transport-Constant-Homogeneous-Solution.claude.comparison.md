# Fidelity audit: Transport-Constant-Homogeneous-Solution (claude)

Fingerprint: 72a403584bafd043e65e4e47da762261097c498717a386dd2dcc4e0898455da9

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Evans, *PDE*, 2nd ed., §2.1 and §2.1.1, printed p. 18:

- $b\in\mathbb R^n$ fixed, $u:\mathbb R^n\times[0,\infty)\to\mathbb R$, $Du = D_xu$ the spatial gradient.
- Problem (2): $u_t + b\cdot Du = 0$ in $\mathbb R^n\times(0,\infty)$, $u = g$ on $\mathbb R^n\times\{t=0\}$, with $g:\mathbb R^n\to\mathbb R$ given.
- Claim: if $g$ is $C^1$, then $u(x,t) = g(x-tb)$ ($x\in\mathbb R^n$, $t\ge0$), formula (3), is a solution of (2) ("it is easy to check directly"). Uniqueness (for sufficiently regular solutions) is the separate converse claim.

Ruling R5 (`pending_decisions.md`): the transport equation is stated on `EuclideanSpace ℝ (Fin n)`, as Evans does.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | source |
| `b : EuclideanSpace ℝ (Fin n)` | source |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `hg : ContDiff ℝ 1 g` | source |

## Source against note, note against Lean

- The setting is Evans's $\mathbb R^n$, per R5.
- `u x t = g (x - t • b)` is formula (3).
- Conclusion 1, `ContDiffOn ℝ 1 (uncurry u) {p | 0 ≤ p.2}`: $u$ is $C^1$ up to $t=0$, Evans's classical regularity (in fact $u$ is $C^1$ on all of $\mathbb R^{n+1}$).
- Conclusion 2, `u x 0 = g x`: the initial condition.
- Conclusion 3: for $t>0$ there are $u_t$ and $Du$ with `HasDerivAt (fun s => u x s) ut t`, `HasFDerivAt (fun y => u y t) Du x` and $u_t + Du(b) = 0$. On `EuclideanSpace`, $Du(b) = \langle\nabla_x u, b\rangle = b\cdot Du$, so this is (2) on $\mathbb R^n\times(0,\infty)$, with genuine derivatives asserted to exist (no `deriv`/`fderiv` junk value).
- Nothing is restricted: every $n$, every $b$, every $C^1$ $g$.

## Constants and witnesses

The witnesses $u_t = -Dg(x-tb)(b)$ and $Du = Dg(x-tb)$ are determined by $g$, $b$, $x$, $t$. No constants.

## Vacuity and junk values

Satisfiable ($n=1$, $b=1$, $g=0$, or $g(x)=x_1$). Derivatives are `HasDerivAt`/`HasFDerivAt` statements, so a non-differentiable $u$ could not satisfy them vacuously; no integrals or divisions.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS.
