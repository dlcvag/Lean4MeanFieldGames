# Fidelity audit: Transport-Constant-Nonhomogeneous-Uniqueness (claude)

Fingerprint: d7d66b4f9308e8427a37868b60f0f318ca7666ed9c740de80288cd4250c5a86c

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Evans, *PDE*, 2nd ed., §2.1.2, printed p. 19: for a solution $u$ of (4), $u_t+b\cdot Du=f$ in $\mathbb R^n\times(0,\infty)$, $u=g$ at $t=0$, the derivation $\dot z(s)=f(x+sb,t+s)$ for $z(s)=u(x+sb,t+s)$ gives $u(x,t)-g(x-tb)=\int_0^t f(x+(s-t)b,s)\,ds$, i.e. any (sufficiently regular) solution is given by (5). Regularity of $u$ and $f$ is tacit. Ruling R5: $\mathbb R^n$ as `EuclideanSpace ℝ (Fin n)`.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | source |
| `b : EuclideanSpace ℝ (Fin n)` | source |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source |
| `f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ` | source |
| `hf_cont`, `f` jointly continuous on $t \ge 0$ (Evans's tacit regularity of $f$) | standing |
| `u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ` | source |
| `hu_reg`, `uncurry u` is $C^1$ on the half-space $t \ge 0$ ("sufficiently regular") | source |
| `hu_init : ∀ x, u x 0 = g x` | source |
| `hu_pde` (for $t>0$, genuine $u_t$, $Du$ with $u_t + Du(b) = f(x,t)$) | source |

## Source against note, note against Lean

- The Lean matches the Statement binder by binder; the conclusion is formula (5) for all $x$ and $t\ge0$.
- `hf_cont` is nearly redundant (on $t>0$, $f=u_t+Du(b)$ is continuous because $u$ is $C^1$), and it is harmless: it makes the integrand continuous on $[0,t]$ so the integral is genuine.
- Truth sketch: for $t>0$, $z(s)=u(x+sb,t+s)$ is continuous on $[-t,0]$ and, at $s\in(-t,0]$ (time $t+s>0$, an interior point), differentiable with $\dot z(s)=Du(b)+u_t=f(x+sb,t+s)$ by the chain rule and uniqueness of partial derivatives. $\dot z$ is continuous on $(-t,0]$ and bounded, so the fundamental theorem of calculus gives $z(0)-z(-t)=\int_{-t}^0 f(x+sb,t+s)\,ds=\int_0^t f(x+(s-t)b,s)\,ds$, and $z(-t)=g(x-tb)$. The case $t=0$ is `hu_init`.
- Nothing restricted.

## Constants and witnesses

None.

## Vacuity and junk values

Satisfiable (all zero; or any solution from the Solution note). The integral is of a function continuous on $[0,t]$, so it is genuine. Derivatives are `HasDerivAt`/`HasFDerivAt`.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS.
