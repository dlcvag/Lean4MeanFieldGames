# Fidelity audit: Transport-Constant-Homogeneous-Uniqueness (claude)

Fingerprint: 92ceec420451ccd084fedde4e7fc72d8e2479b6ba0bcd93a5e6ac60d5b2d25f1

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Evans, *PDE*, 2nd ed., §2.1–§2.1.1, printed p. 18: $b\in\mathbb R^n$, $g:\mathbb R^n\to\mathbb R$ given, problem (2) $u_t+b\cdot Du=0$ in $\mathbb R^n\times(0,\infty)$, $u=g$ at $t=0$. Claim: "if (2) has a sufficiently regular solution $u$, it must certainly be given by (3)", $u(x,t)=g(x-tb)$ for $x\in\mathbb R^n$, $t\ge0$. The argument: $z(s)=u(x+sb,t+s)$ has $\dot z = Du\cdot b+u_t=0$, so $u$ is constant along characteristics, which meet $t=0$ at $x-tb$. "Sufficiently regular" is unspecified; $C^1$ up to $t=0$ is the natural reading. Ruling R5: $\mathbb R^n$ as `EuclideanSpace ℝ (Fin n)`.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | source |
| `b : EuclideanSpace ℝ (Fin n)` | source |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` (no regularity, as in Evans's uniqueness claim) | source |
| `u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ` | source |
| `hu_reg`, $C^1$ of `uncurry u` on the half-space $t \ge 0$ (Evans's "sufficiently regular") | source |
| `hu_init : ∀ x, u x 0 = g x` | source |
| `hu_pde` (for $t>0$, $u_t$ and $Du$ exist and $u_t + Du(b) = 0$) | source |

## Source against note, note against Lean

- The Lean matches the Statement binder by binder, and the Statement is Evans's claim with "sufficiently regular" read as $C^1$ on $\mathbb R^n\times[0,\infty)$, which is the weakest standard reading and makes Evans's argument work.
- Truth sketch: fix $x$, $t>0$, and $z(s)=u(x+sb,t+s)$ on $[-t,0]$. $z$ is continuous on $[-t,0]$ by `hu_reg`. For $s\in(-t,0]$ the point has time $t+s>0$, an interior point of the half-space, so $u$ is Fréchet differentiable there jointly, its partial derivatives are the given $u_t$ and $Du$ (by uniqueness of derivatives), and the chain rule gives $\dot z(s)=Du(b)+u_t=0$. Hence $z(0)=z(-t)$, i.e. $u(x,t)=u(x-tb,0)=g(x-tb)$. The case $t=0$ is `hu_init`.
- Nothing restricted: every $n$, $b$, $g$.

## Constants and witnesses

None.

## Vacuity and junk values

Satisfiable ($u\equiv0$, $g\equiv0$; or any solution from the Solution note). `hu_pde` asserts genuine derivatives with `HasDerivAt`/`HasFDerivAt`, so no junk-zero derivative can satisfy it vacuously.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS.
