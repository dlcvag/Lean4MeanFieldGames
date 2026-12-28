# Fidelity audit: Transport-Constant-Nonhomogeneous-Solution (claude)

Fingerprint: b4bc8938f069fe22e08cb46653ac833ebf06319dc001d468b7ad8077a8950bee

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Evans, *PDE*, 2nd ed., §2.1.2, printed p. 19: $b\in\mathbb R^n$; problem (4): $u_t+b\cdot Du=f$ in $\mathbb R^n\times(0,\infty)$, $u=g$ on $\mathbb R^n\times\{t=0\}$. Claim: (5) $u(x,t)=g(x-tb)+\int_0^t f(x+(s-t)b,s)\,ds$ ($x\in\mathbb R^n$, $t\ge0$) "solves the initial-value problem (4)". Evans states no regularity of $f$ and $g$; from §2.1.1 the intended reading is $g\in C^1$ and $f$ regular enough for a classical solution. Ruling R5: $\mathbb R^n$ as `EuclideanSpace ℝ (Fin n)`.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | source |
| `b : EuclideanSpace ℝ (Fin n)` | source |
| `g`, `hg : ContDiff ℝ 1 g` (as in §2.1.1) | source |
| `f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ` | source |
| `Df` (a named spatial derivative of `f`) | typing |
| `hf_cont : ContinuousOn (uncurry f) {t ≥ 0}` (Evans's implicit regularity of $f$) | standing |
| `hf_fderiv`, `Df x t` is the spatial Fréchet derivative of `f` at `x` for `t ≥ 0` (implicit regularity) | standing |
| `hDf_cont : ContinuousOn (uncurry Df) {t ≥ 0}` (implicit regularity) | standing |

## Source against note, note against Lean

- `u` is formula (5) exactly, with the interval integral `∫ s in 0..t`.
- Conclusions: $u$ is $C^1$ on $\mathbb R^n\times[0,\infty)$, $u(x,0)=g(x)$, and for $t>0$ genuine partial derivatives with $u_t+Du(b)=f(x,t)$; $Du(b)=b\cdot Du$ on `EuclideanSpace`. This is "(5) solves (4)" for a classical solution.
- The hypotheses on $f$ ($f$ and $D_xf$ continuous on $t\ge0$, no time derivative) are weaker than $f\in C^1$, which is the usual reading of Evans's tacit smoothness; they are a fair making-precise of "solves", and the Fidelity section says so. Truth sketch: put $w(x,t)=\int_0^t f(x+(s-t)b,s)\,ds$. Differentiation under the integral, justified by continuity of $Df$ on the compact set traced for $s\in[0,t]$, gives $D_xw=\int_0^t Df(x+(s-t)b,s)\,ds$ and $w_t=f(x,t)-\int_0^t Df(x+(s-t)b,s)(b)\,ds$, both continuous on $t\ge0$; so $w$ is $C^1$ there, and $w_t+D_xw(b)=f(x,t)$. With the homogeneous part, $u_t+Du(b)=f$. At $t>0$ the two-sided derivative only uses times near $t$, which are positive.
- Nothing restricted: every $n$, $b$, $C^1$ $g$.

## Constants and witnesses

None; $u_t$ and $Du$ are determined by the data.

## Vacuity and junk values

Satisfiable ($f\equiv0$, $Df\equiv0$, $g\equiv0$; or $f(x,t)=x_1$ with constant $Df$). The integrand $s\mapsto f(x+(s-t)b,s)$ is continuous on $[0,t]$ by `hf_cont`, so the interval integral is genuine and never a junk zero. Derivatives are `HasDerivAt`/`HasFDerivAt`.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS.
