# Fidelity comparison: Heat-Cauchy-Uniqueness

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans §2.3.3 Theorem 7: two solutions in $C^2_1(\mathbb{R}^n\times(0,T])\cap C(\mathbb{R}^n\times[0,T])$ of $u_t - \Delta u = f$ in $\mathbb{R}^n\times(0,T)$, with the same initial datum $g$, each satisfying $|u_k| \le A_ke^{a_k|x|^2}$ on $[0,T]$ with its own constants $A_k, a_k > 0$, agree on $\mathbb{R}^n\times[0,T]$. Giving each solution its own constants is the right reading of "at most one solution satisfying (31) for constants $A, a > 0$". No `excess` hypothesis.

## Source premises (read before the Lean)

L. C. Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §2.3.3, Theorem 7, printed p. 59; $C^2_1$ as in Appendix A ($u, D_xu, D^2_xu, u_t$ continuous).

- Standing: $n \ge 1$, $T > 0$.
- $g \in C(\mathbb{R}^n)$, $f \in C(\mathbb{R}^n\times[0,T])$.
- At most one $u \in C^2_1(\mathbb{R}^n\times(0,T])\cap C(\mathbb{R}^n\times[0,T])$ solving (30) $u_t - \Delta u = f$ in $\mathbb{R}^n\times(0,T)$, $u = g$ at $t = 0$, and satisfying (31) $|u(x,t)| \le Ae^{a|x|^2}$ ($x \in \mathbb{R}^n$, $0 \le t \le T$) for constants $A, a > 0$.
- The constants belong to the solution: the class is $\bigcup_{A,a>0}\{u : |u| \le Ae^{a|x|^2}\}$.

## Note against source

Faithful, and it discloses that `hf_cont`, `hg_cont` and `ha₂` are unused by the proof but kept as in the source.

## Lean against note

The Lean equals the challenge (`heat_cauchy_uniqueness`; normalized texts identical). The regularity block for each $u_k$ is the same as in Heat-Cauchy-Maximum-Principle, which I checked there to be equivalent to Evans's $C^2_1 \cap C$. `deriv` on $(0,T)$ and the second `fderiv` are genuine. Conclusion: $u_1 = u_2$ on $\mathbb{R}^n\times[0,T]$, which is "at most one solution".

**Check.** $w = \pm(u_1 - u_2)$ is in the same class, solves the homogeneous equation with $w(\cdot,0) = 0$, and $w \le (A_1 + A_2)e^{\max(a_1,a_2)|x|^2}$. The maximum principle with $M = 0$ gives $w \le 0$.

Satisfiable: $u_1 = u_2 = f = g = 0$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n`, `hn : 0 < n` | standing | $\mathbb{R}^n$, $n \ge 1$ |
| `T`, `hT : 0 < T` | standing | fixed $T > 0$ |
| `f`, `g`, `u₁`, `u₂` | typing | carriers |
| `hf_cont` | source | $f \in C(\mathbb{R}^n\times[0,T])$ |
| `hg_cont` | source | $g \in C(\mathbb{R}^n)$ |
| `hu₁x`, `hu₁t`, `hu₁x_cont`, `hu₁xx_cont`, `hu₁t_cont` | source | $u_1 \in C^2_1(\mathbb{R}^n\times(0,T])$ |
| `hu₁c` | source | $u_1 \in C(\mathbb{R}^n\times[0,T])$ |
| `hu₂x`, `hu₂t`, `hu₂x_cont`, `hu₂xx_cont`, `hu₂t_cont` | source | $u_2 \in C^2_1(\mathbb{R}^n\times(0,T])$ |
| `hu₂c` | source | $u_2 \in C(\mathbb{R}^n\times[0,T])$ |
| `hpde₁`, `hpde₂` | source | (30), first line, on $\mathbb{R}^n\times(0,T)$ |
| `hinit₁`, `hinit₂` | source | (30), second line |
| `A₁`, `a₁`, `A₂`, `a₂`, `hA₁`, `ha₁`, `hA₂`, `ha₂` | source | "constants $A, a > 0$", one pair per solution |
| `hgrowth₁`, `hgrowth₂` | source | (31) |

## Constants and witnesses

None in the conclusion.

## Readability

Long but standard.
