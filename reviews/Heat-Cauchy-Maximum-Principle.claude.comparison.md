# Fidelity comparison: Heat-Cauchy-Maximum-Principle

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Evans §2.3.3 Theorem 6. Its regularity hypotheses spell out $u \in C^2_1(\mathbb{R}^n\times(0,T]) \cap C(\mathbb{R}^n\times[0,T])$, and they are equivalent to Evans's definition. The PDE holds on $\mathbb{R}^n\times(0,T)$, the initial condition holds, and the upper growth bound $u \le Ae^{a|x|^2}$ holds on $[0,T]$ with $A, a > 0$. The conclusion is a three-part conjunction that captures $\sup u = \sup g$ in $(-\infty,+\infty]$ with no `sSup` junk loophole. No `excess` hypothesis.

## Source premises (read before the Lean)

L. C. Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf` (OCR text normalized with NFKC), §2.3.3, Theorem 6, printed pp. 57–58; notation from §2.3.2 and Appendix A.

- Standing: $\mathbb{R}^n$ with $n \ge 1$; $T > 0$ fixed (§2.3.2: "fix a time $T > 0$").
- $C^2_1(U_T) = \{u : u, D_xu, D^2_xu, u_t \in C(U_T)\}$ (Appendix A).
- Hypotheses: $u \in C^2_1(\mathbb{R}^n\times(0,T]) \cap C(\mathbb{R}^n\times[0,T])$ solves $u_t - \Delta u = 0$ in $\mathbb{R}^n\times(0,T)$, $u = g$ on $\mathbb{R}^n\times\{t=0\}$, and (24) $u(x,t) \le Ae^{a|x|^2}$ for $x \in \mathbb{R}^n$, $0 \le t \le T$, for constants $A, a > 0$.
- Conclusion: $\sup_{\mathbb{R}^n\times[0,T]}u = \sup_{\mathbb{R}^n}g$ (as extended reals; $g$ may be unbounded above).

## Note against source

Faithful. The note restates $C^2_1$ as slice regularity plus joint continuity of the partials, and the conclusion as three parts, and explains why.

## Lean against note

The Lean equals the challenge (`heat_cauchy_maximum_principle` in `Challenges.PDEBase.Parabolic.HeatCauchyMaximum`; normalized texts identical). The Lean file opens `InnerProductSpace` and `Metric` as well, which changes no name in the statement.

**Regularity.** Evans's $C^2_1$ implies each Lean hypothesis: continuous $D_xu$, $D^2_xu$ give each slice $C^2$ and the joint continuity of `fderiv` and `fderiv (fderiv …)`; continuous $u_t$ on $(0,T]$ gives each time slice $C^1$ on $(0,T]$ and the joint continuity of `derivWithin … (Ioc 0 T)`. Conversely the Lean hypotheses give exactly $u, D_xu, D^2_xu, u_t \in C(\mathbb{R}^n\times(0,T])$. So the class is the same.

**PDE.** On $\mathbb{R}^n\times(0,T)$ `deriv` is two-sided and genuine ($(0,T]$ is a neighbourhood of $t$ and the slice is $C^1$ there); the Laplacian is the trace of the genuine second derivative.

**Conclusion.** (1) $g \le M \Rightarrow u \le M$ on $\mathbb{R}^n\times[0,T]$ for every $M$; (2) $u(\mathbb{R}^n\times[0,T])$ is bounded above iff $g(\mathbb{R}^n)$ is; (3) the real `sSup`s agree. If both are bounded, (3) is the genuine equality; if both are unbounded, both `sSup`s are the junk 0 and (3) is trivially true, but (2) has already recorded that both suprema are $+\infty$. Together these are exactly Evans's extended-real equality. Both sets are nonempty since $T > 0$.

**Growth.** One-sided, on $t \in [0,T]$, with $A, a > 0$: as in (24).

Satisfiable: constants. Theorem is true (Evans's proof, which the note summarizes).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n`, `hn : 0 < n` | standing | $\mathbb{R}^n$, $n \ge 1$ |
| `T`, `hT : 0 < T` | standing | §2.3.2, "fix a time $T > 0$" |
| `u`, `g` | typing | carriers; $u$ total on $\mathbb{R}^n\times\mathbb{R}$, constrained only on $[0,T]$ |
| `hux` (space slices $C^2$ on $(0,T]$) | source | part of $u \in C^2_1(\mathbb{R}^n\times(0,T])$ |
| `hut` (time slices $C^1$ on $(0,T]$) | source | part of $C^2_1$ |
| `hux_cont` ($D_xu$ jointly continuous) | source | part of $C^2_1$ |
| `huxx_cont` ($D_x^2u$ jointly continuous) | source | part of $C^2_1$ |
| `hut_cont` ($u_t$ jointly continuous) | source | part of $C^2_1$ |
| `huc` | source | $u \in C(\mathbb{R}^n\times[0,T])$ |
| `hpde` | source | $u_t - \Delta u = 0$ in $\mathbb{R}^n\times(0,T)$ |
| `hinit` | source | $u = g$ at $t = 0$ |
| `A`, `a`, `hA`, `ha` | source | "constants $A, a > 0$" |
| `hgrowth` | source | (24) |

## Constants and witnesses

None in the conclusion; $M$ is universally quantified. Matches.

## Readability

Long but every hypothesis is a standard clause of $C^2_1 \cap C$.
