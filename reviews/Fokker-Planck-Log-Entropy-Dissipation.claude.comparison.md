# Fidelity comparison: Fokker-Planck-Log-Entropy-Dissipation

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is GPV Proposition 4.5, inequalities (4.7), (4.8) and (4.9). The constants $C, c > 0$ are quantified before $d$, $T$, $m$ and $b$, which makes them universal. That is at least as strong as the source and true, with $C = 1$ and $c = 1/2$. The three functionals are also shown to be $C^1$ in time. All divisions are by $m > 0$, and all derivatives are genuine. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §4.2, Proposition 4.5 and its proof, printed pp. 36–37.

- $m$ is a smooth solution of (4.2) with $m > 0$; the standing setup is the torus $\mathbb{T}^d$ with $b$ smooth.
- The conclusion is that there exist $C > 0$ and $c > 0$ such that:
  - (4.7): $\frac{d}{dt}\int 1/m \le C\int |b|^2/m - c\int |Dm|^2/m^3$;
  - (4.8): $\frac{d}{dt}\int \ln m \ge -C\int |b|^2 + c\int |D\ln m|^2$;
  - (4.9): $\frac{d}{dt}\int m\ln m \le \int |b|\,|Dm| - \int |Dm|^2/m$.
- The proof applies Proposition 4.4 and then a weighted Cauchy inequality, so the constants are absolute.
- Misprint: the proof's text names the test functions as "$\phi(z) = 1/z^2$" and "$\phi(z) = 1/z$". The displayed computations correspond to $\phi = 1/z$ and $\phi = \ln z$. The note records this, but `paper_registry/misprints/` has no file for GPV, so there is no row for it there. That is a process gap outside this audit's verdict.

## Note against source

The note states the three inequalities at every $t \in [0,T]$, with $C$ and $c$ universal and the functionals $C^1$. (4.8) is written with $\le$ in the other direction of reading, with the same content. Nothing is lost.

## Lean against note

The Lean is identical to the challenge `Challenges.PDEBase.FokkerPlanck.EntropyDissipation`, which I checked by diff.

**My verification of the constants.** By (4.6):

- With $\phi = 1/z$ ($\phi'' = 2/z^3$): $\frac{d}{dt}\int 1/m = 2\int b\cdot Dm/m^2 - 2\int |Dm|^2/m^3$. Since $2\,b\cdot Dm/m^2 \le |b|^2/m + |Dm|^2/m^3$, the right side is at most $\int |b|^2/m - \int |Dm|^2/m^3$.
- With $\phi = \ln z$ ($\phi'' = -1/z^2$): $\frac{d}{dt}\int \ln m = -\int b\cdot D\ln m + \int |D\ln m|^2$, which is at least $-\tfrac12\int |b|^2 + \tfrac12\int |D\ln m|^2$.
- With $\phi = z\ln z$ ($\phi'' = 1/z$): $\frac{d}{dt}\int m\ln m = \int Dm\cdot b - \int |Dm|^2/m$, which is at most $\int |b|\,|Dm| - \int |Dm|^2/m$.

So $C = 1$ and $c = 1/2$ serve all three, independently of $d$, $T$, $m$ and $b$.

**Clauses.**

- `‖gradient (fun y => Real.log (m (y,t))) x‖ ^ 2` is $|D\ln m|^2$, and it is genuine since $m > 0$.
- `1 / m`, `‖b‖^2 / m` and `/ m^3` divide by $m > 0$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `C`, `c` (existential, with `> 0`) | source | "there exist $C > 0$ and $c > 0$" |
| `d : ℕ` | standing | dimension of $\mathbb{T}^d$ |
| `T`, `0 < T` | standing | horizon |
| `m`, `b` | typing | carriers |
| `ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | standing | smooth solution (weakened; Proposition 4.4 verified in this regularity in the companion audit) |
| spatial `ContDiff ℝ 2` of `m` | standing | smooth solution (weakened) |
| periodicity of `m` | standing | $\mathbb{T}^d$ |
| `0 < m (x, t)` | source | "with $m > 0$" |
| `ContDiffOn ℝ 1 b …` | standing | $b$ smooth (weakened) |
| periodicity of `b` | standing | $\mathbb{T}^d$ |
| Fokker–Planck equation | source | (4.2) |

## Vacuity and junk values

- `derivWithin` is genuine because $T > 0$ and the functionals are $C^1$, which the statement itself concludes.
- Every integrand is continuous and periodic, hence integrable on the cell.
- There is no division by a quantity that could be 0.
- The hypotheses are satisfiable, for example by $m \equiv 1$ and $b = 0$.

## Constants and witnesses

$C$ and $c$ are absolute: they do not depend on $d$, $T$, $m$ or $b$. That matches, and makes explicit, the source's weighted-Cauchy constants.
