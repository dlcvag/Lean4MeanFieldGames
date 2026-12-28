# Fidelity comparison: Fokker-Planck-Grad-Log-L2-Bound

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is GPV Corollary 4.6, (4.10): $\int_0^T\int |D\ln m|^2 \le C\int_0^T\int |b|^2 + C_\gamma$ for positive periodic solutions with $\int m_0 = 1$ and $m_0 > \gamma$. The constants are chosen after $\gamma$ and before $d$, $T$, $m$, $b$ and $m_0$. This follows the source's literal order ("$m_0 > \gamma > 0$. Then, there exist constants, $C, C_\gamma > 0$") and is stronger than it, since the constants are uniform in $m$, $b$, $T$ and $d$.

One observation, which does not fail the audit: the subscript in $C_\gamma$ suggests that GPV's $C$ does not depend on $\gamma$. The Lean lets $C$ depend on $\gamma$, and the note discloses this. A strictly stronger and still true form would quantify $\exists C\, \forall \gamma\, \exists C_\gamma$; the proof gives $C = 1$. I recommend that form, but the present statement agrees with the source's literal quantifiers, so it is not a weakened target. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §4.2, Corollary 4.6 and its proof, printed p. 37.

- $m$ is a smooth solution of (4.2) with $m > 0$, $m(x,0) = m_0$, $\int_{\mathbb{T}^d} m_0 = 1$, and $m_0 > \gamma > 0$.
- The conclusion is that there exist constants $C, C_\gamma > 0$ with $\int_0^T\int_{\mathbb{T}^d} |D\ln m|^2 \le C\int_0^T\int |b|^2 + C_\gamma$.
- The proof integrates (4.8) over $[0,T]$. It bounds $\int \ln m(\cdot,T) \le 0$ by Jensen and mass conservation, and bounds $\int \ln m_0$ from below using $m_0 > \gamma$.
- On constants: $C_\gamma$ depends on $\gamma$ and is independent of $T$. $C$ is the absolute constant of Proposition 4.5.

## Note against source

The note states the inequality with constants quantified after $\gamma$ and uniform over everything else. It discloses that $C$ may depend on $\gamma$. It also discloses that for $\gamma \ge 1$ the hypotheses are incompatible: the cell has measure 1 and $m_0$ is continuous, so $m_0 > \gamma \ge 1$ contradicts $\int m_0 = 1$. In that case the statement is vacuously true, as is the source's.

## Lean against note

The Lean is identical to the challenge `Challenges.PDEBase.FokkerPlanck.EntropyDissipation`, which I checked by diff.

**My verification.** Take (4.8) with $C_0 = c_0 = 1/2$ and integrate it over $[0,T]$; this is valid because $t \mapsto \int \ln m$ is $C^1$:
$$\tfrac12 \iint |D\ln m|^2 \le \tfrac12 \iint |b|^2 + \int \ln m(\cdot,T) - \int \ln m_0.$$
Mass conservation gives $\int m(\cdot,T) = 1$, and $\ln z \le z - 1$ then gives $\int \ln m(\cdot,T) \le 0$. Also $\ln m_0 > \ln\gamma$. Hence the bound holds with $C = 1$ and $C_\gamma = \max(-2\ln\gamma, 1) > 0$, which depends on $\gamma$ only.

**Integrals.** The inner $x$-integrals are continuous in $t$, because $D_x m$ is jointly continuous ($m$ is $C^1$ on $\mathbb{R}^d \times [0,T]$) and $m$ is bounded below by a positive constant. So both interval integrals over $[0,T]$ are genuine. Neither side is a junk 0 that could make the inequality trivial.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `γ`, `hγ : 0 < γ` | source | $\gamma > 0$ |
| `C`, `Cγ` (existential, with `> 0`) | source | "there exist constants $C, C_\gamma > 0$" |
| `d : ℕ` | standing | dimension of $\mathbb{T}^d$ |
| `T`, `0 < T` | standing | horizon |
| `m`, `b`, `m₀` | typing | carriers |
| `ContDiffOn ℝ 1 m …`, spatial `ContDiff ℝ 2` | standing | smooth solution (weakened; verified via the companion audits) |
| periodicity of `m` and of `b` | standing | $\mathbb{T}^d$ |
| `0 < m (x, t)` | source | $m > 0$ |
| `ContDiffOn ℝ 1 b …` | standing | $b$ smooth (weakened) |
| Fokker–Planck equation | source | (4.2) |
| `∀ x, m (x, 0) = m₀ x` | source | $m(x,0) = m_0$ |
| `∫ cell m₀ = 1` | source | $\int m_0 = 1$ |
| `∀ x, γ < m₀ x` | source | $m_0 > \gamma$ |

## Vacuity and junk values

- For $0 < \gamma < 1$ the hypotheses are satisfiable, for example by $m \equiv m_0 \equiv 1$ and $b = 0$. For $\gamma \ge 1$ they are vacuous, as in the source.
- `Real.log` is applied to $m > 0$.
- All derivatives are genuine.
- There is no division in the statement.

## Constants and witnesses

$C$ and $C_\gamma$ may depend on $\gamma$ only, not on $d$, $T$, $m$, $b$ or $m_0$. This matches the source's literal order. Under the subscript convention the source intends $C$ to be independent of $\gamma$; the Lean is weaker on that point alone, as the observation in the verdict explains.
