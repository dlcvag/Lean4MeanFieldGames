# Fidelity comparison: Mollifier-Tendsto-Lp

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Theorem 4.22, printed p. 109 (PDF 124), with the definition of a sequence of mollifiers on printed p. 108 (PDF 123), Proposition 4.20 (printed p. 107, PDF 122) and Theorem 4.15 (Young, $\|f \star g\|_p \le \|f\|_1 \|g\|_p$, cited in the proof). I read PDF 122 to 124. Definition: a sequence of mollifiers $(\rho_n)_{n \ge 1}$ is any sequence with $\rho_n \in C_c^\infty(\mathbb{R}^N)$, $\operatorname{supp}\rho_n \subset B(0, 1/n)$ (open ball, support = closure of the nonzero set), $\int \rho_n = 1$, $\rho_n \ge 0$. It is a general sequence with stated properties, not one particular bump. Theorem 4.22: if $f \in L^p(\mathbb{R}^N)$, $1 \le p < \infty$, then $\rho_n \star f \to f$ in $L^p(\mathbb{R}^N)$. Convolution: $(f \star g)(x) = \int f(x - y) g(y)\,dy$. The smoothness and the bound $\|\rho_n \star f\|_p \le \|f\|_p$ are printed as Proposition 4.20 and Theorem 4.15, not as part of Theorem 4.22.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | typing | $N$; $d = 0$ is a trivial one-point case. |
| `p`, `hp_one : 1 ≤ p` | source | $p \ge 1$. |
| `hp_top : p ≠ ∞` | source | $p < \infty$. |
| `ρ : ℕ → ℝᵈ → ℝ` | typing | The sequence; index starts at 0 (book at 1). |
| `hρ_smooth : ∀ n, ContDiff ℝ ⊤ (ρ n)` | source | $\rho_n \in C^\infty$ (`(⊤ : ℕ∞)` is $C^\infty$, not analytic). |
| `hρ_supp : ∀ n, tsupport (ρ n) ⊆ closedBall 0 (1/(n+1))` | ruled | Source: $\operatorname{supp}\rho_n \subset B(0, 1/n)$ for $n \ge 1$, i.e. (reindex $m = n - 1$) support inside the open ball of radius $1/(m+1)$. The Lean asks for the closed ball of the same radius, which contains the open ball, so the Lean class contains the book's class (more general, and it gives compact support). Allowed by plan.md line 995 (section 14) (hypotheses actually needed); sketch: only $\operatorname{supp}\rho_n \subset \overline{B}(0, r_n)$ with $r_n \to 0$ enters the proof. `tsupport` is the topological support, the closure of $\{\rho_n \ne 0\}$, which is the book's supp. |
| `hρ_int : ∀ n, ∫ ρ n = 1` | source | $\int \rho_n = 1$; $\rho_n$ is continuous with compact support, so integrable and no junk value. |
| `hρ_nonneg : ∀ n x, 0 ≤ ρ n x` | source | $\rho_n \ge 0$. |
| `f`, `hf : MemLp f p volume` | source | $f \in L^p(\mathbb{R}^N)$. |
| conclusion 1: `ContDiff ℝ ⊤ (ρ n ⋆ f)` | source | Proposition 4.20 ($C_c^\infty \star L^1_{loc} \subset C^\infty$); not part of Theorem 4.22 itself, a true extra conclusion printed elsewhere in the book. |
| conclusion 2: `MemLp (ρ n ⋆ f) p volume` | source | Theorem 4.15 (Young), same remark. |
| conclusion 3: `eLpNorm (ρ n ⋆ f) p ≤ eLpNorm f p` | source | Theorem 4.15 with $\int\rho_n = 1$, $\rho_n \ge 0$, same remark. |
| conclusion 4: `eLpNorm (x ↦ (ρ n ⋆ f) x - f x) p → 0` | source | Theorem 4.22 itself. |

Convolution here is Mathlib's `ρ ⋆[lsmul ℝ ℝ, volume] f`, $x \mapsto \int \rho(t) f(x - t)\,dt$, which equals the book's $\int f(x-y)\rho(y)\,dy$ by commutativity of convolution (change of variable $t \mapsto x - t$): $(\rho \star f)(x) = (f \star \rho)(x)$.

## Traps

- Junk values: the convolution integral could be $0$ by default where $t \mapsto \rho(t) f(x - t)$ is not integrable; here $\rho$ is bounded with compact support and $f \in L^p \subset L^1_{loc}$, so the integrand is integrable for every $x$ and there is no junk (Proposition 4.20 in the book states the same). The final `eLpNorm` is of a difference of two $L^p$ functions, so it is genuine. Measurability and integrability: $f$'s membership is a hypothesis, the memberships of $\rho_n \star f$ are conclusions.
- Which mollifier: a general sequence with the book's properties, not Mathlib's `ContDiffBump`; matches the source's formulation. No specific bump is assumed.
- Vacuity: standard normalized bumps rescaled by $1/(n+1)$ satisfy all hypotheses; not vacuous.
- Class restriction: none; all $1 \le p < \infty$, all $d$.
- Statement stands alone: the symbols $\rho_n \star f$ (convolution) and $\operatorname{tsupport}$ are not defined in the note's Statement. A mathematician reads them as the standard convolution and topological support, so this is a finding, not a failure.
- Mathlib restatement: no. Mathlib has uniform convergence on compacts for `ContDiffBump` mollifiers but no $L^p$ convergence for a general mollifier sequence; the proof uses Young via the project's Minkowski module and density of $C_c$.
- Fidelity section: accurate (Theorem 4.22, printed p. 109). It does not say that conclusions 1 to 3 come from other results; harmless.

Verdict: PASS

The Lean theorem proves Theorem 4.22 for the book's general mollifier sequences (slightly more general support condition), together with three true bonus conclusions the book prints elsewhere.
