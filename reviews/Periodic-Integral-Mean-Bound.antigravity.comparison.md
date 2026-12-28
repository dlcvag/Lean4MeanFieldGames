# Fidelity audit: `Periodic-Integral-Mean-Bound`

Verdict: PASS

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Periodic-Integral-Mean-Bound.md`
- **Lean declarations:** `AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le`, `AnalysisBase.FunctionalAnalysis.periodic_intervalIntegral_sub_mean_abs_le` (`Challenges/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.lean:28-44`, proved in `lean/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.lean:36-114`)
- **Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound` (`Challenges/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-convextorus.tex`, Lemma 6.24 (`lem:class-ineq`, statement lines 1308–1313, proof lines 1320–1328)
- **Fingerprint:** `6454f779d9a7525a7703903188bcaca507b98e29a72d06b5d8f3c38573d30c9c`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 6 (`chapter-convextorus.tex`):
- **Lemma 6.24 (`lem:class-ineq`, lines 1308–1313):** Assume $f \in C(\mathbb{T}, [0, \infty))$ (continuous, $1$-periodic, nonnegative on $\mathbb{R}$) and $L > 0$. Then
  $$\left\lvert \int_0^L f\,dy - L \int_0^1 f\,dy \right\rvert \le \int_0^1 f\,dy.$$

## Binder and hypothesis table

Every binder and hypothesis across `periodic_one_intervalIntegral_sub_mean_abs_le` and `periodic_intervalIntegral_sub_mean_abs_le`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{f : ℝ → ℝ}` (both) | `source` | Real-valued function on $\mathbb{R}$ representing a periodic function on $\mathbb{T}$ (line 1309). |
| `(hf_cont : Continuous f)` (both) | `source` | Continuity of $f$ (`f ∈ C(𝕋, [0, ∞))`, line 1309); ensures genuine interval integrability on every compact interval. |
| `periodic_one_intervalIntegral_sub_mean_abs_le`: `(hf_per : Function.Periodic f 1)` | `source` | $1$-periodicity of $f$ (line 1309). |
| `periodic_intervalIntegral_sub_mean_abs_le`: `{T : ℝ}`, `(hT : 0 < T)`, `(hf_per : Function.Periodic f T)` | `ruled` | Generalization of Lemma 6.24 from period $1$ to arbitrary period $T > 0$, permitted by section 14 of `plan.md`; proof sketch given below. |
| `(hf_nonneg : ∀ x, 0 ≤ f x)` (both) | `source` | Nonnegativity $f \ge 0$ (`[0, ∞)` codomain in line 1309). |
| `{L : ℝ}`, `(hL : 0 < L)` (both) | `source` | Positive upper limit $L > 0$ (line 1309). |

## Proof sketch for the section 14 generalization (arbitrary period $T > 0$)

Given $T > 0$, continuous nonnegative $T$-periodic $f : \mathbb{R} \to \mathbb{R}$, and $L > 0$, set $g(u) := f(T u)$. Then $g$ is continuous, nonnegative, and $1$-periodic, and $L / T > 0$. By substitution $y = T u$, $\int_0^L f(y)\,dy = T \int_0^{L/T} g(u)\,du$ and $\int_0^T f(y)\,dy = T \int_0^1 g(u)\,du$. Applying Tran's Lemma 6.24 to $g$ with length $L/T > 0$ and multiplying both sides by $T > 0$ yields
$$\left\lvert \int_0^L f(y)\,dy - \frac{L}{T} \int_0^T f(y)\,dy \right\rvert = T \left\lvert \int_0^{L/T} g(u)\,du - \frac{L}{T} \int_0^1 g(u)\,du \right\rvert \le T \int_0^1 g(u)\,du = \int_0^T f(y)\,dy.$$
Equivalently, decompose $L = N T + s$ with $N = \lfloor L/T \rfloor \in \mathbb{N}$ and $s \in [0, T)$; by $T$-periodicity $\int_0^{NT} f = N \int_0^T f$, so the difference is $\int_{NT}^L f - (s/T) \int_0^T f$, a difference of two quantities in $[0, \int_0^T f]$, whose absolute value is at most $\int_0^T f$.

## Constants and witness dependencies

- Neither conclusion introduces existential constants or witnesses; each states an explicit sharp bound with constant $1$.

## Comparison checks

- **Source against note:** Faithful. Part 1 (`periodic_one_intervalIntegral_sub_mean_abs_le`) matches Tran Lemma 6.24 (`lem:class-ineq`, `chapter-convextorus.tex`, lines 1308–1313) verbatim, and part 2 extends it cleanly to arbitrary period $T > 0$. Minor non-blocking prose typo in `## Proof idea` (line 30): writes "$L = N + s$ with $N = \lfloor L/T \rfloor$ periods" where "$L = N T + s$" is meant (the next sentence uses $NT$ correctly); Statement, Fidelity, and Lean are exact.
- **Note against Lean:** Exact match across `vault/AnalysisBase/FunctionalAnalysis/Periodic-Integral-Mean-Bound.md`, `Challenges/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.lean:28-44`, and `lean/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.lean:36-114`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: $f(y) = 1 + \cos(2\pi y)$, $L = 1/4$ gives $\frac{1}{2\pi} \le 1$, whereas removing nonnegativity ($f(y) = \cos(2\pi y)$, $L = 1/4$) breaks the bound ($\frac{1}{2\pi} \not\le 0$). Because `Continuous f` guarantees interval integrability on every closed interval and `0 < T` excludes division by zero in `L / T`, no junk values arise.
- **Readability and weak targets:** Clear, sharp, exact match to the book's lemma and its natural general-period form.
- **Challenge configuration:** Both declarations are listed in `Challenges/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports 0 problems across the repository (`1193 notes, 0 problems`) and no zero-argument `Prop` definitions in the statement's closure.
