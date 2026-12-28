# Fidelity Audit: Weak-Limit-Of-L1-Limit

**Note:** `vault/AnalysisBase/Lp/Weak-Limit-Of-L1-Limit.md`
**Lean:** `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1`
**Challenge:** `Challenges.AnalysisBase.Lp.AeLimits`
**Auditor:** `antigravity` (`antigravity-audit-1`)
**Fingerprint:** `fb497d0d6d85a44344730e4eb2b87b4254d532396e41085148508734e1abad87`

Rechecked on 3 December 2026 after the merge of main (6f870e65); the statement is unchanged.

## 1. Premises First (from the source)

**Source:** Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 4, Exercise 4.16, question 2, printed p. 123.

- **Standing assumptions (Brezis Chapter 4):** $(\Omega, \mu)$ is a $\sigma$-finite measure space; functions are real-valued and measurable.
- **Quantifiers and hypotheses in Brezis Exercise 4.16(2):**
  - Exponent $p \in (1, \infty)$ (with conjugate exponent $q = p/(p-1) \in (1, \infty)$).
  - Sequence $(f_n)$ in $L^p(\Omega, \mu)$ uniformly bounded in $L^p$: $\sup_n \|f_n\|_{L^p} < \infty$.
  - Measurable function $f$ with $\|f_n - f\|_{L^1} \to 0$.
- **Conclusion in Brezis:** $f \in L^p(\Omega, \mu)$ and $f_n \rightharpoonup f$ weakly in $L^p(\Omega, \mu)$, i.e., $\int f_n g \, d\mu \to \int f g \, d\mu$ for all $g \in L^q(\Omega, \mu)$.
- **Endpoints:** At $p = \infty$ ($q = 1$), the result holds as weak-* convergence in $\sigma(L^\infty, L^1)$. At $p = 1$, Brezis excludes it because $L^1$ convergence is already strong convergence, and on a general (non-$\sigma$-finite) measure space $(L^1(\mu))^* \ne L^\infty(\mu)$ so pairing against $L^\infty$ is not weak convergence in $L^1$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `standing` | Underlying set of the measure space (Brezis Ch. 4). |
| `{_ : MeasurableSpace α}` | `standing` | $\sigma$-algebra of the measure space (Brezis Ch. 4). |
| `{μ : Measure α}` | `ruled` | General measure without $\sigma$-finiteness; allowed by `plan.md` section 14 ("Measure theory and $L^p$ estimates: General measures, with the hypotheses actually needed"). Proof sketch below. |
| `{p q : ℝ≥0∞}` | `source` | Exponent $p$ and its conjugate $q$ (extended to allow $p = \infty, q = 1$ per `plan.md` section 14 "Endpoints" and `docs/SPEC_CHANGES.md`, 30 November 2026). |
| `[ENNReal.HolderConjugate p q]` | `source` | Conjugate exponent relation $p^{-1} + q^{-1} = 1$. |
| `(hp : 1 < p)` | `source` | $1 < p \le \infty$; stated in Brezis Exercise 4.16(2) (and at $p = 1$, $(L^1)^* \ne L^\infty$ for general measures). |
| `{f : ℕ → α → ℝ}` | `source` | Sequence of real-valued functions $(f_n)$. |
| `{f₀ : α → ℝ}` | `source` | Limit function $f$. |
| `(hf : ∀ n, MemLp (f n) p μ)` | `source` | Each $f_n \in L^p(\mu)$. |
| `(hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)` | `source` | Uniform $L^p$-norm bound on $(f_n)$. |
| `(hf₀ : AEStronglyMeasurable f₀ μ)` | `standing` | Measurability of $f$, presupposed by $\|f_n - f\|_1$ in Brezis. |
| `(hL1 : Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0))` | `source` | $\|f_n - f\|_1 \to 0$. |

## 3. Proof Sketch for Generalizations (`plan.md` section 14)

1. **Arbitrary measure $\mu$ (dropping $\sigma$-finiteness) and $1 < p \le \infty$:**
   - Given any subsequence $(f_{n_k})$, `eLpNorm (f_{n_k} - f₀) 1 μ → 0`, so we can extract a further subsequence $(f_{n_{k_j}})$ with `eLpNorm (f_{n_{k_j}} - f₀) 1 μ < 2^{-j}`. By Tonelli's theorem (`lintegral_tsum`), $\sum_j |f_{n_{k_j}}(x) - f_0(x)| < \infty$ for $\mu$-a.e. $x$, hence $f_{n_{k_j}} \to f_0$ $\mu$-a.e. (no $\sigma$-finiteness is needed).
   - Applying `Weak-Limit-Of-AE-Limit` (which holds for any measure $\mu$ and $1 < p \le \infty$) to one such a.e.-convergent subsequence yields $f_0 \in L^p(\mu)$.
   - For any $g \in L^q(\mu)$, every subsequence of $(\int f_n g \, d\mu)$ has a further subsequence converging to $\int f_0 g \, d\mu$ (by the extraction above and `Weak-Limit-Of-AE-Limit`), so by the Urysohn subsequence principle in $\mathbb{R}$ the full sequence converges to $\int f_0 g \, d\mu$.

## 4. Constants and Witnesses

The conclusion asserts `MemLp f₀ p μ` and convergence of `∫ f n * g dμ` to `∫ f₀ * g dμ` for every `g ∈ L^q(μ)`. There are no existential constants or witnesses in the conclusion.

## 5. Detailed Comparison

- **Source against note:** The note accurately states Brezis Exercise 4.16(2) extended to $p = \infty$ (weak-* convergence in $\sigma(L^\infty, L^1)$) and arbitrary measure $\mu$, with both extensions documented in Fidelity.
- **Note against Lean:** Every hypothesis and the conclusion match between the note's Statement and the Lean signature, including measurability of $f$ (`AEStronglyMeasurable f₀ μ`) and the extended `eLpNorm` for $L^1$ convergence.
- **Vacuity:** Non-vacuous; witnessed by `α = Unit`, `μ = Measure.count`, `p = 2`, `q = 2`, `f n = fun _ => 0`, `f₀ = fun _ => 0`, `C = 0`.
- **Junk values:** Both `eLpNorm (f n) p μ` and `eLpNorm (f n - f₀) 1 μ` are valued in `ℝ≥0∞`, preventing vacuous convergence of non-integrable differences. In the conclusion, `f n * g` and `f₀ * g` are integrable by Hölder's inequality, so no junk-zero integrals arise.
- **Definitions:** Uses only standard Mathlib definitions.
- **Readability:** Clear and idiomatic.
- **Weak targets:** States the full theorem.
- **Known traps:** Weak-* convergence at $p = \infty$ is explicitly distinguished from weak convergence in $L^\infty$; $p = 1$ is excluded in agreement with the source and with general-measure duality.
- **Mechanical warnings (`mfg.py coherence`):** None for `Weak-Limit-Of-L1-Limit`.

Verdict: PASS
