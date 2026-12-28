# Fidelity Audit: Weak-Limit-Of-AE-Limit

**Note:** `vault/AnalysisBase/Lp/Weak-Limit-Of-AE-Limit.md`
**Lean:** `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto`
**Challenge:** `Challenges.AnalysisBase.Lp.AeLimits`
**Auditor:** `antigravity` (`antigravity-audit-1`)
**Fingerprint:** `5dff1fe6f9884f40f810dc2292537fc200c9ec62d605e26e0a267d2e0d0a967c`

Rechecked on 3 December 2026 after the merge of main (6f870e65); the statement is unchanged.

## 1. Premises First (from the source)

**Source:** Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 4, Exercise 4.16, question 1, printed p. 123.

- **Standing assumptions (Brezis Chapter 4):** $(\Omega, \mu)$ is a $\sigma$-finite measure space; functions are real-valued and measurable.
- **Quantifiers and hypotheses in Brezis Exercise 4.16(1):**
  - Exponent $p \in (1, \infty)$ (with conjugate exponent $q = p/(p-1) \in (1, \infty)$).
  - Sequence $(f_n)_{n \ge 1}$ in $L^p(\Omega, \mu)$ uniformly bounded in $L^p$: $\sup_n \|f_n\|_{L^p} < \infty$.
  - Function $f$ such that $f_n(x) \to f(x)$ for $\mu$-a.e. $x \in \Omega$.
- **Conclusion in Brezis:** $f \in L^p(\Omega, \mu)$ (implicit in $f_n \rightharpoonup f$ in $L^p$) and $f_n \rightharpoonup f$ weakly in $L^p(\Omega, \mu)$, i.e., $\int f_n g \, d\mu \to \int f g \, d\mu$ for all $g \in L^q(\Omega, \mu)$.
- **Endpoints:** Fails at $p = 1$ (e.g., $f_n = n \mathbf{1}_{(0, 1/n)}$ on $(0,1)$ has $\|f_n\|_1 = 1$ and $f_n \to 0$ a.e., but $\int f_n \cdot 1 = 1 \not\to 0$). Holds at $p = \infty$ with $q = 1$ as weak-* convergence in $\sigma(L^\infty, L^1)$ by Dominated Convergence.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `standing` | Underlying set of the measure space (Brezis Ch. 4). |
| `{_ : MeasurableSpace α}` | `standing` | $\sigma$-algebra of the measure space (Brezis Ch. 4). |
| `{μ : Measure α}` | `ruled` | General measure without $\sigma$-finiteness; allowed by `plan.md` section 14 ("Measure theory and $L^p$ estimates: General measures, with the hypotheses actually needed"). Proof sketch below. |
| `{p q : ℝ≥0∞}` | `source` | Exponent $p$ and its conjugate $q$ (extended to allow $p = \infty, q = 1$ per `plan.md` section 14 "Endpoints" and `docs/SPEC_CHANGES.md`, 30 November 2026). |
| `[ENNReal.HolderConjugate p q]` | `source` | Conjugate exponent relation $p^{-1} + q^{-1} = 1$. |
| `(hp : 1 < p)` | `source` | $1 < p \le \infty$; $p = 1$ is excluded because the result fails at $p = 1$. |
| `{f : ℕ → α → ℝ}` | `source` | Sequence of real-valued functions $(f_n)$. |
| `{f₀ : α → ℝ}` | `source` | Pointwise a.e. limit function $f$. |
| `(hf : ∀ n, MemLp (f n) p μ)` | `source` | Each $f_n \in L^p(\mu)$ (includes a.e. strong measurability). |
| `(hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)` | `source` | Uniform $L^p$-norm bound on $(f_n)$. |
| `(hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))` | `source` | $f_n \to f$ $\mu$-almost everywhere. |

## 3. Proof Sketch for Generalizations (`plan.md` section 14)

1. **Arbitrary measure $\mu$ (dropping $\sigma$-finiteness) and $1 < p \le \infty$:**
   - Since each $f_n$ is a.e. strongly measurable and $f_n \to f_0$ a.e., $f_0$ is a.e. strongly measurable.
   - For $1 < p < \infty$, Fatou's lemma gives `eLpNorm f₀ p μ ≤ liminf_n eLpNorm (f n) p μ ≤ ENNReal.ofReal C < ∞`, so $f_0 \in L^p(\mu)$. For $p = \infty$, $|f_n(x)| \le C$ a.e. for each $n$ implies $|f_0(x)| \le C$ a.e. (countable intersection of full-measure sets), so $f_0 \in L^\infty(\mu)$.
   - For $p = \infty$ ($q = 1$) and $g \in L^1(\mu)$, $|f_n g| \le C |g| \in L^1(\mu)$ a.e. and $f_n g \to f_0 g$ a.e., so Dominated Convergence (valid on any measure space) yields $\int f_n g \, d\mu \to \int f_0 g \, d\mu$.
   - For $1 < p < \infty$ ($1 < q < \infty$) and $g \in L^q(\mu)$, bounded measurable functions supported on sets of finite measure are dense in $L^q(\mu)$ on any measure space. Given $\varepsilon > 0$, choose $g_\varepsilon$ bounded and supported on $E$ with $\mu(E) < \infty$ and $\|g - g_\varepsilon\|_q < \varepsilon$. By Egorov's theorem on the finite-measure set $E$, for any $\delta > 0$ there is $A \subseteq E$ with $\mu(E \setminus A) < \delta$ on which $f_n \to f_0$ uniformly. On $A$, $\int_A |f_n - f_0||g_\varepsilon| \to 0$; on $E \setminus A$, Hölder bounds the integral by $2C \|g_\varepsilon \mathbf{1}_{E \setminus A}\|_q$, which is arbitrarily small for small $\delta$; and $|\int (f_n - f_0)(g - g_\varepsilon)| \le 2C \varepsilon$. Thus $\int f_n g \, d\mu \to \int f_0 g \, d\mu$.

## 4. Constants and Witnesses

The conclusion asserts `MemLp f₀ p μ` and convergence of `∫ f n * g dμ` to `∫ f₀ * g dμ` for every `g ∈ L^q(μ)`. There are no existential constants or witnesses in the conclusion.

## 5. Detailed Comparison

- **Source against note:** The note states the $1 < p \le \infty$ generalization (including $p = \infty$ weak-* convergence in $\sigma(L^\infty, L^1)$) on a general measure space, and its Fidelity section accurately records both extensions relative to Brezis Exercise 4.16(1).
- **Note against Lean:** Every quantifier, exponent condition (`1 < p`, `HolderConjugate p q`), bound (`eLpNorm (f n) p μ ≤ ENNReal.ofReal C`), a.e. convergence, and conclusion matches between the note's Statement and the Lean signature.
- **Vacuity:** Non-vacuous; witnessed by `α = Unit`, `μ = Measure.count`, `p = 2`, `q = 2`, `f n = fun _ => 0`, `f₀ = fun _ => 0`, `C = 0`.
- **Junk values:** `eLpNorm` takes values in `ℝ≥0∞`, so `hbdd` cannot hold vacuously for non-integrable functions. In the conclusion, `f n, f₀ ∈ L^p(μ)` and `g ∈ L^q(μ)` with `HolderConjugate p q` imply `f n * g` and `f₀ * g` are integrable by Hölder's inequality, so the Bochner integrals are genuine (no junk zeros).
- **Definitions:** Uses only standard Mathlib definitions (`MemLp`, `eLpNorm`, `ENNReal.HolderConjugate`, `Filter.Tendsto`, Bochner integral).
- **Readability:** Clean and idiomatic; all hypotheses correspond directly to standard mathematical language.
- **Weak targets:** States the full theorem (both $f \in L^p$ and weak/weak-* convergence against all $g \in L^q$).
- **Known traps:** $p = 1$ is properly excluded; $(L^\infty)^* = L^1$ is not conflated (at $p = \infty$ the note explicitly calls pairing against $L^1$ weak-* convergence in $\sigma(L^\infty, L^1)$); real-valued target avoids Banach-space subtleties.
- **Mechanical warnings (`mfg.py coherence`):** None for `Weak-Limit-Of-AE-Limit`.

Verdict: PASS
