# Fidelity Audit Comparison: `Weak-Limit-Of-AE-Limit`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Exercise 4.16, question 1 (printed p. 123).

- **Measure space and exponents:** Let $(\Omega, \mathcal{M}, \mu)$ be a measure space (in Brezis Chapter 4, a $\sigma$-finite measure space) and let $1 < p < \infty$, with $q = p/(p-1) \in (1, \infty)$ its Hölder conjugate exponent ($1/p + 1/q = 1$).
- **Sequence and hypotheses:** Let $(f_n)_{n \in \mathbb{N}}$ be a sequence in $L^p(\Omega, \mu)$ such that:
  1. $(f_n)$ is bounded in $L^p(\Omega, \mu)$ ($\sup_n \lVert f_n \rVert_{L^p(\mu)} \le C < \infty$), and
  2. $f_n(x) \to f_0(x)$ as $n \to \infty$ for $\mu$-almost every $x \in \Omega$.
- **Conclusion:** $f_0 \in L^p(\Omega, \mu)$ and $f_n \rightharpoonup f_0$ weakly in $\sigma(L^p, L^q)$, meaning that for every $g \in L^q(\Omega, \mu)$,
  $$\lim_{n \to \infty} \int_\Omega f_n(x) g(x) \, d\mu(x) = \int_\Omega f_0(x) g(x) \, d\mu(x).$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `typing` | Carrier type of the measure space. |
| `{_ : MeasurableSpace α}` | `typing` | Measurable space structure on `α`. |
| `{μ : Measure α}` | `ruled` | General measure on `α` (not requiring $\sigma$-finiteness), allowed by `plan.md` section 14 where no geometry enters (independent proof sketch below). |
| `{p q : ℝ≥0∞}` | `source` | Extended nonnegative real exponents $p, q$. |
| `[ENNReal.HolderConjugate p q]` | `source` | Hölder conjugacy $1/p + 1/q = 1$. |
| `(hp : 1 < p)` | `source` | Strict lower bound $1 < p$. |
| `(hp_top : p ≠ ∞)` | `source` | Finiteness $p < \infty$. |
| `{f : ℕ → α → ℝ}` | `source` | Sequence of functions $(f_n)_{n \in \mathbb{N}}$. |
| `{f₀ : α → ℝ}` | `source` | Pointwise a.e. limit function $f_0$. |
| `(hf : ∀ n, MemLp (f n) p μ)` | `source` | Hypothesis $f_n \in L^p(\mu)$ for all $n$. |
| `(hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)` | `source` | Uniform $L^p(\mu)$ norm bound on $(f_n)$. |
| `(hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))` | `source` | Pointwise $\mu$-almost everywhere convergence $f_n \to f_0$. |

### Independent Proof Sketch for the `plan.md` Section 14 Generalization

For any measure space $(\alpha, \mu)$ and $1 < p < \infty$, since $f_n \to f_0$ $\mu$-a.e. and each $f_n$ is a.e. strongly measurable, $f_0$ is a.e. strongly measurable, and Fatou's lemma yields $\lVert f_0 \rVert_{L^p(\mu)} \le \liminf_n \lVert f_n \rVert_{L^p(\mu)} \le C < \infty$, so $f_0 \in L^p(\mu)$. For any measurable set $s \subset \alpha$ with $\mu(s) < \infty$, Hölder's inequality gives $\int_{A} |f_n| \, d\mu \le C \mu(A)^{1 - 1/p}$ for all $A \subset s$, so $(f_n|_s)$ is uniformly integrable on $(s, \mu|_s)$; by Vitali's convergence theorem on the finite measure space $(s, \mu|_s)$, $\lVert f_n - f_0 \rVert_{L^1(\mu|_s)} \to 0$. Consequently, the sequence of bounded linear functionals $\Delta_n(g) := \int_\alpha (f_n - f_0) g \, d\mu$ on $L^q(\mu)$ has uniformly bounded operator norms $\lVert \Delta_n \rVert \le 2C$ and satisfies $\Delta_n(\mathbf{1}_s) \to 0$ for every measurable set $s$ with $\mu(s) < \infty$. Because $1 < q < \infty$, simple functions supported on sets of finite measure are dense in $L^q(\mu)$ for any measure $\mu$, so equicontinuity implies $\Delta_n(g) \to 0$ for every $g \in L^q(\mu)$.

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion is a conjunction of `MemLp f₀ p μ` and `∀ g : α → ℝ, MemLp g q μ → Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ))`, with no hidden existential witnesses.
- **Vacuity and junk values:** Because `f_n ∈ L^p(μ)`, `f₀ ∈ L^p(μ)`, and `g ∈ L^q(μ)` with `HolderConjugate p q`, both products `f n * g` and `f₀ * g` are genuinely Bochner integrable by Hölder's inequality, so the Bochner integrals in the conclusion never take their junk value `0` on non-integrable functions.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Weak-Limit-Of-AE-Limit.md` matches `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto` and `Challenges.AnalysisBase.Lp.AeLimits` (first theorem) exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`ENNReal.HolderConjugate`, `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm`, `Filter.Tendsto`, `MeasureTheory.integral`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Weak-Limit-Of-AE-Limit`.
