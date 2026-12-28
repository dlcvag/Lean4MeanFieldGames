# Fidelity Audit Comparison: `Weak-Limit-Of-L1-Limit`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Exercise 4.16, question 2 (printed p. 123).

- **Measure space and exponents:** Let $(\Omega, \mathcal{M}, \mu)$ be a measure space (in Brezis Chapter 4, a $\sigma$-finite measure space) and let $1 < p < \infty$, with $q = p/(p-1) \in (1, \infty)$ its Hölder conjugate exponent ($1/p + 1/q = 1$).
- **Sequence and hypotheses:** Let $(f_n)_{n \in \mathbb{N}}$ be a sequence in $L^p(\Omega, \mu)$ and $f_0 : \Omega \to \mathbb{R}$ a measurable function such that:
  1. $(f_n)$ is bounded in $L^p(\Omega, \mu)$ ($\sup_n \lVert f_n \rVert_{L^p(\mu)} \le C < \infty$), and
  2. $\lVert f_n - f_0 \rVert_{L^1(\mu)} \to 0$ as $n \to \infty$.
- **Conclusion:** $f_0 \in L^p(\Omega, \mu)$ and $f_n \rightharpoonup f_0$ weakly in $\sigma(L^p, L^q)$, meaning that for every $g \in L^q(\Omega, \mu)$,
  $$\lim_{n \to \infty} \int_\Omega f_n(x) g(x) \, d\mu(x) = \int_\Omega f_0(x) g(x) \, d\mu(x).$$

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `typing` | Carrier type of the measure space. |
| `{_ : MeasurableSpace α}` | `typing` | Measurable space structure on `α`. |
| `{μ : Measure α}` | `ruled` | General measure on `α` (not requiring $\sigma$-finiteness), allowed by `plan.md` section 14 where no geometry enters (independent proof sketch below). |
| `{p q : ℝ≥0∞}` | `source` | Extended nonnegative real exponents $p, q$. |
| `[ENNReal.HolderConjugate p q]` | `source` | Hölder conjugacy $1/p + 1/q = 1$. |
| `(hp : 1 < p)` | `source` | Strict lower bound $1 < p$. |
| `(_hp_top : p ≠ ∞)` | `source` | Finiteness $p < \infty$. |
| `{f : ℕ → α → ℝ}` | `source` | Sequence of functions $(f_n)_{n \in \mathbb{N}}$. |
| `{f₀ : α → ℝ}` | `source` | $L^1(\mu)$ limit function $f_0$. |
| `(hf : ∀ n, MemLp (f n) p μ)` | `source` | Hypothesis $f_n \in L^p(\mu)$ for all $n$. |
| `(hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)` | `source` | Uniform $L^p(\mu)$ norm bound on $(f_n)$. |
| `(hf₀ : AEStronglyMeasurable f₀ μ)` | `standing` | Standing measurability of $f_0$ implicit in writing $\lVert f_n - f_0 \rVert_{L^1(\mu)}$. |
| `(hL1 : Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0))` | `source` | Convergence $f_n \to f_0$ in $L^1(\mu)$. |

### Independent Proof Sketch for the `plan.md` Section 14 Generalization

For any measure space $(\alpha, \mu)$ and $1 < p < \infty$, since $\lVert f_n - f_0 \rVert_{L^1(\mu)} \to 0$, $f_n$ converges to $f_0$ in measure (`tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top`). By lower semicontinuity of the $L^p(\mu)$ norm under convergence in measure (via Fatou's lemma along an a.e. convergent subsequence), $\lVert f_0 \rVert_{L^p(\mu)} \le C < \infty$, which together with `hf₀` gives $f_0 \in L^p(\mu)$. Furthermore, for any measurable set $s \subset \alpha$ of finite measure, $\lVert f_n - f_0 \rVert_{L^1(\mu|_s)} \le \lVert f_n - f_0 \rVert_{L^1(\mu)} \to 0$, so the functionals $\Delta_n(g) := \int_\alpha (f_n - f_0) g \, d\mu$ on $L^q(\mu)$ satisfy $\Delta_n(\mathbf{1}_s) \to 0$ and have uniformly bounded norms $\lVert \Delta_n \rVert \le 2C$. Since $1 < q < \infty$, simple functions supported on sets of finite measure are dense in $L^q(\mu)$, so equicontinuity yields $\Delta_n(g) \to 0$ for all $g \in L^q(\mu)$.

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion is a conjunction of `MemLp f₀ p μ` and `∀ g : α → ℝ, MemLp g q μ → Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ))`, with no hidden existential witnesses.
- **Vacuity and junk values:** Because `f_n` and `f₀` are `AEStronglyMeasurable`, `f_n - f₀` is `AEStronglyMeasurable`, so `eLpNorm (f n - f₀) 1 μ` in `hL1` never takes a non-measurable junk value. In the conclusion, `f_n ∈ L^p(μ)`, `f₀ ∈ L^p(μ)`, and `g ∈ L^q(μ)` ensure via Hölder's inequality that `f n * g` and `f₀ * g` are Bochner integrable.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Weak-Limit-Of-L1-Limit.md` matches `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1` and `Challenges.AnalysisBase.Lp.AeLimits` (second theorem) exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`ENNReal.HolderConjugate`, `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm`, `MeasureTheory.AEStronglyMeasurable`, `Filter.Tendsto`, `MeasureTheory.integral`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Weak-Limit-Of-L1-Limit`.
