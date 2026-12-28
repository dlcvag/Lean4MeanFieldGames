# Fidelity comparison: `Weak-LSC-Convex-Integral`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Corollary 3.9 (p. 61) and its application to convex integral functionals (also Ekeland and Témam (1999), Chapter VIII):
- **Setting:** $(\Omega, \mathcal{A}, \mu)$ is a measure space, $E$ is a finite-dimensional real normed space, and $1 \le p \le \infty$.
- **Premises:** $f : E \to [0, \infty)$ is convex (hence continuous on the finite-dimensional space $E$), $\theta : \Omega \to [0, \infty)$ is $\mu$-a.e. measurable and nonnegative, $(u_n)_{n \in \mathbb{N}}$ is a sequence in $L^p(\mu; E)$, $u_0 \in L^p(\mu; E)$, and $u_n \rightharpoonup u_0$ weakly in $L^p(\mu; E)$ (i.e. $g(u_n) \to g(u_0)$ for every $g \in (L^p(\mu; E))^*$).
- **Conclusion:**
  $$\int_\Omega \theta(x) \, f(u_0(x)) \, d\mu(x) \le \liminf_{n \to \infty} \int_\Omega \theta(x) \, f(u_n(x)) \, d\mu(x)$$
  in $[0, \infty]$.

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Let $(\Omega, \mu)$ be a measure space, let $E$ be a finite-dimensional real normed space, let $1 \le p \le \infty$, let $f : E \to [0, \infty)$ be convex, and let $\theta \ge 0$ be almost everywhere measurable. If $u_n \to u$ weakly in $L^p(\mu; E)$, then $\int_\Omega \theta \, f(u) \, d\mu \le \liminf_{n \to \infty} \int_\Omega \theta \, f(u_n) \, d\mu$, where the integrals are in $[0, \infty]$." This matches the standard convex integral consequence of Brezis Corollary 3.9 and Fatou's lemma.
- **Note vs. Lean (`AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto`):**
  The Lean theorem states:
  ```lean
  theorem lintegral_le_liminf_of_weakly_tendsto {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ v, 0 ≤ f v)
      {θ : α → ℝ} (hθ : AEStronglyMeasurable θ μ) (hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)
      {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℕ → Lp E p μ} {u₀ : Lp E p μ}
      (hweak : ∀ g : StrongDual ℝ (Lp E p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀))) :
      ∫⁻ x, ENNReal.ofReal (θ x * f (u₀ x)) ∂μ ≤
        liminf (fun n => ∫⁻ x, ENNReal.ofReal (θ x * f (u n x)) ∂μ) atTop
  ```
  - Challenge and library signatures match identically.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{α : Type*}` | `typing` | Carrier type of the measure space $\Omega$ |
| `{_ : MeasurableSpace α}` | `standing` | Measurable space structure on $\alpha$ |
| `{μ : Measure α}` | `source` | Measure $\mu$ on $\alpha$ |
| `{E : Type*}` | `typing` | Carrier type of the target normed space $E$ |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$ |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$ |
| `[FiniteDimensional ℝ E]` | `source` | Finite-dimensionality of $E$ |
| `{f : E → ℝ}` | `source` | Convex integrand $f : E \to \mathbb{R}$ |
| `(hf : ConvexOn ℝ Set.univ f)` | `source` | Convexity of $f$ on $E$ |
| `(hf0 : ∀ v, 0 ≤ f v)` | `source` | Nonnegativity of $f$ |
| `{θ : α → ℝ}` | `source` | Weight function $\theta : \alpha \to \mathbb{R}$ |
| `(hθ : AEStronglyMeasurable θ μ)` | `source` | Almost everywhere measurability of $\theta$ |
| `(hθ0 : ∀ᵐ x ∂μ, 0 ≤ θ x)` | `source` | Almost everywhere nonnegativity of $\theta$ |
| `{p : ℝ≥0∞}` | `source` | Exponent $p \in [1, \infty]$ |
| `[Fact (1 ≤ p)]` | `source` | Condition $1 \le p$ |
| `{u : ℕ → Lp E p μ}` | `source` | Sequence $(u_n)_{n \in \mathbb{N}}$ in $L^p(\mu; E)$ |
| `{u₀ : Lp E p μ}` | `source` | Weak limit $u_0 \in L^p(\mu; E)$ |
| `(hweak : ∀ g : StrongDual ℝ (Lp E p μ), Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀)))` | `source` | Weak convergence $u_n \rightharpoonup u_0$ in $L^p(\mu; E)$ |

## Witness Dependency and Definition Closure Check

- **Theorem witness dependency:** Inequality in `ℝ≥0∞` with no existential witnesses.
- **Definitions in closure:** Uses only Mathlib's `ConvexOn`, `AEStronglyMeasurable`, `Lp`, `StrongDual`, `Tendsto`, `lintegral`, and `liminf`. No project-defined definitions appear in the statement.
- **Vacuity / junk values:**
  - Because `lintegral` (`∫⁻`) in `ℝ≥0∞` is used with a nonnegative a.e.-measurable integrand `ENNReal.ofReal (θ x * f (v x))` (where `f` is continuous since `hf : ConvexOn ℝ Set.univ f` on `[FiniteDimensional ℝ E]`), there is no Bochner-integral integrability trap or `0` junk value.
  - Because `θ x ≥ 0` a.e. (`hθ0`) and `f (v x) ≥ 0` everywhere (`hf0`), `θ x * f (v x) ≥ 0` a.e., so `ENNReal.ofReal` does not truncate negative values to `0`.
  - Because `ℝ≥0∞` is a complete lattice, `Filter.liminf` is always well-defined without needing a coboundedness/boundedness side-condition.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
