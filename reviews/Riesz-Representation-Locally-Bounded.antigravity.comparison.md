Verdict: PASS

## Source premises and quantifiers

Source: L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), `literature/books/foundations/EvansGariepy2015.pdf`, Section 1.8, Theorem 1.38 and Definition 1.30 (printed pp. 59–63), together with Theorem 5.1 (p. 195):
- **Linear functional:** Let $L : C_c(\mathbb{R}^n; \mathbb{R}^m) \to \mathbb{R}$ be a linear functional satisfying
  $$\sup\{L(f) \mid f \in C_c(\mathbb{R}^n; \mathbb{R}^m),\ \lvert f\rvert \le 1,\ \mathrm{spt}(f) \subseteq K\} < \infty$$
  for every compact set $K \subset \mathbb{R}^n$.
- **Conclusions (Theorem 1.38 & Definition 1.30):** There exist a Radon measure $\mu$ on $\mathbb{R}^n$ and a $\mu$-measurable function $\sigma : \mathbb{R}^n \to \mathbb{R}^m$ such that:
  1. $\lvert\sigma(x)\rvert = 1$ for $\mu$-a.e. $x$,
  2. $L(f) = \int_{\mathbb{R}^n} f \cdot \sigma\, d\mu$ for all $f \in C_c(\mathbb{R}^n; \mathbb{R}^m)$, and
  3. for every open $V \subset \mathbb{R}^n$, $\mu(V) = \sup\{L(g) \mid g \in C_c(\mathbb{R}^n; \mathbb{R}^m),\ \lvert g\rvert \le 1,\ \mathrm{spt}(g) \subseteq V\}$.

## Proof sketch (locally compact second countable Hausdorff generalization)

To verify `riesz_representation_radon_locallyCompact` under `plan.md` section 14 (which extends Theorem 1.38 from $\mathbb{R}^n$ to any second countable, locally compact Hausdorff space $X$ with Borel $\sigma$-algebra, needed when applying Theorem 1.38 to an open $U \subseteq \mathbb{R}^n$ in Theorem 5.1, p. 195):
1. Define the variation functional $\lambda(f) := \sup\{\lvert L(g)\rvert : g \in C_c(X; \mathbb{E}^m),\ \lvert g\rvert \le f\}$ on $C_c(X; \mathbb{R}_{\ge 0})$; by local boundedness of $L$ on $\mathrm{tsupport}(f)$ and the decomposition $g = g_1 + g_2$ with $g_i = (f_i/(f_1 + f_2)) g$ where $f_1 + f_2 > 0$, $\lambda$ is $\mathbb{R}_{\ge 0}$-linear.
2. Apply Mathlib's Riesz–Markov–Kakutani theorem (`NNRealRMK.rieszMeasure`) to obtain a regular Borel measure $\mu$ with $\int f\, d\mu = \lambda(f)$ for all $f \in C_c(X; \mathbb{R}_{\ge 0})$. Since $X$ is second countable and locally compact Hausdorff, $X$ is $\sigma$-compact and $\mu$ is finite on compacts, hence $\sigma$-finite. Inner regularity on open sets plus Urysohn cutoff functions recover $\mu(V) = \sup_{g} \max(L(g), 0)$.
3. For each coordinate $e_j$ of $\mathbb{E}^m$, $f \mapsto L(f e_j)$ is bounded by $\lVert f\rVert_{L^1(\mu)}$, extends by Hahn–Banach to $L^1(\mu)$, and is represented by $\sigma_j \in L^\infty(\mu)$ via $(L^1)^* = L^\infty$ for $\sigma$-finite measures; setting $\sigma = \sum_j \sigma_j e_j$ gives `Integrable (fun x => inner ℝ (f x) (σ x)) μ` and $L(f) = \int \langle f, \sigma\rangle\, d\mu$. Density of $C_c(X; \mathbb{E}^m)$ in $L^1(\mu; \mathbb{E}^m)$ together with $\int_s \lvert\sigma\rvert\, d\mu = \mu(s)$ yields $\lvert\sigma\rvert = 1$ $\mu$-a.e.

## Statement and note comparison

Checked against `vault/AnalysisBase/FunctionalAnalysis/Riesz-Representation-Locally-Bounded.md` and `Challenges/AnalysisBase/FunctionalAnalysis/LocalVectorRiesz.lean:44-89`:

- **Euclidean theorem (`riesz_representation_radon`):** Matches Theorem 1.38 + Definition 1.30 on `𝔼 n → 𝔼 m` (`n, m : ℕ`), adding anti-junk `Integrable (fun x => inner ℝ (f x) (σ x)) μ`. On `𝔼 n`, `μ.Regular` agrees with the book's Radon measure on Borel sets. `tsupport` is the closure of $\{f \ne 0\}$, and the one-sided sup over $\mathrm{ENNReal.ofReal (L ↑g)}$ handles `g = 0` (`≥ 0`) and agrees with `|L|` via $g \mapsto -g$.
- **Uniqueness (`riesz_representation_unique`):** Proves `μ = μ' ∧ σ =ᵐ[μ] σ'` without assuming `hL` (`[IsFiniteMeasureOnCompacts]` suffices), formalizing the uniqueness presupposed by Definition 1.30.
- **Locally compact form (`riesz_representation_radon_locallyCompact`):** Cleanly generalizes `𝔼 n` to second countable, locally compact Hausdorff Borel space `X`, matching Theorem 5.1's application on open $U \subseteq \mathbb{R}^n$.
- **Constants and witnesses:** `(μ, σ)` depend only on `(n/X, m, L)`.
- **Non-vacuity and coherence:** Verified with $L(f) = \int_{\mathbb{R}} f\, dx$ on $C_c(\mathbb{R}; \mathbb{R})$ ($\mu = \mathcal{L}^1$, $\sigma \equiv 1$); edge cases $n = 0$ and $m = 0$ hold (`μ = 0` when $m = 0$). No mechanical coherence warnings.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n m : ℕ}` | standing | Ambient domain and codomain dimensions (`EvansGariepy2015`, Section 1.8, p. 59). |
| `{X : Type*}`, `[TopologicalSpace X]`, `[T2Space X]`, `[LocallyCompactSpace X]`, `[SecondCountableTopology X]`, `[MeasurableSpace X]`, `[BorelSpace X]` | ruled (plan.md section 14) | Locally compact second countable Hausdorff Borel setting generalizing `ℝⁿ` in `riesz_representation_radon_locallyCompact` (used for open $U \subseteq \mathbb{R}^n$ in Theorem 5.1, p. 195). |
| `(L : C_c(𝔼 n, 𝔼 m) →ₗ[ℝ] ℝ)` / `(L : C_c(X, 𝔼 m) →ₗ[ℝ] ℝ)` | source | Linear functional on compactly supported continuous maps (Theorem 1.38, p. 59). |
| `(hL : ∀ K, IsCompact K → ∃ C, ∀ f, (∀ x, ‖f x‖ ≤ 1) → tsupport f ⊆ K → L f ≤ C)` | source | Local boundedness condition `(⋆)` on each compact set `K` (Theorem 1.38, p. 59). |
| `{μ μ' : Measure (𝔼 n)}`, `{σ σ' : 𝔼 n → 𝔼 m}`, `[IsFiniteMeasureOnCompacts μ]`, `[IsFiniteMeasureOnCompacts μ']`, `(hσ ...)`, `(hσ1 ...)`, `(hL ...)`, `(hσ' ...)`, `(hσ1' ...)`, `(hL' ...)` | source | Competing representing Radon pairs `(μ, σ)` and `(μ', σ')` in `riesz_representation_unique` (Definition 1.30 / Theorem 1.38, p. 59). |
