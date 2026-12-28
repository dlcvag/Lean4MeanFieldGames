Verdict: PASS

## Source reconstruction (`project-lemma`)

`Convex-Negative-Power-Product` (`vault/AnalysisBase/Convex/Convex-Negative-Power-Product.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma generalized from the two-factor argument in a paper formalization, with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

Let $U = \{x : \iota \to \mathbb{R} \mid \forall i,\, 0 < x_i\}$, which is convex as an intersection of open half-spaces. For each $x \in U$ and $i \in s$, $x_i > 0$ implies $x_i^{a_i} = \exp(a_i \log x_i)$, so
$$\prod_{i \in s} x_i^{a_i} = \exp\!\left(\sum_{i \in s} a_i \log x_i\right).$$
Because $\log$ is concave on $(0, \infty)$ and $a_i \le 0$, each coordinate map $x \mapsto a_i \log x_i$ is convex on $U$, and a finite sum of convex functions (including the empty sum $0$ when $s = \emptyset$, yielding the constant function $1$) is convex on $U$. Since $\exp : \mathbb{R} \to \mathbb{R}$ is convex and monotone nondecreasing, $x \mapsto \exp\bigl(\sum_{i \in s} a_i \log x_i\bigr)$ is convex on $U$. The two-factor statement $(p_1, p_2) \mapsto p_1^a p_2^b$ on $(0, \infty) \times (0, \infty)$ is the special case $s = \{0, 1\} \subseteq \mathrm{Fin}\,2$ (or follows by the same $\exp(a \log p_1 + b \log p_2)$ argument).

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Convex/Convex-Negative-Power-Product.md`):** States that for any finite family of nonpositive exponents $a_i \le 0$, $x \mapsto \prod_{i \in s} x_i^{a_i}$ is convex on $\{x \mid \forall i,\, x_i > 0\}$, together with the two-factor specialization $(x, y) \mapsto x^a y^b$ on $(0,\infty) \times (0,\infty)$.
- **Challenge (`Challenges/AnalysisBase/Convex/PowerProduct.lean:18-25`):**
  - `AnalysisBase.Convex.convexOn_prod_rpow_pi {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, a i ≤ 0) : ConvexOn ℝ {x : ι → ℝ | ∀ i, 0 < x i} (fun x => ∏ i ∈ s, x i ^ a i)`
  - `AnalysisBase.Convex.convexOn_rpow_mul_rpow {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b)`
- **Match:** Exact match between note and both Lean declarations (`Finset.univ` recovers the full product when $\iota$ is finite).

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $a = b = -1$ (or $0$) gives $p_1^{-1} p_2^{-1}$ convex on $(0,\infty)^2$; $x = (1, 1)$ lies in the domain.
- **Junk values:** Positivity $0 < x_i$ (and `Ioi 0 ×ˢ Ioi 0`) avoids `Real.rpow` junk behavior at $0$ or negative bases for non-integer negative exponents.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{ι : Type*}` | typing | Index type for the finite product `convexOn_prod_rpow_pi`. |
| `(s : Finset ι)` | ruled (plan.md section 7) | Finite index subset in the `project-lemma` generalization. |
| `(a : ι → ℝ)` | ruled (plan.md section 7) | Family of real exponents for the `project-lemma`. |
| `(ha : ∀ i, a i ≤ 0)` | ruled (plan.md section 7) | Nonpositivity ensures convexity of each $a_i \log x_i$ term. |
| `{a b : ℝ}` | ruled (plan.md section 7) | Real exponents in the two-factor corollary `convexOn_rpow_mul_rpow`. |
| `(ha : a ≤ 0)` | ruled (plan.md section 7) | Nonpositivity of first exponent in the two-factor corollary. |
| `(hb : b ≤ 0)` | ruled (plan.md section 7) | Nonpositivity of second exponent in the two-factor corollary. |
