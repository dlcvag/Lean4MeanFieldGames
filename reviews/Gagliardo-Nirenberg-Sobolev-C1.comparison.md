Verdict: PASS

# Audit Comparison: Gagliardo-Nirenberg-Sobolev-C1

- **Note:** `vault/AnalysisBase/Sobolev/Gagliardo-Nirenberg-Sobolev-C1.md`
- **Lean declaration:** `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`
- **Fingerprint:** `f2daaaca679a19080b1d3dc381c369de6b95872c54ace38fad56ce7888e6dc39`
- **Sources:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 1, p. 277; Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Theorem 9.9, p. 278.

## Source Reconstruction

In Evans (2010), §5.6.1, Theorem 1 (p. 277), let $1 \le p < n$ (with $n \in \mathbb{N}$, forcing $n \ge 2$) and $p^* = np / (n - p)$. Then there exists a constant $C = C(p, n)$ depending only on $p$ and $n$ such that
$$
\|u\|_{L^{p^*}(\mathbb{R}^n)} \le C \|Du\|_{L^p(\mathbb{R}^n)}
$$
for all $u \in C^1_c(\mathbb{R}^n)$. Brezis (2011), Theorem 9.9 (p. 278) states the extension to $W^{1,p}(\mathbb{R}^n)$.

## Comparison

1. **Source vs. Note vs. Lean:** Exact match with Evans §5.6.1 Theorem 1. The title, Statement, and Fidelity explicitly state that this is the compactly supported $C^1$ version (not arbitrary $W^{1,p}(\mathbb{R}^n)$ equivalence classes).
2. **Constant dependence:** `C : ℝ` with `0 < C` is quantified before `u`, so it depends only on `n` and `p`, matching the source.
3. **Vacuity, junk values, and endpoints:**
   - `1 ≤ p` and `p < n` force `n ≥ 2`, finite `p`, strictly positive `n - p`, and finite `p* = n * p / (n - p)`, so there is no `ENNReal` division-by-zero or `∞/∞` junk.
   - `p = 1` is included; `p = n` is genuinely excluded because the inequality fails at $p = n \ge 2$.
   - `ContDiff ℝ 1 u` ensures `fderiv ℝ u` is the genuine Fréchet derivative everywhere (whose operator norm equals the Euclidean gradient norm on `EuclideanSpace ℝ (Fin n)`), and `HasCompactSupport u` ensures both `eLpNorm` values are finite.
4. **Coherence:** No coherence warnings for `Gagliardo-Nirenberg-Sobolev-C1`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ in Evans §5.6.1 Theorem 1. |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p$ in Evans §5.6.1 Theorem 1. |
| `(hp : 1 ≤ p)` | source | Lower exponent bound $1 \le p$ in Evans §5.6.1 Theorem 1. |
| `(hpn : p < n)` | source | Upper exponent bound $p < n$ in Evans §5.6.1 Theorem 1 (necessary since $p^* = \infty$ fails at $p = n \ge 2$). |
| `∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Test function $u : \mathbb{R}^n \to \mathbb{R}$ quantified uniformly inside the existence of $C$. |
| `ContDiff ℝ 1 u` | source | $C^1(\mathbb{R}^n)$ regularity hypothesis in Evans §5.6.1 Theorem 1. |
| `HasCompactSupport u` | source | Compact support hypothesis ($u \in C^1_c(\mathbb{R}^n)$) in Evans §5.6.1 Theorem 1. |
