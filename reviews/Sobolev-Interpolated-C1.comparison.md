Verdict: PASS

# Audit Comparison: Sobolev-Interpolated-C1

- **Note:** `vault/AnalysisBase/Sobolev/Sobolev-Interpolated-C1.md`
- **Lean declaration:** `AnalysisBase.Sobolev.sobolev_interpolated_c1`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`
- **Fingerprint:** `505512e5acf34812ab228773846610cbf54b61f878baad7dbf3665ea4237f890`
- **Source:** Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Corollary 9.10, p. 281.

## Source Reconstruction

In Brezis (2011), Corollary 9.10 (p. 281), let $1 \le p < n$ and $p \le q \le p^* = np/(n-p)$. Then $W^{1,p}(\mathbb{R}^n) \hookrightarrow L^q(\mathbb{R}^n)$ continuously, i.e., there exists a constant $C = C(n, p, q) > 0$ such that
$$
\|u\|_{L^q(\mathbb{R}^n)} \le C\left(\|u\|_{L^p(\mathbb{R}^n)} + \|Du\|_{L^p(\mathbb{R}^n)}\right)
$$
for all $u \in W^{1,p}(\mathbb{R}^n)$.

## Comparison

1. **Restricted-statement check:** The title, Statement, and Fidelity explicitly state that this declaration restricts Brezis Corollary 9.10 to globally $C^1$ functions with compact support ($C^1_c(\mathbb{R}^n)$), rather than arbitrary $W^{1,p}(\mathbb{R}^n)$ equivalence classes. The Statement is true as written, and Fidelity explains what Brezis proves and that this note proves the $C^1_c(\mathbb{R}^n)$ case (as well as the finite-dimensional equivalence between Brezis's coordinate-sum derivative norm and the Euclidean operator norm of `fderiv ℝ u`). This satisfies all three conditions of the restricted-statement ruling (`decided 22 November 2026 in plan.md section 7`).
2. **Note vs. Lean:** Exact match. Quantifier order, constant dependence (`C > 0` depending only on `n, p, q`, uniform in `u`), and the `eLpNorm` inequality match verbatim.
3. **Vacuity, junk values, and endpoints:**
   - All valid endpoints ($p = 1$, $q = p$, $q = p^*$) are included, and $p < n$ is genuinely necessary ($p = n \ge 2$ fails at $q = \infty$).
   - `1 ≤ p < n` and `p ≤ q ≤ p*` force `n ≥ 2`, `n - p > 0`, and finite `p, q, p*`, avoiding any `ENNReal` division-by-zero or `∞/∞` junk.
   - `ContDiff ℝ 1 u` and `HasCompactSupport u` ensure genuine classical derivatives and finite norms.
4. **Coherence:** No coherence warnings for `Sobolev-Interpolated-C1`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ in Brezis Corollary 9.10. |
| `{p q : ℝ≥0∞}` | source | Exponents $p$ and $q$ in Brezis Corollary 9.10. |
| `(hp : 1 ≤ p)` | source | Lower bound $1 \le p$ in Brezis Corollary 9.10. |
| `(hpn : p < n)` | source | Upper bound $p < n$ in Brezis Corollary 9.10 (necessary since $p = n \ge 2$ fails). |
| `(hpq : p ≤ q)` | source | Lower bound $p \le q$ in Brezis Corollary 9.10. |
| `(hq_le : q ≤ n * p / (n - p))` | source | Upper bound $q \le p^*$ in Brezis Corollary 9.10. |
| `∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Test function quantified uniformly inside the existence of $C$. |
| `ContDiff ℝ 1 u` | ruled | Restriction to $C^1$ functions as a stepping-stone estimate (decided 22 November 2026 in plan.md section 7). |
| `HasCompactSupport u` | ruled | Restriction to compactly supported functions as a stepping-stone estimate (decided 22 November 2026 in plan.md section 7). |
