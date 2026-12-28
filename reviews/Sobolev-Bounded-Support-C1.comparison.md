Verdict: PASS

# Audit Comparison: Sobolev-Bounded-Support-C1

- **Note:** `vault/AnalysisBase/Sobolev/Sobolev-Bounded-Support-C1.md`
- **Lean declaration:** `AnalysisBase.Sobolev.sobolev_bounded_support_c1`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1`
- **Fingerprint:** `df29b2149e1a2cd24218c2595622ad5c24fcece0c6e388d4066ab2d64eda7e54`
- **Source:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 3, p. 279.

## Source Reconstruction

In Evans (2010), §5.6.1, Theorem 3 (p. 279), let $U \subset \mathbb{R}^n$ be a bounded open set, $1 \le p < n$, and $1 \le q \le p^* = np/(n-p)$. Then there exists a constant $C = C(p, q, n, U)$ such that
$$
\|u\|_{L^q(U)} \le C \|Du\|_{L^p(U)}
$$
for all $u \in W^{1,p}_0(U)$.

## Comparison

1. **Restricted-statement check:** The title, Statement, and Fidelity explicitly state that this declaration restricts Evans §5.6.1 Theorem 3 to globally $C^1$ functions with compact topological support contained in $U$ ($C^1_c(U)$), rather than arbitrary $W^{1,p}_0(U)$ equivalence classes. The Statement is true as written, and Fidelity explains what Evans proves and that this note proves the $C^1_c(U)$ case. This satisfies all three conditions of the restricted-statement ruling (`decided 22 November 2026 in plan.md section 7`).
2. **Note vs. Lean:** Exact match. Quantifier order, constant dependence (`C > 0` depending on `n, U, p, q`, independent of `u`), support containment `tsupport u ⊆ U`, and restricted Lebesgue measure `volume.restrict U` match the Statement and Fidelity accurately.
3. **Vacuity, junk values, and endpoints:**
   - All valid endpoints ($p = 1$, $q = 1$, $q = p^*$) are included, and $p < n$ is genuinely necessary ($p = n \ge 2$ fails).
   - `1 ≤ p < n` and `1 ≤ q ≤ p*` force `n ≥ 2`, `n - p > 0`, and finite `p, q, p*`, avoiding any `ENNReal` division-by-zero or `∞/∞` junk.
   - `ContDiff ℝ 1 u` and `HasCompactSupport u` ensure genuine classical derivatives and finite norms.
4. **Coherence:** No coherence warnings for `Sobolev-Bounded-Support-C1`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ in Evans §5.6.1 Theorem 3. |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | source | Domain $U \subset \mathbb{R}^n$ in Evans §5.6.1 Theorem 3. |
| `(hU_open : IsOpen U)` | source | Openness of $U$ in Evans §5.6.1 Theorem 3. |
| `(hU_bdd : Bornology.IsBounded U)` | source | Boundedness of $U$ in Evans §5.6.1 Theorem 3. |
| `{p q : ℝ≥0∞}` | source | Exponents $p$ and $q$ in Evans §5.6.1 Theorem 3. |
| `(hp : 1 ≤ p)` | source | Lower bound $1 \le p$ in Evans §5.6.1 Theorem 3. |
| `(hpn : p < n)` | source | Upper bound $p < n$ in Evans §5.6.1 Theorem 3 (necessary since $p = n \ge 2$ fails). |
| `(hq : 1 ≤ q)` | source | Lower bound $1 \le q$ in Evans §5.6.1 Theorem 3. |
| `(hq_le : q ≤ n * p / (n - p))` | source | Upper bound $q \le p^*$ in Evans §5.6.1 Theorem 3. |
| `∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Test function quantified uniformly inside the existence of $C$. |
| `ContDiff ℝ 1 u` | ruled | Restriction to $C^1$ functions as a stepping-stone estimate (decided 22 November 2026 in plan.md section 7). |
| `HasCompactSupport u` | ruled | Restriction to compactly supported functions as a stepping-stone estimate (decided 22 November 2026 in plan.md section 7). |
| `tsupport u ⊆ U` | ruled | Support contained in $U$ ($C^1_c(U)$ restriction, decided 22 November 2026 in plan.md section 7). |
