Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 2.2, property (i), (2.2.3), (2.2.6), and (2.2.7), printed p. 13:

- $B_t$ is a Gaussian process: for all $0 \le t_1 \le \cdots \le t_k$, $Z = (B_{t_1}, \dots, B_{t_k}) \in \mathbb R^{nk}$ has a multinormal distribution:
  $$E^x \exp\left(i \sum_{j=1}^{nk} u_j Z_j\right) = \exp\left(-\tfrac12 \sum_{j,m} u_j c_{jm} u_m + i \sum_j u_j M_j\right) \quad (2.2.3)$$
  with mean $M = E^x[Z] = (x, x, \dots, x) \in \mathbb R^{nk}$ (2.2.6) and block covariance matrix $C$ whose $(a, b)$-block is $\min(t_a, t_b) I_n$ (2.2.7).

## Declarations

`Challenges.AnalysisBase.Stochastic.BrownianMotionGaussian` states:

1. `AnalysisBase.Stochastic.IsPreBrownianMotion.isGaussianProcess`:
```lean
theorem IsPreBrownianMotion.isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) :
    IsGaussianProcess B P
```

2. `AnalysisBase.Stochastic.IsPreBrownianMotion.covariance_eval_coord`:
```lean
theorem IsPreBrownianMotion.covariance_eval_coord {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (s t : ℝ≥0) (i j : Fin n) :
    cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; P] = if i = j then min (s : ℝ) t else 0
```

3. `AnalysisBase.Stochastic.IsPreBrownianMotion.hasLaw_multivariateGaussian`:
```lean
theorem IsPreBrownianMotion.hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {k : ℕ} (t : Fin k → ℝ≥0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin k × Fin n ↦ B (t p.1) ω p.2))
      (multivariateGaussian (WithLp.toLp 2 (fun p : Fin k × Fin n ↦ x p.2))
        (Matrix.of fun p q : Fin k × Fin n ↦ if p.2 = q.2 then min (t p.1 : ℝ) (t q.1) else 0))
      P
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Underlying measurable sample space $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb R^n$. |
| `{B}`, `{x}`, `{P}` | source | Process $B$, starting point $x \in \mathbb R^n$, measure $P^x$. |
| `hB : IsPreBrownianMotion B x P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate definition of pre-Brownian motion; only laws are used, covering Brownian motion. |
| `s t : ℝ≥0`, `i j : Fin n` | source | Times $s, t \ge 0$ and coordinate indices $i, j \in \{1, \dots, n\}$ for the entries of (2.2.7). |
| `{k : ℕ}`, `t : Fin k → ℝ≥0` | source | Finite family of times $t_1, \dots, t_k \ge 0$ (allowing unordered and repeated times strictly generalizes $0 \le t_1 \le \cdots \le t_k$). |

## Conclusion and non-vacuity

- In Mathlib, `multivariateGaussian M C` reduces to the Dirac mass at $M$ if $C$ is not positive semidefinite; here $C_{(a,i),(b,j)} = \min(t_a, t_b)\delta_{ij}$ is genuinely positive semidefinite (since it is the covariance matrix of $Z$, $u^{\mathsf T} C u = \mathrm{Var}\langle u, Z \rangle \ge 0$), so the law is the genuine multinormal distribution matching (2.2.3) via `charFun_multivariateGaussian`.
- `HasLaw` includes `AEMeasurable`, and `cov` is non-vacuous because each coordinate $B_s^{(i)}$ is in $L^2(P)$.
- Indexing by `Fin k × Fin n` reproduces Øksendal's block-by-block listing in (2.2.6)–(2.2.7).
- General Gaussian facts (2.2.4)–(2.2.5) (from Appendix A) are appropriately omitted and noted in the vault note.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Brownian-Motion-Gaussian.md` matches all three declarations and documents the positive semidefiniteness of $C$, indexing, and relation to (2.2.3)–(2.2.7).

## Verdict

Verdict: PASS.
