Verdict: PASS

Note: `Gagliardo-Nirenberg-Sobolev-Whole-Space` (`vault/AnalysisBase/Sobolev/Gagliardo-Nirenberg-Sobolev-Whole-Space.md`)
Source: `brezisFunctionalAnalysisSobolev2010` — Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`literature/books/foundations/Brezis2011.pdf`), Section 9.3, Theorem 9.9, printed p. 278.
Challenge: `Challenges/AnalysisBase/Sobolev/BrezisSobolevWholeSpace.lean` (`AnalysisBase.Sobolev.w1p_eLpNorm_le_gradient_wholeSpace`).

## Source premises

Brezis (2011), Theorem 9.9 (printed p. 278):
- Ambient space is $\mathbb{R}^N$ with Lebesgue measure (standing setting of Section 9.3.A).
- $1 \le p < N$.
- $p^\star$ is defined by $1/p^\star = 1/p - 1/N$.
- Conclusion: $W^{1,p}(\mathbb{R}^N) \subset L^{p^\star}(\mathbb{R}^N)$, and there exists a constant $C = C(p, N)$ such that
  $$\lVert u \rVert_{p^\star} \le C \lVert \nabla u \rVert_p \qquad \forall u \in W^{1,p}(\mathbb{R}^N).$$

Note: `paper_registry/misprints/Brezis2011.md` lists no misprints for Theorem 9.9.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | standing | Ambient space generalizing $\mathbb{R}^N$ |
| `[MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]` | standing | Finite-dimensional real inner product space of dimension $N = \operatorname{finrank}_{\mathbb{R}}(E)$ |
| `{mu : Measure E} [mu.IsAddHaarMeasure]` | standing | Additive Haar measure generalizing Lebesgue measure on $\mathbb{R}^N$ |
| `{p pstar : ENNReal}` | source | Sobolev exponents $p$ and $p^\star$ |
| `[Fact (1 ≤ p)]` | source | Matches $1 \le p$ |
| `(hpstar : pstar ≠ ⊤)` | source | Together with `hexp` and `1 ≤ p`, forces $p < N$, $N \ge 2$, and $p^\star < \infty$ |
| `(hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)` | source | Matches $1/p^\star = 1/p - 1/N$ |
| `(u : W1p mu ⊤ p)` | source | Matches $u \in W^{1,p}(\mathbb{R}^N)$ |

## Conclusion, junk values, and vacuity

- **Conclusion and constant dependence:** States `eLpNorm (TauCeti.W1p.value u : E → ℝ) pstar mu ≤ SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖TauCeti.W1p.gradient u‖ₑ`. Because `SNormLESNormFDerivOfEqConst ℝ mu p.toReal` has type `ℝ≥0` (so it is finite and depends only on `E`, `mu`, and `p`, hence on $p, N$ when `mu = volume`), and `‖TauCeti.W1p.gradient u‖ₑ` is finite for $u \in W^{1,p}(E)$, this establishes both $u \in L^{p^\star}(E)$ and inequality (17). As recorded in `## Fidelity` of the note, the continuous injection $W^{1,p} \subset L^{p^\star}$ follows immediately since $\lVert \nabla u \rVert_p \le \lVert u \rVert_{W^{1,p}}$.
- **Junk values:** Both sides use `TauCeti.W1p.value u` and `TauCeti.W1p.gradient u` (elements of `Lp`), with no `fderiv` or integral junk. When $N = 0$ or $N = 1$ with $1 \le p$, `hexp` and `hpstar ≠ ⊤` are impossible; for $N \ge 2$ and $1 \le p < N$, `p.toReal = p` has no truncation.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $E = \mathbb{R}^3$, $p = 2$, $p^\star = 6$, `mu = volume`).
