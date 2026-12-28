---
type: "theorem"
title: "Hilbert-Schmidt Eigenfunction Expansion Theorem"
summary: "For a Hermitian-symmetric L^2 kernel with uniformly L^2-bounded slices, every function in the range of the integral operator admits an absolutely and uniformly convergent eigenfunction expansion."
tags: ["analysis", "functional-analysis", "hilbert-spaces", "integral-operators", "spectral-theory"]
aliases: ["Friedman Theorem 6.9.1", "Hilbert-Schmidt Expansion Theorem"]
lean: ["AnalysisBase.FunctionalAnalysis.hilbertSchmidt_expansion"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(X, \mu)$ be a $\sigma$-finite measure space, let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $K \in L^2(X \times X, \mu \times \mu)$ satisfy:
- $K(x, y) = \overline{K(y, x)}$ for $(\mu \times \mu)$-almost every $(x, y) \in X \times X$;
- for every $x \in X$, the slice $y \mapsto K(x, y)$ belongs to $L^2(X, \mu)$;
- there exists $C \in \mathbb{R}$ such that $\int_X \lvert K(x, y) \rvert^2 \, d\mu(y) \le C$ for every $x \in X$.

Let $A$ be the [[Hilbert-Schmidt-Integral-Operator]] associated with $K$. Then there exist an index set $S \subseteq \mathbb{N}$ (either $\{0, \dots, N - 1\}$ for some $N \in \mathbb{N}$ or all of $\mathbb{N}$), nonzero real eigenvalues $(\lambda_m)_{m \in S}$ with $\lvert \lambda_m \rvert$ antitone, and functions $\varphi_m \in L^2(X, \mu; \mathbb{K})$ forming an orthonormal family of eigenvectors of $A$ with $A[\varphi_m] = \lambda_m [\varphi_m]$ and satisfying the pointwise integral equation

$$\int_X K(x, y) \varphi_m(y) \, d\mu(y) = \lambda_m \varphi_m(x) \qquad \text{for every } x \in X$$

(with $y \mapsto K(x, y) \varphi_m(y)$ $\mu$-integrable for every $x \in X$), such that for every $g \in L^2(X, \mu; \mathbb{K})$, setting $f = A g$ and $c_m = \langle \varphi_m, f \rangle_{L^2(\mu)}$:
- $\sum_{m \in S} \lvert c_m \varphi_m(x) \rvert$ converges for every $x \in X$ and converges uniformly on $X$;
- $\sum_{m \in S} c_m \varphi_m(x)$ converges uniformly on $X$;
- $\sum_{m \in S} c_m [\varphi_m] = f$ in $L^2(X, \mu; \mathbb{K})$;
- for every $x \in X$, $y \mapsto K(x, y) g(y)$ is $\mu$-integrable, and the uniform sum $x \mapsto \sum_{m \in S} c_m \varphi_m(x)$ agrees $\mu$-almost everywhere with $f$ and with $x \mapsto \int_X K(x, y) g(y) \, d\mu(y)$.

## Why it matters

The Hilbert–Schmidt expansion theorem upgrades $L^2$ spectral convergence to absolute and uniform pointwise convergence for functions in the range of a self-adjoint integral operator, providing the foundation for eigenfunction expansions of elliptic boundary-value problems.

## Proof idea

Since $A$ is compact and self-adjoint, its nonzero eigenvalues are real, finite-multiplicity, and countable (enumerable in nonincreasing order of $\lvert \lambda_m \rvert$), and its eigenvectors span $(\ker A)^\perp$. Defining canonical pointwise representatives $\varphi_m(x) = \lambda_m^{-1} \int_X K(x, y) e_m(y) \, d\mu(y)$ and using $c_m = \lambda_m \langle e_m, g \rangle$, Bessel's inequality for the slices $K(x, \cdot)$ gives $\sum_{m \in S} \lvert \lambda_m \varphi_m(x) \rvert^2 \le C$. Cauchy–Schwarz then bounds the tail $\sum_{m \notin s} \lvert c_m \varphi_m(x) \rvert \le \sqrt{C} \bigl(\sum_{m \notin s} \lvert \langle e_m, g \rangle \rvert^2\bigr)^{1/2}$ uniformly in $x$, proving uniform absolute convergence.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Section 6.9, Theorem 6.9.1, printed pp. 238–239 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). As noted in the proposal, Mathlib's inner product `⟪φ_m, f⟫_𝕜` is conjugate-linear in the first argument (matching Friedman's `(f, φ_m)`). Under purely measurable hypotheses, the uniform sum equals $\int_X K(x, y) g(y)\,d\mu(y)$ $\mu$-almost everywhere (everywhere equality can fail on a single-point modification of $K$, whereas `hilbertSchmidt_expansion_continuous` proves everywhere equality when $K$ is continuous and $\mu$ is positive on nonempty open sets). The challenge `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion` states the target independently. The definition `hilbertSchmidtOperator` now lives in `Spec/`, as logged in `docs/SPEC_CHANGES.md`. Vacuity check: holds for any Hermitian-symmetric $L^2$ kernel with uniformly $L^2$-bounded slices, and explicit `Integrable` conclusions ensure Bochner integrals are non-vacuous.

**A misprint of the source, and the reading used.** Friedman's equation (6.9.3) and Theorem 6.9.1 say that the series converges absolutely and uniformly to $f(x)=\int_\Omega K(x,y)g(y)\,dy$, which read at every $x$ is false under the book's own hypotheses (a measurable Hermitian kernel with the uniform row bound (6.9.2), and no continuity). For example, on $\Omega=(0,1)$ let $K(x,y)=1$ if exactly one of $x,y$ equals $1/2$ and $0$ otherwise: it satisfies the hypotheses with $C=1$ and is zero almost everywhere, so $A=0$, there are no nonzero eigenvalues and the series is $0$, while at $x=1/2$ with $g\equiv1$ the integral is $1$. The formal statement does not claim it. It uses this reading: the series converges absolutely and uniformly, its sum is $f=Ag$ in $L^2$, and it equals the integral $\int_X K(x,y)g(y)\,d\mu(y)$ for $\mu$-almost every $x$; equality at every point is the continuous case, `hilbertSchmidt_expansion_continuous`. The book's setting is a bounded open $\Omega\subseteq\mathbb{R}^n$ with Lebesgue measure, and the statement here is on a general $\sigma$-finite measure space, so it generalizes the printed setting. The slip is row 1 of `paper_registry/misprints/Friedman1982.md`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion`

**Lean:** `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_expansion`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtExpansion`

```lean
AnalysisBase.FunctionalAnalysis.hilbertSchmidt_expansion.{u_1, u_2} {X : Type u_1} {𝕜 : Type u_2}
  [MeasurableSpace X] [RCLike 𝕜] (μ : MeasureTheory.Measure X) [MeasureTheory.SigmaFinite μ]
  (K : X × X → 𝕜) (hK : MeasureTheory.MemLp K 2 (μ.prod μ))
  (hK_symm : K =ᵐ[μ.prod μ] fun p => (starRingEnd 𝕜) (K p.swap))
  (hK_sec : ∀ (x : X), MeasureTheory.MemLp (fun y => K (x, y)) 2 μ)
  (hK_bdd : ∃ C, ∀ (x : X), ∫ (y : X), ‖K (x, y)‖ ^ 2 ∂μ ≤ C) :
  have A := AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator μ μ K hK;
  ∃ S lam φ,
    ∃ (hφ : ∀ (m : ↑S), MeasureTheory.MemLp (φ m) 2 μ),
      ((∃ N, S = Set.Iio N) ∨ S = Set.univ) ∧
        (∀ (m : ↑S), lam m ≠ 0) ∧
          (Antitone fun m => |lam m|) ∧
            (Orthonormal 𝕜 fun m => MeasureTheory.MemLp.toLp (φ m) ⋯) ∧
              (∀ (m : ↑S),
                  A (MeasureTheory.MemLp.toLp (φ m) ⋯) =
                    ↑(lam m) • MeasureTheory.MemLp.toLp (φ m) ⋯) ∧
                (∀ (m : ↑S) (x : X),
                    MeasureTheory.Integrable (fun y => K (x, y) * φ m y) μ ∧
                      ∫ (y : X), K (x, y) * φ m y ∂μ = ↑(lam m) * φ m x) ∧
                  ∀ (g : ↥(MeasureTheory.Lp 𝕜 2 μ)),
                    have f := A g;
                    have c := fun m => inner 𝕜 (MeasureTheory.MemLp.toLp (φ m) ⋯) f;
                    (∀ (x : X), Summable fun m => ‖c m * φ m x‖) ∧
                      TendstoUniformly (fun s x => ∑ m ∈ s, ‖c m * φ m x‖)
                          (fun x => ∑' (m : ↑S), ‖c m * φ m x‖) Filter.atTop ∧
                        TendstoUniformly (fun s x => ∑ m ∈ s, c m * φ m x)
                            (fun x => ∑' (m : ↑S), c m * φ m x) Filter.atTop ∧
                          HasSum (fun m => c m • MeasureTheory.MemLp.toLp (φ m) ⋯) f ∧
                            (∀ (x : X), MeasureTheory.Integrable (fun y => K (x, y) * ↑↑g y) μ) ∧
                              (fun x => ∑' (m : ↑S), c m * φ m x) =ᵐ[μ] ↑↑f ∧
                                (fun x => ∑' (m : ↑S), c m * φ m x) =ᵐ[μ] fun x =>
                                  ∫ (y : X), K (x, y) * ↑↑g y ∂μ
```

**Proof record:** [[Hilbert-Schmidt-Expansion.proof]]

## Lean dependencies

- [[Hilbert-Schmidt-Integral-Operator]]
<!-- generated:end -->
