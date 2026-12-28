Verdict: PASS

Note: `Change-Of-Variables-W1p` (`vault/AnalysisBase/Sobolev/Change-Of-Variables-W1p.md`)
Source: `brezisFunctionalAnalysisSobolev2010` — Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`literature/books/foundations/Brezis2011.pdf`), Section 9.1, Proposition 9.6, printed pp. 270–271.
Challenge: `Challenges/AnalysisBase/Sobolev/BrezisSobolevCalculus.lean` (`AnalysisBase.Sobolev.w1p_exists_comp_c1Diffeo`).

## Source premises

Brezis (2011), Proposition 9.6 (printed pp. 270–271, including footnote 6):
- $\Omega, \Omega' \subseteq \mathbb{R}^N$ are two open sets.
- $H : \Omega' \to \Omega$ is a bijective map ($x = H(y)$) such that $H \in C^1(\Omega')$, $H^{-1} \in C^1(\Omega)$, $\operatorname{Jac} H \in L^\infty(\Omega')$, and $\operatorname{Jac} H^{-1} \in L^\infty(\Omega)$ (where footnote 6 defines $\operatorname{Jac} H$ as the Jacobian matrix $(\partial H_i / \partial y_j) \in L^\infty(\Omega')^{N \times N}$).
- $u \in W^{1,p}(\Omega)$ with $1 \le p \le \infty$.
- Conclusion: $u \circ H \in W^{1,p}(\Omega')$ and
  $$\frac{\partial}{\partial y_j}(u(H(y))) = \sum_i \frac{\partial u}{\partial x_i}(H(y))\frac{\partial H_i}{\partial y_j}(y) \qquad \forall j = 1, 2, \dots, N.$$

Note: `paper_registry/misprints/Brezis2011.md` lists no misprints for Proposition 9.6.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | standing | Ambient space generalizing $\mathbb{R}^N$ |
| `[MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]` | standing | Finite-dimensional real inner product space with Borel measurable structure |
| `{mu : Measure E} [mu.IsAddHaarMeasure]` | standing | Additive Haar measure generalizing Lebesgue measure on $\mathbb{R}^N$ |
| `{U V : Opens E}` | source | Open sets $\Omega'$ (`U`) and $\Omega$ (`V`) |
| `{p : ENNReal} [Fact (1 ≤ p)]` | source | Integrability exponent $1 \le p \le \infty$ |
| `{Ψ g : E → E}` | source | Diffeomorphism $H : \Omega' \to \Omega$ (`Ψ`) and its inverse $H^{-1} : \Omega \to \Omega'$ (`g`) extended arbitrarily outside $U, V$ |
| `(hΨ : ContDiffOn ℝ 1 Ψ U) (hg : ContDiffOn ℝ 1 g V)` | source | Matches $H \in C^1(\Omega')$ and $H^{-1} \in C^1(\Omega)$ |
| `(hgΨ : ∀ x ∈ (U : Set E), g (Ψ x) = x) (hΨg : ∀ y ∈ (V : Set E), Ψ (g y) = y)` | source | Together with mapping hypotheses, expresses that $\Psi : U \to V$ is bijective with inverse $g : V \to U$ |
| `(hΨmaps : ∀ x ∈ (U : Set E), Ψ x ∈ (V : Set E)) (hgmaps : ∀ y ∈ (V : Set E), g y ∈ (U : Set E))` | source | Maps $U$ into $V$ and $V$ into $U$, completing the bijection $U \leftrightarrow V$ |
| `{M K : ℝ≥0}` | source | $L^\infty$ bounds on the derivatives of $H$ and $H^{-1}$ |
| `(hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ x‖ ≤ M)` | source | Matches $\operatorname{Jac} H \in L^\infty(\Omega')$: since $D\Psi$ is continuous on open $U$, boundedness in operator norm is equivalent to essential boundedness of the Jacobian matrix entries |
| `(hK : ∀ y ∈ (V : Set E), ‖fderiv ℝ g y‖ ≤ K)` | source | Matches $\operatorname{Jac} H^{-1} \in L^\infty(\Omega)$ |
| `(u : W1p mu V p)` | source | Matches $u \in W^{1,p}(\Omega)$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** Asserts `∃ w : W1p mu U p` such that `TauCeti.W1p.value w =ᵐ[mu.restrict U] (fun x => TauCeti.W1p.value u (Ψ x))` and `TauCeti.W1p.gradient w =ᵐ[mu.restrict U] (fun x => (fderiv ℝ Ψ x).adjoint (TauCeti.W1p.gradient u (Ψ x)))`. In an orthonormal basis, the Hilbert adjoint $(D\Psi(x))^T (\nabla u(\Psi(x)))$ has $j$-th coordinate $\sum_i (\partial_{x_i} u)(\Psi(x))\,\partial_{y_j} \Psi_i(x)$, matching Brezis's formula identically. Note that `(u : W1p mu V p)` has value defined a.e. on $V$, and because $\Psi$ is a $C^1$-diffeomorphism with bounded inverse derivative, preimages of $\mu$-null sets in $V$ are $\mu$-null in $U$, so `TauCeti.W1p.value u ∘ Ψ` and `TauCeti.W1p.gradient u ∘ Ψ` are independent of representatives $\mu$-a.e. on $U$.
- **Junk values:** `fderiv ℝ Ψ x` and `fderiv ℝ g y` are evaluated only for $x \in U$ and $y \in V$, where $\Psi$ and $g$ are `ContDiffOn ℝ 1` on open sets, so `fderiv` equals the true Fréchet derivative with no junk values.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $U = V = \mathbb{R}^N$ or any open set, $\Psi = g = \mathrm{id}$, $M = K = 1$, giving $w = u$ up to a.e. equality).
