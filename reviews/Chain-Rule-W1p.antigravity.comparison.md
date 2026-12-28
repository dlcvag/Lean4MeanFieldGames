Verdict: PASS

Note: `Chain-Rule-W1p` (`vault/AnalysisBase/Sobolev/Chain-Rule-W1p.md`)
Source: `brezisFunctionalAnalysisSobolev2010` — Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`literature/books/foundations/Brezis2011.pdf`), Section 9.1, Proposition 9.5, printed p. 270.
Challenge: `Challenges/AnalysisBase/Sobolev/BrezisSobolevCalculus.lean` (`AnalysisBase.Sobolev.w1p_exists_comp_contDiff`).

## Source premises

Brezis (2011), Proposition 9.5 (printed p. 270):
- $\Omega \subseteq \mathbb{R}^N$ is an open set (implicit standing setting of Section 9.1).
- $G \in C^1(\mathbb{R})$ satisfies $G(0) = 0$ and $\lvert G'(s) \rvert \le M$ for all $s \in \mathbb{R}$ for some constant $M$.
- $u \in W^{1,p}(\Omega)$ with $1 \le p \le \infty$.
- Conclusion: $G \circ u \in W^{1,p}(\Omega)$ and
  $$\frac{\partial}{\partial x_i}(G \circ u) = (G' \circ u)\frac{\partial u}{\partial x_i}, \qquad i = 1, 2, \dots, N.$$

Note: `paper_registry/misprints/Brezis2011.md` lists no misprints for Proposition 9.5.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | standing | Ambient space generalizing $\mathbb{R}^N$ |
| `[MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]` | standing | Finite-dimensional real inner product space with Borel measurable structure |
| `{mu : Measure E} [mu.IsAddHaarMeasure]` | standing | Additive Haar measure generalizing Lebesgue measure on $\mathbb{R}^N$ |
| `{Omega : Opens E}` | source | Open subset $\Omega$ of the ambient space |
| `{p : ENNReal} [Fact (1 ≤ p)]` | source | Integrability exponent $1 \le p \le \infty$ (since `p : ENNReal` allows `⊤`) |
| `{F : ℝ → ℝ}` | source | Composition function $G : \mathbb{R} \to \mathbb{R}$ |
| `(hF : ContDiff ℝ 1 F)` | source | Matches $G \in C^1(\mathbb{R})$ |
| `(hF0 : F 0 = 0)` | source | Matches $G(0) = 0$ |
| `{M : ℝ} (hM : ∀ t, abs (deriv F t) ≤ M)` | source | Matches $\lvert G'(s) \rvert \le M$ for all $s \in \mathbb{R}$; `deriv F` agrees with the classical derivative because $F \in C^1(\mathbb{R})$ |
| `(u : W1p mu Omega p)` | source | Matches $u \in W^{1,p}(\Omega)$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** Asserts `∃ v : W1p mu Omega p` such that `TauCeti.W1p.value v =ᵐ[mu.restrict Omega] (fun x => F (TauCeti.W1p.value u x))` and `TauCeti.W1p.gradient v =ᵐ[mu.restrict Omega] (fun x => deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x)`. Because elements of `W1p` are Sobolev equivalence classes paired with value and gradient `Lp` elements, existence of `v` with these almost-everywhere identities on `Omega` faithfully expresses $G \circ u \in W^{1,p}(\Omega)$ and $\partial_i(G \circ u) = (G' \circ u)\partial_i u$ for all $i$.
- **Junk values:** `deriv F` is evaluated on a `ContDiff ℝ 1 F` function, so it is everywhere differentiable and returns the true derivative without junk values. No division by zero or unverified integral occurs.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g. $E = \mathbb{R}^N$, `Omega = ⊤`, $F = \mathrm{id}$, $M = 1$ gives $v = u$ up to a.e. equality).
