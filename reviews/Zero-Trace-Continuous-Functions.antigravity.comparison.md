Verdict: PASS

Note: `Zero-Trace-Continuous-Functions` (`vault/AnalysisBase/Sobolev/Zero-Trace-Continuous-Functions.md`)
Source: `brezisFunctionalAnalysisSobolev2010` — Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`literature/books/foundations/Brezis2011.pdf`), Section 9.4, Theorem 9.17, printed p. 288.
Challenge: `Challenges/AnalysisBase/Sobolev/BrezisZeroTrace.lean` (`AnalysisBase.Sobolev.mem_w1p0Submodule_iff_forall_frontier_eq_zero`).

## Source premises

Brezis (2011), Theorem 9.17 (printed p. 288):
- $\Omega \subseteq \mathbb{R}^N$ is an open set of class $C^1$ (bounded or not).
- $u \in W^{1,p}(\Omega) \cap C(\overline{\Omega})$ with $1 \le p < \infty$.
- Conclusion: the following properties are equivalent:
  (i) $u = 0$ on $\partial\Omega$,
  (ii) $u \in W^{1,p}_0(\Omega)$.

Note: `paper_registry/misprints/Brezis2011.md` lists no misprints for Theorem 9.17.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | standing | Dimension $N = n + 1 \ge 1$ of `Ambient (n + 1)` with Lebesgue `volume` |
| `{Ω : Opens (Ambient (n + 1))}` | source | Open set $\Omega \subseteq \mathbb{R}^N$ |
| `{p : ℝ≥0∞} [Fact (1 ≤ p)]` | source | Integrability exponent with $1 \le p$ |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | ruled (plan.md, section 7, restricted statements) | Bounded domain restriction stated plainly in the summary, Statement, and `## Fidelity` (omitting unbounded $C^1$ domains) |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | source | Generalizes $\Omega$ of class $C^1$ (`HasC1Boundary` implies `HasLipschitzBoundary`) |
| `(hp : p ≠ ⊤)` | source | Matches $p < \infty$ in Brezis Theorem 9.17 (the equivalence fails at $p = \infty$) |
| `(u : W1p volume Ω p)` | source | Matches $u \in W^{1,p}(\Omega)$ |
| `{f : Ambient (n + 1) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (Ambient (n + 1)))))` | source | Continuous representative on $\overline{\Omega}$ matching $u \in C(\overline{\Omega})$ |
| `(huf : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] f)` | source | Identifies the a.e. Sobolev class `value u` with the continuous representative `f` on $\Omega$ |

## Conclusion, junk values, and vacuity

- **Conclusion:** Asserts `u ∈ w1p0Submodule volume Ω p ↔ ∀ z ∈ frontier (Ω : Set (Ambient (n + 1))), f z = 0`. By Remark 18 of Brezis (p. 287), $W^{1,p}_0(\Omega)$ defined as the closure of $C^1_c(\Omega)$ coincides with the closure of $C^\infty_c(\Omega)$ (`w1p0Submodule`), and vanishing of `f` on `frontier Ω` is invariant under changing `f` off $\overline{\Omega}$ because `f` is continuous on `closure Ω` and $\partial\Omega = \operatorname{frontier}\Omega \subseteq \operatorname{closure}\Omega$ (since `Ω` is open, any two continuous functions on `closure Ω` agreeing a.e. on `Ω` agree everywhere on `closure Ω`, as every neighborhood in `closure Ω` meets `Ω` in a nonempty open set of positive Lebesgue measure).
- **Junk values:** No `fderiv`, division by zero, or unverified integrals occur.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (on the unit ball with $p = 2$, $f = 1$ fails the right-hand side while $f(x) = \operatorname{dist}(x, \partial\Omega)$ satisfies it).
