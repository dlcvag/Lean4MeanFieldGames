# Audit comparison: `Frechet-Superdifferential-Within`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 1.7 (`chapter1-HJ.tex`, lines 392–399).
- **Premises and definition in source:**
  - Open set $\Omega \subset \mathbb{R}^n$, function $u : \Omega \to \mathbb{R}$, point $x \in \Omega$.
  - $D^+ u(x) = \{ p \in \mathbb{R}^n : \limsup_{y \to x, y \in \Omega} \frac{u(y) - u(x) - p \cdot (y - x)}{|y - x|} \le 0 \}$, equivalently $\{ p \in \mathbb{R}^n : \forall \varepsilon > 0, \exists \delta > 0, \forall y \in \Omega \cap B(x, \delta), u(y) \le u(x) + p \cdot (y - x) + \varepsilon |y - x| \}$.
- **Extension under ruling R13 (4 December 2026) and `plan.md` section 14:**
  - Generalized to an arbitrary real inner product space $E$ and an arbitrary subset $\Omega \subseteq E$ using `𝓝[Ω] x`, so that `frechetSuperdiffWithin Ω u x` depends only on the values of $u$ on $\Omega$ (and agrees identically with `AnalysisBase.Convex.frechetSuperdiff u x` whenever $\Omega \in \mathcal{N}(x)$).

## Binder table

Target declaration: `PDEBase.HamiltonJacobi.frechetSuperdiffWithin` in `PDEBase.Spec.HamiltonJacobi.StaticViscosity`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | `ruled` | Generalizes $\mathbb{R}^n$ to a real inner product space under `plan.md` section 14 (verified: the $\varepsilon$-definition uses only `inner` and `‖·‖`, and `𝓝[Ω] x = 𝓝 x` when $\Omega \in \mathcal{N}(x)$). |
| `[NormedAddCommGroup E]` | `typing` | Normed additive group structure providing `‖y - x‖` and the topology for `𝓝[Ω] x`. |
| `[InnerProductSpace ℝ E]` | `ruled` | Real inner product structure supplying `inner ℝ p (y - x)`, generalizing $\mathbb{R}^n$ under `plan.md` section 14. |
| `(Ω : Set E)` | `ruled` | Subset $\Omega \subseteq E$ on which the relative superdifferential is taken (ruling R13 of 4 December 2026, `pending_decisions.md`, `docs/SPEC_CHANGES.md`; generalizes open $\Omega$ in Tran Definition 1.7, with the non-open extension disclosed in the note). |
| `(u : E → ℝ)` | `source` | Real-valued function $u$ (totalized on $E$; only values on $\Omega \cup \{x\}$ enter, and for $x \in \Omega$ only values on $\Omega$ enter). |
| `(x : E)` | `source` | Base point $x$ at which $D^+_\Omega u(x)$ is evaluated. |

## Definition verdicts

1. **Body:** PASS. `{p : E | ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[Ω] x, u y ≤ u x + inner ℝ p (y - x) + ε * ‖y - x‖}` is the exact $\varepsilon$-form of the relative Fréchet superdifferential; including `y = x` is harmless since `u x ≤ u x + 0 + 0` holds trivially.
2. **Carrier or type:** PASS. Returns `Set E`.
3. **Well-definedness independent of representatives:** PASS. No quotients or equivalence-class representatives appear; for $x \in \Omega$, membership depends only on the values of `u` on `Ω`.
4. **Characterization vs. mere consistency:** PASS. For $\Omega \in \mathcal{N}(x)$ (in particular, open $\Omega$ and $x \in \Omega$), `𝓝[Ω] x = 𝓝 x`, so this characterizes Tran's Definition 1.7 verbatim (equivalently via `limsup`, as proved in `Frechet-Differentials-Limsup-Characterization`). For non-open $\Omega$, the one-sided extension at boundary points and the behavior at isolated points / outside $\overline{\Omega}$ are transparently disclosed in Behaviour and Fidelity.
5. **Arbitrary choice / junk values:** PASS. Pure $\varepsilon$-predicate with no `Classical.choose`, `sSup`, `sInf`, `fderiv`, integral, or division.

## Source vs. note vs. Lean

- **Source against note:** Faithfully connects to Tran Definition 1.7 and transparently discloses the ruling R13 extension to non-open sets and the inner-product-space generalization.
- **Note against Lean:** Matches `PDEBase.HamiltonJacobi.frechetSuperdiffWithin` verbatim.

## Mechanical warnings

`mfg.py coherence` reports `1047 notes, 0 problems` and no warnings for `Frechet-Superdifferential-Within`.
