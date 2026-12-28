Verdict: PASS

# Fidelity Audit: `Ball-Sobolev-Poincare`

- **Note:** `vault/AnalysisBase/Sobolev/Ball-Sobolev-Poincare.md`
- **Lean declaration:** `AnalysisBase.Sobolev.ball_sobolev_poincare`
- **Challenge:** `Challenges/AnalysisBase/Sobolev/BallSobolevPoincare.lean`
- **Specs:** `lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean`, `lean/AnalysisBase/Interface/Sobolev/Boundary.lean`
- **Source:** `evansgariepy2015` — L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §4.5.2, Theorem 4.9, printed pp. 165–166.

## Premises first (from the source)

Before comparing the note or the Lean declaration, Theorem 4.9 (p. 165) states:

- For each $1 \le p < n$, there exists a constant $C_2$, depending only on $p$ and $n$, such that
  $$\left(\fint_{B(x, r)} \lvert f - (f)_{x, r} \rvert^{p^*}\,dy\right)^{1/p^*} \le C_2\,r \left(\fint_{B(x, r)} \lvert Df \rvert^p\,dy\right)^{1/p}$$
  for all balls $B(x, r) \subseteq \mathbb{R}^n$ ($r > 0$) and all $f \in W^{1, p}(B^\circ(x, r))$, where
  $$p^* = \frac{np}{n - p}, \qquad (f)_{x, r} = \fint_{B(x, r)} f\,dy.$$
- Note that $1 \le p < n$ forces $n \ge 2$. In the proof of Theorem 6.2 (p. 261), the book cites this result as "Theorem 4.9, (ii)" although Theorem 4.9 has no parts (recorded as misprint 5 in `paper_registry/misprints/EvansGariepy2015.md`).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{n : ℕ}` | source | Writes the ambient dimension as $N = n + 1$; with `hp` and `hpn`, this forces $N \ge 2$, matching $1 \le p < N$ in Theorem 4.9. |
| `{p : ℝ}` | source | Integrability exponent $p$. |
| `(hp : 1 ≤ p)` | source | Lower bound $1 \le p$ of Theorem 4.9. |
| `(hpn : p < (n : ℝ) + 1)` | source | Strict upper bound $p < N = n + 1$ of Theorem 4.9 (ensures $N \ge 2$ and positive denominator $N - p > 0$). |
| `[Fact (1 ≤ ENNReal.ofReal p)]` | typing | Typeclass witness required to form `W1p volume _ (ENNReal.ofReal p)`. |
| `(x : Ambient (n + 1))` | source | Ball centre $x \in \mathbb{R}^{n+1}$ (quantified inside `∃ C`). |
| `{r : ℝ}` | source | Ball radius $r$ (quantified inside `∃ C`). |
| `(_ : 0 < r)` | source | Positivity $r > 0$ so $B(x, r)$ is a genuine ball with positive finite volume. |
| `(u : W1p volume ⟨ball x r, isOpen_ball⟩ (ENNReal.ofReal p))` | source | $u \in W^{1, p}(B^\circ(x, r))$ (quantified inside `∃ C`), where `Ambient (n + 1) = EuclideanSpace ℝ (Fin (n + 1))`. |

## Detailed comparison

1. **Constant dependencies:** `∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x {r}, 0 < r → ∀ u, ...` places `C` strictly before `x`, `r`, and `u`, so `C` is a finite nonnegative real constant depending only on `n` (i.e., dimension $N = n + 1$) and `p`, matching Theorem 4.9's $C_2 = C_2(p, N)$.
2. **Exponents and norms:**
   - $p^* = \frac{(n+1)p}{(n+1)-p}$ and $1/p^* = \frac{(n+1)-p}{(n+1)p}$ have strictly positive denominators since `hpn : p < (n : ℝ) + 1` and `hp : 1 ≤ p`.
   - `TauCeti.W1p.gradient u` uses the Riesz identification with $\mathbb{R}^{n+1}$, so `‖TauCeti.W1p.gradient u y‖ₑ` is the Euclidean norm $\lvert \nabla u(y) \rvert$.
3. **Averages, finiteness, and junk values:**
   - Both sides use the lower Lebesgue average `⨍⁻` over the open ball `Metric.ball x r` (whose boundary is Lebesgue null), read in `ℝ≥0∞`. Finiteness of the left-hand side is therefore part of the claim whenever the right-hand side is finite (which holds automatically for `u ∈ W^{1,p}(B(x, r))`).
   - The real set average `⨍ z in ball x r, TauCeti.W1p.value u z` is the genuine mean because `ball x r` has positive finite volume (`r > 0`) and `u ∈ L^p(B) ⊆ L^1(B)`.
   - No `fderiv` or unguarded division appears.
4. **Misprint note:** As recorded in `paper_registry/misprints/EvansGariepy2015.md` (row 5), the proof of Theorem 6.2 on p. 261 cites "Theorem 4.9, (ii)", though Theorem 4.9 has a single unnumbered statement.
5. **Vacuity and fidelity:** Non-vacuous (e.g., `n = 1`, `p = 1`, `x = 0`, `r = 1`, constant `u = 0`). The vault note's `## Fidelity` section accurately documents the `N = n + 1` indexing, `lintegral` form, `C : ℝ≥0∞` with `C ≠ ⊤`, and alternative proof route via Lipschitz-domain Poincaré–Sobolev inequality.
