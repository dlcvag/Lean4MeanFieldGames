Verdict: PASS

# Audit Comparison: FGU-Congestion-Growth-Assumption

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Congestion-Growth-Assumption.md`
- **Lean declarations:** `StationaryMFGChallenge.Hamiltonian.HypothesisCongestionGrowth` (and `.mk`, `.C`, `.α`, `.β`, `.τ`, in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `6ddcdcbedd9a0661fca7a5651d73deabc37b2e4cde7008c7027f141b33f8433c`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Assumption `onH.congestiongrowth` (lines 468–475), equations `(eq:assH.upper.congestion)`, `(eq:assH.DpH.upper.congestion)`, `(eq:assH.lower.congestion)`, and `(H3)` (`a:mDpHat0`).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Assumption `onH.congestiongrowth` (lines 468–475) states that $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ satisfies `(H1)` (`a:regularityH`) and `(H3)` (`a:mDpHat0`), and there exist $C > 0$, $\alpha > 1$, $\beta > 0$, and $\tau \in [0, 1]$ such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$ ($m > 0$):
1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$;
2. $|D_p H(x, p, m)| \le C\left(\frac{1}{m} + \frac{1}{m^\tau}\right)|p|^{\alpha(1 + \tau/\beta) - 1} + C\left(m^{\beta - \beta/\alpha} + \frac{1}{m}\right)$;
3. $H(x, p, m) \ge \frac{1}{C}\left(\frac{1}{m^\tau + 1}\right)|p|^{\alpha(1 + \tau/\beta)} - C(m^\beta + 1)$.

## Definition Verdicts

1. **Body:** `HypothesisCongestionGrowth H DpH J` bundles the four real constants `C, α, β, τ` with their exact parameter bounds (`0 < C`, `1 < α`, `0 < β`, `0 ≤ τ ∧ τ ≤ 1`), the continuous flux extension `ContinuousFluxExtension DpH J` (matching `(H3)`), and the three almost-everywhere growth inequalities (`H_zero_momentum_upper`, `DpH_upper`, `H_lower`) for `0 < m` and all `p : Point d`. **PASS.**
2. **Carrier / type:** Data-carrying `Type` structure parameterized by `{d : ℕ}` and `(H DpH J)` so downstream theorem statements can read `hcong.α` and `hcong.β` to form $\bar{\beta} = \beta + 1$ and $\bar{\gamma} = \alpha(\beta + 1)/\beta$. Matches the Palomar challenge adopted verbatim (logged in `docs/SPEC_CHANGES.md` and `paper_registry/FerreiraGomesUcer2025.toml`). **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on functions `Point d → Point d → ℝ → ℝ` (and `Point d`) on `[0, 1)^d` with `cubeMeasure d`; the three inequalities are stated `∀ᵐ x ∂cubeMeasure d`, so changing values on a null set of `x` does not affect validity. **PASS.**
4. **Characterization vs. mere consistency:** Faithfully characterizes Assumption `onH.congestiongrowth` (modulo the recorded Palomar representation choices: sup norm on `Point d = Fin d → ℝ` equivalent to Euclidean norm up to constant $\sqrt{d}$ as recorded in `FGU-SUP-NORM`, cube model `[0,1)^d` recorded in `FGU-CUBE-MODEL`, supplied flux `J` pinned down by `ContinuousFluxExtension` recorded in `FGU-FLUX`, and `(H1)` supplied separately via `HypothesisMonotone`). All differences are transparently documented in Fidelity and `paper_registry/FerreiraGomesUcer2025.toml`. **PASS.**
5. **Arbitrary choice / junk values:** None. Under `0 < C`, `1 < α`, `0 < β`, `0 ≤ τ ≤ 1`, and `0 < m`, all denominators (`C`, `m`, `m ^ τ`, `m ^ τ + 1`) are strictly positive, and the momentum exponents `α * (1 + τ / β) > 1` and `α * (1 + τ / β) - 1 > 0` are strictly positive (so `0 ^ (...) = 0` at `p = 0`). No `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for `HypothesisCongestionGrowth` and its projections `.mk`, `.C`, `.α`, `.β`, `.τ`. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Congestion-Growth-Assumption`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025 Assumption `onH.congestiongrowth`. |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in Assumption `onH.congestiongrowth` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in Assumption `onH.congestiongrowth`. |
| `(J : Point d → Point d → ℝ → Point d)` | ruled | Supplied limiting flux $J$, pinned down on $m \ge 0$ by `ContinuousFluxExtension` (recorded in `docs/SPEC_CHANGES.md` and `FGU-FLUX`). |
| `C : ℝ` | source | Growth constant $C$ in Assumption `onH.congestiongrowth`. |
| `α : ℝ` | source | Momentum growth exponent $\alpha$ in Assumption `onH.congestiongrowth`. |
| `β : ℝ` | source | Density growth exponent $\beta$ in Assumption `onH.congestiongrowth`. |
| `τ : ℝ` | source | Congestion exponent $\tau$ in Assumption `onH.congestiongrowth`. |
| `hC : 0 < C` | source | Positivity $C > 0$ in Assumption `onH.congestiongrowth`. |
| `hα : 1 < α` | source | $\alpha > 1$ in Assumption `onH.congestiongrowth`. |
| `hβ : 0 < β` | source | $\beta > 0$ in Assumption `onH.congestiongrowth`. |
| `hτ : 0 ≤ τ ∧ τ ≤ 1` | source | $\tau \in [0, 1]$ in Assumption `onH.congestiongrowth`. |
| `flux_extension : ContinuousFluxExtension DpH J` | source | Condition `(H3)` (`a:mDpHat0`) required in Assumption `onH.congestiongrowth`. |
| `H_zero_momentum_upper` | source | Upper bound `(eq:assH.upper.congestion)` on $H(x, 0, m)$ for a.e. $x$ and $m > 0$. |
| `DpH_upper` | source | Upper bound `(eq:assH.DpH.upper.congestion)` on $D_p H(x, p, m)$ (sup norm on `Point d` recorded in `docs/SPEC_CHANGES.md` / `FGU-SUP-NORM`). |
| `H_lower` | source | Lower bound `(eq:assH.lower.congestion)` on $H(x, p, m)$ (sup norm on `Point d` recorded in `docs/SPEC_CHANGES.md` / `FGU-SUP-NORM`). |
