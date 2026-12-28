Verdict: PASS

# Audit Comparison: FGU-Power-Growth-Assumption

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Power-Growth-Assumption.md`
- **Lean declarations:** `StationaryMFGChallenge.Hamiltonian.HypothesisPowerGrowth` (and `.mk`, `.C`, `.α`, `.β`, in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `5b49925d40f5ba5cb1932dbf5fee4c9f4f027b30ef2d47629a399331f9675252`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Assumption `onH.powergrowth` (lines 457–466), equations `(eq:assH.upper.simple)`, `(eq:assH.DpH.upper.simple)`, `(eq:assH.lower.simple)`.

## Source Reconstruction

In `FGU-monotone_revised.tex`, Assumption `onH.powergrowth` (lines 457–466) states that $H$ satisfies `(H1)` (`a:regularityH`), and there exist $C > 0$, $\alpha > 1$, and $\beta > 0$ such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$ ($m > 0$):
1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$;
2. $|D_p H(x, p, m)| \le C(|p|^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1)$;
3. $H(x, p, m) \ge \frac{1}{C} |p|^\alpha - C(m^\beta + 1)$.

## Definition Verdicts

1. **Body:** `HypothesisPowerGrowth H DpH` bundles `C, α, β : ℝ` with `0 < C`, `1 < α`, `0 < β` and the three almost-everywhere growth inequalities (`H_zero_momentum_upper`, `DpH_upper`, `H_lower`) for `0 < m` and all `p : Point d`. **PASS.**
2. **Carrier / type:** Data-carrying `Type` structure so downstream theorem statements read `hpow.α` and `hpow.β` to form $\bar{\beta}$ and $\bar{\gamma}$, adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** All three inequalities are stated `∀ᵐ x ∂cubeMeasure d`, so invariant under modifying `H` and `DpH` on null sets of `x`. **PASS.**
4. **Characterization vs. mere consistency:** Faithfully characterizes Assumption `onH.powergrowth` (modulo the recorded Palomar representation choices: sup norm on `Point d` equivalent to Euclidean norm up to constant $\sqrt{d}$ recorded in `FGU-SUP-NORM`, cube model `[0, 1)^d` recorded in `FGU-CUBE-MODEL`, and `(H1)` supplied via `HypothesisMonotone`). **PASS.**
5. **Arbitrary choice / junk values:** None. Under `0 < C`, `1 < α`, `0 < β`, and `0 < m`, `C > 0` avoids division by zero, `m > 0` makes all real powers of `m` well-defined, and `α > 1` makes `α` and `α - 1` strictly positive (so `0 ^ (...) = 0` at `p = 0`). No `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for `HypothesisPowerGrowth` and its projections `.mk`, `.C`, `.α`, `.β`. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Power-Growth-Assumption`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025 Assumption `onH.powergrowth`. |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in Assumption `onH.powergrowth` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in Assumption `onH.powergrowth`. |
| `C : ℝ` | source | Growth constant $C$ in Assumption `onH.powergrowth`. |
| `α : ℝ` | source | Momentum growth exponent $\alpha$ in Assumption `onH.powergrowth`. |
| `β : ℝ` | source | Density growth exponent $\beta$ in Assumption `onH.powergrowth`. |
| `hC : 0 < C` | source | Positivity $C > 0$ in Assumption `onH.powergrowth`. |
| `hα : 1 < α` | source | $\alpha > 1$ in Assumption `onH.powergrowth`. |
| `hβ : 0 < β` | source | $\beta > 0$ in Assumption `onH.powergrowth`. |
| `H_zero_momentum_upper` | source | Upper bound `(eq:assH.upper.simple)` on $H(x, 0, m)$ for a.e. $x$ and $m > 0$. |
| `DpH_upper` | source | Upper bound `(eq:assH.DpH.upper.simple)` on $D_p H(x, p, m)$ (sup norm on `Point d` recorded in `docs/SPEC_CHANGES.md` / `FGU-SUP-NORM`). |
| `H_lower` | source | Lower bound `(eq:assH.lower.simple)` on $H(x, p, m)$ (sup norm on `Point d` recorded in `docs/SPEC_CHANGES.md` / `FGU-SUP-NORM`). |
