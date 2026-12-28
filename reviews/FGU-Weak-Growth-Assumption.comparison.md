Verdict: PASS

# Audit Comparison: FGU-Weak-Growth-Assumption

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Weak-Growth-Assumption.md`
- **Lean declarations:** `StationaryMFGChallenge.Hamiltonian.HypothesisWeakGrowth` (and `.mk`, `.C`, `.α`, `.β`, `.f`, in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `59a4f7470c5e1222019e55a07f0d49c0b431d57f9b56742330b43a9fd3d79a96`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Assumption `onH.weakgrowth` (lines 477–486), equations `(eq:assH.upper.weak)`, `(eq:assH.DpH.upper.weak)`, `(eq:assH.lower.weak)`.

## Source Reconstruction

In `FGU-monotone_revised.tex`, Assumption `onH.weakgrowth` (lines 477–486) states that $H$ satisfies `(H1)` (`a:regularityH`), and there exist $C > 0$, $\alpha > 1$, $\beta > 0$ and a continuous $f : \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ (uniform in $x$, as required by the proof and corroborated by the commented-out line 482 $\sup_{(p,m)\in K}|D_p H(x, p, m)| \in L^\infty(\mathbb{T}^d)$) such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$;
2. $|D_p H(x, p, m)| \le f(p, m)$;
3. $H(x, p, m) \ge \frac{1}{C} |p|^\alpha - C(m^\beta + 1)$.

## Definition Verdicts

1. **Body:** `HypothesisWeakGrowth H DpH` bundles `C, α, β : ℝ` with `0 < C`, `1 < α`, `0 < β`, `f : Point d → ℝ → ℝ` with `ContinuousOn (fun (p, m) => f p m) {pm | 0 < pm.2}`, and the three almost-everywhere growth inequalities (`H_zero_momentum_upper`, `DpH_upper`, `H_lower`) for `0 < m` and all `p : Point d`. **PASS.**
2. **Carrier / type:** Data-carrying `Type` structure so downstream theorem statements read `hweak.α` and `hweak.β` to form $\bar{\beta}$ and $\bar{\gamma}$, adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** All three inequalities are stated `∀ᵐ x ∂cubeMeasure d`, so invariant under modifying `H` and `DpH` on null sets of `x`. **PASS.**
4. **Characterization vs. mere consistency:** Faithfully characterizes Assumption `onH.weakgrowth` under the intended $x$-uniform reading of `f` (recorded in `FGU-UNIFORM-BOUND`, `FGU-SUP-NORM`, and `FGU-CUBE-MODEL`; `(H1)` is supplied via `HypothesisMonotone`). **PASS.**
5. **Arbitrary choice / junk values:** None. Under `0 < C`, `1 < α`, `0 < β`, and `0 < m`, `C > 0` avoids division by zero, `m > 0` makes `m ^ β` well-defined, and `α > 1` makes `‖p‖ ^ α` vanish at `p = 0`. No `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for `HypothesisWeakGrowth` and its projections `.mk`, `.C`, `.α`, `.β`, `.f`. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Weak-Growth-Assumption`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025 Assumption `onH.weakgrowth`. |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in Assumption `onH.weakgrowth` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in Assumption `onH.weakgrowth`. |
| `C : ℝ` | source | Growth constant $C$ in Assumption `onH.weakgrowth`. |
| `α : ℝ` | source | Momentum growth exponent $\alpha$ in Assumption `onH.weakgrowth`. |
| `β : ℝ` | source | Density growth exponent $\beta$ in Assumption `onH.weakgrowth`. |
| `hC : 0 < C` | source | Positivity $C > 0$ in Assumption `onH.weakgrowth`. |
| `hα : 1 < α` | source | $\alpha > 1$ in Assumption `onH.weakgrowth`. |
| `hβ : 0 < β` | source | $\beta > 0$ in Assumption `onH.weakgrowth`. |
| `f : Point d → ℝ → ℝ` | source | Continuous majorant $f(p, m)$ uniform in $x$ in `(eq:assH.DpH.upper.weak)` (logged in `FGU-UNIFORM-BOUND`). |
| `hf_continuous` | source | Continuity of $(p, m) \mapsto f(p, m)$ on $\mathbb{R}^d \times (0, \infty)$ in `(eq:assH.DpH.upper.weak)`. |
| `H_zero_momentum_upper` | source | Upper bound `(eq:assH.upper.weak)` on $H(x, 0, m)$ for a.e. $x$ and $m > 0$. |
| `DpH_upper` | source | Upper bound `(eq:assH.DpH.upper.weak)` on $D_p H(x, p, m)$ (sup norm on `Point d` recorded in `docs/SPEC_CHANGES.md` / `FGU-SUP-NORM`). |
| `H_lower` | source | Lower bound `(eq:assH.lower.weak)` on $H(x, p, m)$ (sup norm on `Point d` recorded in `docs/SPEC_CHANGES.md` / `FGU-SUP-NORM`). |
