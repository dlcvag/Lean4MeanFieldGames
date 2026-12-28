Verdict: PASS

# Audit Comparison: FGU-Limiting-Flux

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Limiting-Flux.md`
- **Lean declarations:** `StationaryMFGChallenge.Hamiltonian.ContinuousFluxExtension`, `ContinuousFluxExtension.mk` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `ad186a6cf018dc0f40a7aa8c994ac84f9bf234a09ad819cff59557c91c6e8d1c`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), `(H3)` (`a:mDpHat0`, lines 398–414).

## Source Reconstruction

In `FGU-monotone_revised.tex`, `(H3)` (`a:mDpHat0`, lines 398–414) states that for a.e. $x \in \mathbb{T}^d$ and all $p \in \mathbb{R}^d$, the limit $\lim_{m \to 0^+} m D_p H(x, p, m)$ exists in $\mathbb{R}^d$, and the map $J : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}^d$ given by $J(x, p, m) = m D_p H(x, p, m)$ for $m > 0$ and $\lim_{m \to 0^+} m D_p H(x, p, m)$ for $m = 0$ is continuous in $(p, m)$ on $\mathbb{R}^d \times [0, \infty)$ for a.e. $x \in \mathbb{T}^d$.

## Definition Verdicts

1. **Body:** `ContinuousFluxExtension DpH J : Prop` has three fields: `J_of_pos` ($J(x, p, m) = m \cdot D_p H(x, p, m)$ for $m > 0$), `tendsto_at_zero` ($m \cdot D_p H(x, p, m) \to J(x, p, 0)$ as $m \to 0^+$ for a.e. $x$ and all $p$), and `continuous_J` (`ContinuousOn` of $(p, m) \mapsto J(x, p, m)$ on $\{pm : 0 \le pm.2\}$ for a.e. $x$). **PASS.**
2. **Carrier / type:** `Prop`-valued structure parameterized by `{d : ℕ}` and `(DpH J : Point d → Point d → ℝ → Point d)`, adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md` and `paper_registry/FerreiraGomesUcer2025.toml`). **PASS.**
3. **Well-definedness independent of representatives:** Because `Point d` is Hausdorff, `tendsto_at_zero` uniquely pins down `J x p 0` for a.e. `x` and all `p`, and `J_of_pos` pins down `J x p m` for all `m > 0`. **PASS.**
4. **Characterization vs. mere consistency:** Faithfully characterizes `(H3)` (`a:mDpHat0`), with `J` supplied as a parameter and uniquely determined on $m \ge 0$ for a.e. $x$ (recorded in `FGU-FLUX`). **PASS.**
5. **Arbitrary choice / junk values:** None. `J` at $m < 0$ is unconstrained and never enters solutions (`m ≥ 0` a.e.), and no `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Limiting-Flux`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025 `(H3)`. |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in FGU2025 `(H3)` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(J : Point d → Point d → ℝ → Point d)` | ruled | Supplied limiting flux $J$, pinned down on $m \ge 0$ for a.e. $x$ by the three fields (recorded in `docs/SPEC_CHANGES.md` and `FGU-FLUX`). |
| `J_of_pos : ∀ x p m, 0 < m → J x p m = m • DpH x p m` | source | Positive-mass flux identity $J(x, p, m) = m D_p H(x, p, m)$ in `(H3)`. |
| `tendsto_at_zero : ∀ᵐ x ∂cubeMeasure d, ∀ p, Tendsto (fun m => m • DpH x p m) (𝓝[>] 0) (𝓝 (J x p 0))` | source | Existence and value of $\lim_{m \to 0^+} m D_p H(x, p, m) = J(x, p, 0)$ in `(H3)`. |
| `continuous_J : ∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => J x p m) {pm with 0 ≤ pm.2}` | source | Continuity of $(p, m) \mapsto J(x, p, m)$ on $\mathbb{R}^d \times [0, \infty)$ for a.e. $x$ in `(H3)`. |
