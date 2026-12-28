Verdict: PASS

# Audit Comparison: FGU-Regularity-H

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Regularity-H.md`
- **Lean declarations:** `StationaryMFGChallenge.Hamiltonian.RegularityH`, `RegularityH.mk`, `dotFunctional` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definitions)
- **Fingerprint:** `ed980e7c13ba5414bc1acb0633ab0c4fbc9bcb8babc0b3b6a9674af046ff3f3f`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), `(H1)` (`a:regularityH`, lines 380–381).

## Source Reconstruction

In `FGU-monotone_revised.tex`, `(H1)` (`a:regularityH`, lines 380–381) states that $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ is measurable and that for a.e. $x \in \mathbb{T}^d$, both $(p, m) \mapsto H(x, p, m)$ and $(p, m) \mapsto D_p H(x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+$ (implicitly assuming $H(x, \cdot, m)$ is differentiable in $p$ with gradient $D_p H(x, p, m)$).

## Definition Verdicts

1. **Body:**
   - `dotFunctional q := ∑ i, q i • ContinuousLinearMap.proj i` — exact continuous linear functional $w \mapsto \sum_i q_i w_i$. **PASS.**
   - `RegularityH H DpH` — five fields: `periodic_H` ($\mathbb{Z}^d$-periodicity in $x$ for $m > 0$), `measurable_H` (joint Borel measurability on $\mathbb{R}^d \times \mathbb{R}^d \times (0, \infty)$), `continuous_H_pm`, `hasFDerivAt_H_p` (certifying via `HasFDerivAt` that `DpH` is genuinely the momentum gradient), and `continuous_DpH_pm`. **PASS.**
2. **Carrier / type:** `Prop`-valued structure `RegularityH H DpH` and `dotFunctional : Point d → (Point d →L[ℝ] ℝ)`, adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** `dotFunctional` is pure finite-dimensional linear algebra; `continuous_H_pm`, `hasFDerivAt_H_p`, and `continuous_DpH_pm` are stated `∀ᵐ x ∂cubeMeasure d`. **PASS.**
4. **Characterization vs. mere consistency:** Faithfully characterizes `(H1)` (`a:regularityH`), with the sole deviation being Borel rather than Lebesgue measurability of `H`, which is an explicit owner ruling (2 November 2026 in `docs/SPEC_CHANGES.md`, recorded as `FGU-BOREL` with follow-up task `FGU-LEBESGUE-COROLLARY`). **PASS.**
5. **Arbitrary choice / junk values:** None. Uses `HasFDerivAt` (never totalized `fderiv`), ignores `m ≤ 0`, and uses no `Classical.choose`. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for `RegularityH`, `RegularityH.mk`, and `dotFunctional`. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Regularity-H`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025 `(H1)`. |
| `(q : Point d)` (in `dotFunctional`) | source | Gradient vector $q \in \mathbb{R}^d$ defining the linear functional $w \mapsto q \cdot w$. |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in `(H1)` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in `(H1)`. |
| `periodic_H : ∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | ruled | Encodes that $H(\cdot, p, m)$ lives on $\mathbb{T}^d$ in the cube model (recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `measurable_H` | ruled | Joint Borel measurability of $H$ on $\mathbb{R}^d \times \mathbb{R}^d \times (0, \infty)$ (decided 2 November 2026 in `docs/SPEC_CHANGES.md`, `FGU-BOREL`). |
| `continuous_H_pm` | source | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times (0, \infty)$ for a.e. $x$ in `(H1)`. |
| `hasFDerivAt_H_p` | source | Fréchet differentiability of $H(x, \cdot, m)$ with derivative `dotFunctional (DpH x p m)` for a.e. $x$ and $m > 0$ in `(H1)`. |
| `continuous_DpH_pm` | source | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times (0, \infty)$ for a.e. $x$ in `(H1)`. |
