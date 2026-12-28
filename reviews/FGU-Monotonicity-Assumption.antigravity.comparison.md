Verdict: PASS

# Audit Comparison: FGU-Monotonicity-Assumption

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Monotonicity-Assumption.md`
- **Lean declarations:** `StationaryMFGChallenge.Hamiltonian.HypothesisMonotone`, `HypothesisMonotone.mk` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `a416fbec35d12f0945602036ca0bbd000dbc951fc74a925cb6cf675038fe65ad`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Assumption `onH.monotone` and eq. `(hmon)` (lines 420–430).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Assumption `onH.monotone` (lines 420–430) states that $H$ satisfies `(H1)` (`a:regularityH`) and for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$ ($m_1, m_2 > 0$):
$$
\bigl(-H(x, p_1, m_1) + H(x, p_2, m_2)\bigr)(m_1 - m_2) + \bigl(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0.
$$

## Definition Verdicts

1. **Body:** `structure HypothesisMonotone H DpH : Prop extends RegularityH H DpH` with the exact Lasry–Lions monotonicity inequality `monotone` using `dotProduct` (`⬝`) for a.e. `x ∂cubeMeasure d` and all `p₁, p₂` and `0 < m₁, 0 < m₂`. **PASS.**
2. **Carrier / type:** `Prop`-valued structure parameterized by `{d : ℕ}` and `(H, DpH)`, adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Stated `∀ᵐ x ∂cubeMeasure d`, so invariant under modifying `H` and `DpH` on null sets of `x`. **PASS.**
4. **Characterization vs. mere consistency:** Exact translation of Assumption `onH.monotone` (`hmon`); the only deviation from the paper lies inside the parent structure `RegularityH` (Borel vs. Lebesgue measurability, recorded in `FGU-BOREL` and `FGU-Regularity-H`). **PASS.**
5. **Arbitrary choice / junk values:** None. Pure inequality on `ℝ` with `0 < m₁, 0 < m₂` and no `Classical.choose`. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Monotonicity-Assumption`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025 Assumption `onH.monotone`. |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ in Assumption `onH.monotone` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in Assumption `onH.monotone`. |
| `toRegularityH : RegularityH H DpH` | source | Standing regularity `(H1)` required by Assumption `onH.monotone` (Borel reading recorded in `docs/SPEC_CHANGES.md` / `FGU-BOREL`). |
| `monotone` | source | Exact Lasry–Lions monotonicity inequality `(hmon)` for a.e. $x$ and all $(p_1, m_1), (p_2, m_2)$ with $m_1, m_2 > 0$. |
