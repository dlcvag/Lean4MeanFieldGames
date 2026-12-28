Verdict: PASS

# Audit Comparison: FGU-Simple-Flux

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Simple-Flux.md`
- **Lean declaration:** `StationaryMFGChallenge.Hamiltonian.JsimpleExt` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `e4b6a55266c63371712fef22c786e28c388e8096cd7a73e0b9aefdfcd084e21e`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Remark `rmk:implied-a` (lines 495–502).

## Source Reconstruction

In `FGU-monotone_revised.tex`, Remark `rmk:implied-a` (lines 495–502) defines the flux under Assumption `onH.powergrowth` by
$$
J(x, p, m) = \begin{cases} m D_p H(x, p, m) & \text{if } m > 0, \\ 0 & \text{if } m = 0. \end{cases}
$$

## Definition Verdicts

1. **Body:** `if 0 < m then m • DpH x p m else 0` — exact match for $m \ge 0$, extended by `0` for $m < 0$ (unused because solutions satisfy $m \ge 0$ a.e.). **PASS.**
2. **Carrier / type:** `{d : ℕ} (DpH : Point d → Point d → ℝ → Point d) (x p : Point d) (m : ℝ) : Point d`, adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on `(DpH, x, p, m)`; no quotient or representative choice is involved. **PASS.**
4. **Characterization vs. mere consistency:** Exactly defines the simple-power-growth flux $J$ of Remark `rmk:implied-a` on $m \ge 0$. **PASS.**
5. **Arbitrary choice / junk values:** None (values at $m < 0$ are `0` and never enter theorems where $m \ge 0$ a.e.; no `Classical.choose` is used). **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Simple-Flux`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ in FGU2025 Remark `rmk:implied-a`. |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ in Remark `rmk:implied-a` (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
| `(x p : Point d)` | source | Spatial point $x$ and momentum $p$ in Remark `rmk:implied-a`. |
| `(m : ℝ)` | source | Density argument $m$ in Remark `rmk:implied-a`. |
