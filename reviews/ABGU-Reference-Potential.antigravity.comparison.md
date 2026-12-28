# Fidelity Audit: `ABGU-Reference-Potential`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), equation `defining phi^0` (lines 319–321).

- Given time horizon $T > 0$, initial and terminal densities $m_0, m_T : [0, 1] \to \mathbb{R}^+$, and $(t, x) \in \bar\Omega = [0, T] \times [0, 1]$:
  $$\varphi^0(t, x) = \frac{T - t}{T} \int_0^x m_0(y)\,dy + \frac{t}{T} \int_0^x m_T(y)\,dy.$$

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.phi0` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | standing | Time horizon $T$ entering the linear interpolation weights $(T - t)/T$ and $t/T$ (theorems supply $0 < T$). |
| `m₀ : ℝ → ℝ` | source | Initial density $m_0$ from `defining phi^0`. |
| `mT : ℝ → ℝ` | source | Terminal density $m_T$ from `defining phi^0`. |
| `z : SpaceTime` | source | Space-time point $z = (t, x)$ (`SpaceTime := ℝ × ℝ`, time first, space second). |

## Definition verdicts

- **Body:** PASS. `(T - z.1) / T * (∫ y in (0 : ℝ)..z.2, m₀ y) + z.1 / T * ∫ y in (0 : ℝ)..z.2, mT y` matches `defining phi^0` (line 320) verbatim.
- **Carrier / type:** PASS. `ℝ → (ℝ → ℝ) → (ℝ → ℝ) → SpaceTime → ℝ` is clean and standard.
- **Well-definedness / independence of representatives:** PASS. For `z = (t, x)` with `x ∈ [0, 1]`, the integrals depend only on `m₀` and `mT` on `(0, x] ⊆ [0, 1]`, so extensions outside `[0, 1]` do not affect `phi0` on `closedRect T`.
- **Characterization vs. consistency:** PASS. Explicit computational formula characterizing $\varphi^0$ uniquely.
- **Vacuity, junk values, and arbitrary choices:** PASS. Division by `T = 0` yields `0`, and Bochner `intervalIntegral` yields `0` if `m₀` or `mT` is not interval-integrable on `0..z.2`. Both defaults are disclosed explicitly in the Statement (line 19, with concrete examples) and Fidelity (lines 29–30); in every theorem of the paper, `0 < T` and `HypothesisData m₀ mT` hold, so `T ≠ 0` and both densities are `C¹` (hence continuous and integrable) on `[0, 1]`. No `Classical.choose` is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Reference-Potential.md` matches `RankingMFPChallenge.phi0` accurately and transparently documents the division-by-zero and Bochner-integral defaults.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Reference-Potential`.
