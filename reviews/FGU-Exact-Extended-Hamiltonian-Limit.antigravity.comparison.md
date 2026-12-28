Verdict: PASS

# Audit comparison: `FGU-Exact-Extended-Hamiltonian-Limit`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Extended-Hamiltonian-Limit.md`
- **Lean declaration:** `StationaryMFGExact.tendsto_extendedH`
- **Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.Exact` (`examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:212-217`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Remark `rmk:cxty` (lines 432–443) and `(H2)` (`a:Hat0`, lines 383–396)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

In Remark `rmk:cxty` (lines 432–443), assuming $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ ($d \in \mathbb{N}$) satisfies Assumption `onH.monotone` (namely `(H1)` and the Lasry–Lions inequality `hmon` for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$), taking $p_1 = p_2 = p$ shows that $m \mapsto H(x, p, m)$ is nonincreasing on $(0, \infty)$ for a.e. $x \in \mathbb{T}^d$ and every $p \in \mathbb{R}^d$. Hence the limit $\lim_{m \to 0^+} H(x, p, m)$ exists in $\mathbb{R} \cup \{\infty\}$ (so `(H2)` holds), and defines the extension $H(x, p, 0)$.

## Lean statement

```lean
theorem tendsto_extendedH {d : ℕ}
    (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d,
      Tendsto (fun m : ℝ => ((H x p m : ℝ) : WithTop ℝ)) (𝓝[>] (0 : ℝ))
        (𝓝 (extendedH H x p 0))
```

## Proof sketch for `d : ℕ` generalization (`plan.md section 14`)

For `d = 0`, `Point 0` is a singleton `{0}`, `UnitCube 0 = {0}`, and `cubeMeasure 0` is the Dirac mass at `0`. Still, for `p₁ = p₂ = p = 0` and any `0 < m₁ ≤ m₂`, `monotone` gives `(-H 0 0 m₁ + H 0 0 m₂) * (m₁ - m₂) ≥ 0`, so `H 0 0 m₂ ≤ H 0 0 m₁`. Every antitone function `(0, ∞) → ℝ` has a limit in `WithTop ℝ` as `m → 0⁺` (its `sSup` if bounded above, or `⊤` otherwise). Since `WithTop ℝ` is Hausdorff, the limit is unique and equals `Classical.epsilon` used in `extendedH H 0 0 0`. Thus the theorem holds for every `d : ℕ`, including `d = 0`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 14) | Allows `d = 0` as well as `d ≥ 1` (resolving whether the paper's `ℕ` starts at `0` or `1`); verified true by proof sketch above |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian `H : 𝕋^d × ℝ^d × ℝ^+ → ℝ`, represented on the cube `UnitCube d` |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient `D_p H` |
| `hmon.aemeasurable_H` (field of `RegularityH` via `HypothesisMonotone`) | ruled (docs/SPEC_CHANGES.md, 26 Dec 2026) | `(H1)` Lebesgue measurability on `Q × ℝ^d × (0, ∞)`, confirmed by author as the paper's meaning |
| `hmon.continuous_H` (field of `RegularityH` via `HypothesisMonotone`) | source | `(H1)` continuity of `(p, m) ↦ H x p m` on `ℝ^d × (0, ∞)` for a.e. `x` |
| `hmon.gradient_H` (field of `RegularityH` via `HypothesisMonotone`) | source | `(H1)` explicit `HasFDerivAt` confirming `DpH` is the momentum gradient of `H` for a.e. `x`, all `p`, and `m > 0` |
| `hmon.continuous_DpH` (field of `RegularityH` via `HypothesisMonotone`) | source | `(H1)` continuity of `(p, m) ↦ DpH x p m` on `ℝ^d × (0, ∞)` for a.e. `x` |
| `hmon.monotone` (field of `HypothesisMonotone`) | source | Lasry–Lions monotonicity inequality `hmon` for a.e. `x`, all `p₁, p₂`, and `m₁, m₂ > 0` |
| Conclusion | source | For a.e. `x` in `cubeMeasure d` and all `p`, `H x p m → extendedH H x p 0` in `WithTop ℝ` as `m → 0⁺` (`rmk:cxty`, `(H2)`) |

## Constants, witnesses, and checks

- **Constants and witnesses:** No existential witnesses or unspecified constants appear; the limit is uniquely determined in the Hausdorff space `WithTop ℝ`.
- **Vacuity and junk values:** Non-vacuous (e.g., `H(x, p, m) = euclNorm p ^ 2 - m`, `DpH(x, p, m) = 2 p`). Wherever the limit exists, `Classical.epsilon` in `extendedH H x p 0` picks that unique limit, so no junk value enters.
- **Note vs source vs Lean:** Faithful. The note explicitly records in `## Fidelity` that the other claims of `rmk:cxty` (the supremum formula and the convexity/lower semicontinuity in `p`) are not stated in this theorem.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Extended-Hamiltonian-Limit`.
