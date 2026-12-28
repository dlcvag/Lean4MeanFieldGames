Verdict: PASS

# Audit comparison: `FGU-Exact-Monotone-Hamiltonian`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Monotone-Hamiltonian.md`
- **Lean declarations:** `StationaryMFGExact.RegularityH`, `.mk`, `StationaryMFGExact.HypothesisMonotone`, `.mk`
- **File:** `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:87-105` (and `Spec/Exact.lean`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, `(H1)` (`a:regularityH`, lines 380–382) and Assumption `onH.monotone` (`hmon`, lines 420–430)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

- **`(H1)` (`a:regularityH`, lines 380–382):** The Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ is measurable (confirmed by an author to mean Lebesgue measurable), and for a.e. $x \in \mathbb{T}^d$, both $(p, m) \mapsto H(x, p, m)$ and $(p, m) \mapsto D_p H(x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+$. The symbol $D_p H$ implicitly asserts that $p \mapsto H(x, p, m)$ is differentiable with gradient $D_p H(x, p, m)$.
- **Assumption `onH.monotone` (`hmon`, lines 420–430):** $H$ satisfies `(H1)`, and for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$,
  $$\bigl(-H(x, p_1, m_1) + H(x, p_2, m_2)\bigr)(m_1 - m_2) + \bigl(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0.$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 14) | Allows any `d ∈ ℕ`, including `d = 0` |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian `H` |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient `D_p H` |
| `RegularityH.aemeasurable_H` | ruled (docs/SPEC_CHANGES.md, 26 Dec 2026) | Lebesgue measurability of `H` on `Q × ℝ^d × (0, ∞)` (`AEMeasurable` for `cubeMeasure.prod (volume.restrict {0 < m})`), confirmed by author |
| `RegularityH.continuous_H` | source | Continuity of `(p, m) ↦ H x p m` on `ℝ^d × (0, ∞)` for a.e. `x` |
| `RegularityH.gradient_H` | source | Explicit `HasFDerivAt` tying `DpH` to the true momentum gradient of `H` for a.e. `x`, all `p`, and `m > 0` |
| `RegularityH.continuous_DpH` | source | Continuity of `(p, m) ↦ DpH x p m` on `ℝ^d × (0, ∞)` for a.e. `x` |
| `HypothesisMonotone.monotone` | source | Exact Lasry–Lions monotonicity inequality `hmon` for a.e. `x`, all `p₁, p₂`, and `m₁, m₂ > 0` |

## Separate verdicts for the definitions

1. **Body:** Matches `(H1)` and `onH.monotone` verbatim, with Lebesgue measurability on the product measure, explicit Fréchet differentiability in `p`, and the exact dot-product inequality.
2. **Carrier / type:** Both are `Prop`-valued structures parameterized by `H` and `DpH`; `HypothesisMonotone` extends `RegularityH`.
3. **Well-definedness independent of representatives:** Every clause uses `AEMeasurable` or `∀ᵐ x ∂cubeMeasure d` and restricts to `0 < m`, so changing `H` or `DpH` on a Lebesgue-null set of `x`, outside `UnitCube d`, or at `m ≤ 0` preserves both predicates.
4. **Characterization vs consistency:** Exact characterization of `(H1)` and `onH.monotone` on the cube model of `𝕋^d` (no extra periodicity is required on `H`).
5. **Arbitrary choices / junk values:** None. No `Classical.choose`, `fderiv` fallback, or division is used; `HasFDerivAt` explicitly asserts differentiability in `p` rather than relying on `fderiv = 0`.

## Checks

- **Vacuity:** Non-vacuous (e.g., `H(x,p,m) = euclNorm p ^ 2 - m`, `DpH(x,p,m) = 2 p`).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Monotone-Hamiltonian`.
