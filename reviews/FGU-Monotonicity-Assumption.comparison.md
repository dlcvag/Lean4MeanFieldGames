# Fidelity Comparison: `FGU-Monotonicity-Assumption`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption 2.1 (`onH.monotone`), lines 420–430, referencing (H1) `a:regularityH` at lines 380–381):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ and momentum gradient $D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$.
- **Conditions:**
  1. $H$ satisfies (H1) (`a:regularityH`).
  2. For a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$ (`hmon`, lines 424–429):
     $$\bigl(-H(x, p_1, m_1) + H(x, p_2, m_2)\bigr)(m_1 - m_2) + \bigl(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0.$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` | `source` | Hamiltonian $H(x, p, m)$ on the coordinate model. |
| `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Momentum gradient $D_p H(x, p, m)$. |
| `toRegularityH : RegularityH H DpH` | `source` | Standing regularity condition (H1) (`a:regularityH`, line 422). |
| `periodic_H : ∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | `source` | Periodicity in $x$ representing a function on $\mathbb{T}^d$. |
| `measurable_H : Measurable (fun xpm : (Fin d → ℝ) × (Fin d → ℝ) × {m : ℝ // 0 < m} => H xpm.1 xpm.2.1 xpm.2.2)` | `ruled` | Joint Borel measurability on $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}^+$, per author decision recorded in `docs/SPEC_CHANGES.md` ("2 November 2026: `lean/Papers/FerreiraGomesUcer2025/Spec/Hamiltonian.lean`"). |
| `continuous_H_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => H x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |
| `hasFDerivAt_H_p : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (DpH x p m))) p` | `source` | Identification of `DpH` as the partial derivative $D_p H(x, p, m)$ for $m > 0$ and a.e. $x$ (lines 367 and 381). |
| `continuous_DpH_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => DpH x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |
| `monotone : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p₁ m₁ p₂ m₂, 0 < m₁ → 0 < m₂ → 0 ≤ (-H x p₁ m₁ + H x p₂ m₂) * (m₁ - m₂) + (m₁ • DpH x p₁ m₁ - m₂ • DpH x p₂ m₂) ⬝ᵥ (p₁ - p₂)` | `source` | Coupled Lasry–Lions monotonicity inequality `hmon` (lines 424–429). |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `HypothesisMonotone` extends `RegularityH H DpH` and adds the exact inequality `hmon` (lines 424–429) for a.e. $x \in \mathrm{UnitCube}\,d$ and all $p_1, p_2 \in \mathbb{R}^d$ and $m_1, m_2 > 0$, using the Euclidean dot product `⬝ᵥ` (`dotProduct`).
2. **Verdict on Carrier/Type (`PASS`):** `HypothesisMonotone` is a `Prop`-valued structure on `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` and `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))`. Note that the dot product `⬝ᵥ` on `Fin d → ℝ` is identical to the standard Euclidean inner product on $\mathbb{R}^d$, so the inequality `monotone` does not even depend on the choice of norm on $\mathbb{R}^d$.
3. **Verdict on Representative Independence (`PASS`):** The inequality `monotone` (and the pointwise fields of `RegularityH`) holds for `∀ᵐ x ∂(volume.restrict (UnitCube d))` and restricts to `0 < m₁` and `0 < m₂`, so values of $H$ and $D_p H$ at $m \le 0$ are unconstrained.
4. **Verdict on Characterizing the Source Concept (`PASS`):** The definition characterizes Assumption 2.1 (`onH.monotone`) of `@ferreiraSolvingMeanFieldGames2025`, subject to the Borel-measurability reading in `RegularityH`.
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Passing `DpH` explicitly and tying it to `H` via `hasFDerivAt_H_p` avoids any `fderiv` or `gradient` junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
