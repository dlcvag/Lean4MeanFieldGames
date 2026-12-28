# Independent comparison for `GU-Time-Derivative-Parts`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026) (`main.tex`, lines 254–264 and 517–523), for a BV function $u \in BV(Q)$, its distributional time derivative $du_t$ is a finite signed Radon measure on $Q = (0, T) \times \mathbb{T}^d$, decomposed by the Lebesgue decomposition with respect to Lebesgue measure $dxdt$ as
$$du_t = u_t^{\text{ac}}\,dxdt + du_t^{\text{s}}, \qquad u_t^{\text{ac}} \in L^1(Q), \quad du_t^{\text{s}} \perp dxdt,$$
and $u_t^{\text{s}} \ge 0$ means that the singular part $du_t^{\text{s}}$ is a nonnegative measure.

## Five definition checks

1. **Body:**
   - `def timeDerivAC (ν : SignedMeasure (SpaceTime d)) : STField d := ν.rnDeriv (volume : Measure (SpaceTime d))` uses Mathlib's Radon–Nikodym derivative of a finite signed measure with respect to Lebesgue measure `volume`.
   - `def SingularPartNonneg (ν : SignedMeasure (SpaceTime d)) : Prop := ∀ A : Set (SpaceTime d), MeasurableSet A → 0 ≤ (ν.singularPart (volume : Measure (SpaceTime d))) A` states that the singular part of `ν` with respect to `volume` is nonnegative on every measurable set.
   Because `volume` on `SpaceTime d = ℝ × (Fin d → ℝ)` is $\sigma$-finite and every `SignedMeasure` in Mathlib is finite, `ν.rnDeriv volume` and `ν.singularPart volume` realize the genuine Lebesgue decomposition $\nu = (\text{timeDerivAC }\nu)\,dz + \nu^{\text{s}}$, and for `ν` carried by `cylinder T d` they agree on $Q$ with the decomposition against `cylMeasure T d`.
2. **Carrier and type:** `timeDerivAC` maps `SignedMeasure (SpaceTime d)` to `STField d`; `SingularPartNonneg` is a `Prop` predicate on `SignedMeasure (SpaceTime d)`.
3. **Well-definedness independent of representatives:** `SignedMeasure` has no representative ambiguity; `SingularPartNonneg ν` is canonical; `timeDerivAC ν` is a canonical chosen representative of the Radon–Nikodym density, unique up to `volume`-null sets (and used only inside `∀ᵐ` and `MemLp` / integrals).
4. **Characterization vs. mere consistency:** Exact characterization of $u_t^{\text{ac}}$ and $u_t^{\text{s}} \ge 0$.
5. **Arbitrary choice and junk values:** `ν.rnDeriv volume` chooses a specific measurable representative of the $L^1$ density (via Mathlib's Radon–Nikodym construction), which is standard and harmless because every downstream use (`∀ᵐ`, `MemLp`, `Integrable`) depends only on the a.e. equivalence class. `SingularPartNonneg` involves no arbitrary choice.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` in `timeDerivAC` and `SingularPartNonneg` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(ν : SignedMeasure (SpaceTime d))` in `timeDerivAC` and `SingularPartNonneg` | source | Finite signed measure representing the distributional time derivative $du_t$ on $Q$. |

## Note vs. Lean check

The note accurately describes both `timeDerivAC` and `SingularPartNonneg`, the Lebesgue decomposition against `volume`, and the fact that `timeDerivAC ν` is a chosen representative used a.e. No discrepancies found.
