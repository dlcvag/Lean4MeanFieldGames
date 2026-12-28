# Fidelity audit: `Flow-Invariant-Measure`

- **Note:** `vault/PDEBase/Control/Flow-Invariant-Measure.md` (`Flow-Invariant-Measure`)
- **Lean declaration:** `PDEBase.Control.IsFlowInvariant` in `lean/PDEBase/Spec/Control/MatherMeasures.lean:46-49`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `38a3f785e7b3005ec6c4285e6b621a14e130b0da091f2eee4a0ef888fc723966`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Definition 7.8 (`def: flow invariant`, lines 327–333)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decision 1 of 13 December 2026, line 883)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:327-333`, Definition 7.8) calls a Radon probability measure $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ flow invariant if
   $$\int_{\mathbb{T}^n \times \mathbb{R}^n} \psi(\Phi_t(x, v)) \, d\mu(x, v) = \int_{\mathbb{T}^n \times \mathbb{R}^n} \psi(x, v) \, d\mu(x, v)$$
   for every bounded continuous $\psi$ (and every $t \in \mathbb{R}$), where $\Phi_t$ is the Euler–Lagrange flow of $L$.

## Exact Lean signature and body

```lean
def IsFlowInvariant {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : MeasureTheory.Measure (TorusPhase n)) : Prop :=
  ∀ t : ℝ, MeasureTheory.MeasurePreserving (torusEulerLagrangeFlow L t) μ μ
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex:328`). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L$ determining the Euler–Lagrange flow $\Phi_t$. |
| `(μ : MeasureTheory.Measure (TorusPhase n))` | `source` | Borel measure on $\mathbb{T}^n \times \mathbb{R}^n$ (`TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`; probability is required separately by theorems via `MeasureTheory.ProbabilityMeasure`). |

## Definition verdicts

1. **Body:** `∀ t : ℝ, MeasureTheory.MeasurePreserving (torusEulerLagrangeFlow L t) μ μ` states that every time-$t$ flow map is measurable and preserves $\mu$. Under `IsPeriodicTonelli L θ`, for finite Borel measures this is equivalent to Tran's Definition 7.8 integral characterization (`isFlowInvariant_iff_integral`), while avoiding Lean's `0`-value fallback for Bochner integrals of non-measurable functions. PASS.
2. **Carrier / type:** `Prop` predicate on `(L, μ)` with `μ : MeasureTheory.Measure (TorusPhase n)` (owner decision 1). Separating the probability condition to theorem statements matches `IsClosedMeasure`, and every finite Borel measure on the Polish space `TorusPhase n` is automatically Radon. PASS.
3. **Well-defined independently of representatives:** Uses `torusEulerLagrangeFlow L t`; under `IsPeriodicTonelli L θ`, `eulerLagrangeFlow_periodic` ensures that `torusEulerLagrangeFlow L t` does not depend on the unit-cell representative selected by `torusSection n`. PASS.
4. **Characterizes what the source means:** On probability (and finite Borel) measures under `IsPeriodicTonelli L θ`, `IsFlowInvariant L μ` characterizes Definition 7.8 exactly (`isFlowInvariant_iff_integral`). Non-trivial: for $L(x, v) = \frac12 \lVert v - V \rVert^2$ ($V \ne 0$, $n \ge 1$), $\mathrm{Leb}_{\mathbb{T}^n} \otimes \delta_V$ is flow invariant whereas $\delta_{([0], V)}$ is not. PASS.
5. **Arbitrary choice / junk values:** No `Classical.choose` in `IsFlowInvariant` itself; its dependence on `torusEulerLagrangeFlow` (`eulerLagrangeFlow` and `torusSection`) is free of arbitrary choice or fallbacks under `IsPeriodicTonelli L θ` (`existsUnique_eulerLagrangeCurve`, `eulerLagrangeFlow_periodic`). Requiring `MeasurePreserving` enforces measurability and prevents Bochner-integral fallback traps. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Flow-Invariant-Measure.md` accurately matches the Lean definition and `## Fidelity` notes.
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
