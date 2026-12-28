# Fidelity audit: `Mather-Measure`

- **Note:** `vault/PDEBase/Control/Mather-Measure.md` (`Mather-Measure`)
- **Lean declaration:** `PDEBase.Control.IsMatherMeasure` in `lean/PDEBase/Spec/Control/MatherMeasures.lean:71-80`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `2d08f197b87bb7d7bd096e92d71b8995a73230fde067abc9a76a84723257c1d4`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Definition 7.11 (lines 411–423), referring to minimization problem `eq: H bar at 0 Mather` (line 341)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decision 1 of 13 December 2026, line 883)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:411-412`, Definition 7.11) defines a Mather measure as any flow-invariant probability measure $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ that minimizes
   $$\int_{\mathbb{T}^n \times \mathbb{R}^n} L(x, v) \, d\nu(x, v)$$
   over all flow-invariant probability measures $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (`eq: H bar at 0 Mather`, line 341).

## Exact Lean signature and body

```lean
def IsMatherMeasure {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)) : Prop :=
  IsFlowInvariant L (μ : MeasureTheory.Measure (TorusPhase n)) ∧
    MeasureTheory.Integrable (torusLagrangian L) (μ : MeasureTheory.Measure (TorusPhase n)) ∧
    ∀ ν : MeasureTheory.ProbabilityMeasure (TorusPhase n),
      IsFlowInvariant L (ν : MeasureTheory.Measure (TorusPhase n)) →
      MeasureTheory.Integrable (torusLagrangian L) (ν : MeasureTheory.Measure (TorusPhase n)) →
        ∫ q, torusLagrangian L q ∂(μ : MeasureTheory.Measure (TorusPhase n)) ≤
          ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n))
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex:341, 412`). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L$ in `eq: H bar at 0 Mather` (`chapter-weakkam.tex:341`). |
| `(μ : MeasureTheory.ProbabilityMeasure (TorusPhase n))` | `source` | Candidate probability measure $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (`TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`). |

## Definition verdicts

1. **Body:** Asserts `IsFlowInvariant L ↑μ`, `Integrable (torusLagrangian L) ↑μ`, and `∀ ν, IsFlowInvariant L ↑ν → Integrable (torusLagrangian L) ↑ν → ∫ torusLagrangian L ∂↑μ ≤ ∫ torusLagrangian L ∂↑ν`. Faithfully transcribes Definition 7.11 ("minimizes `eq: H bar at 0 Mather`"): under `IsPeriodicTonelli L θ`, $L$ is bounded below, so any measure for which $L$ is non-integrable has extended integral $+\infty$ and cannot lower the finite infimum $-\overline{H}(0)$; restricting the comparison to $L$-integrable measures is mathematically equivalent and avoids Lean's `0`-value fallback for non-integrable Bochner integrals. PASS.
2. **Carrier / type:** `Prop` predicate on `(L, μ)` with `μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)`, matching $\mu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ and owner decision 1. PASS.
3. **Well-defined independently of representatives:** Uses `IsFlowInvariant` and `torusLagrangian L`; under `IsPeriodicTonelli L θ`, $L$ is $\mathbb{Z}^n$-periodic in position and `eulerLagrangeFlow` is $\mathbb{Z}^n$-equivariant (`eulerLagrangeFlow_periodic`), so the predicate does not depend on the unit-cell representative chosen by `torusSection n`. PASS.
4. **Characterizes what the source means:** Under `IsPeriodicTonelli L θ`, characterizes Definition 7.11 exactly (minimizers exist and attain $-\overline{H}(0)$ by `isLeast_integral_flowInvariant`). Non-trivial: for $L(x, v) = \frac12 \lVert v \rVert^2$, $\delta_{([0], 0)}$ is a Mather measure ($\int L = 0$), while for $n \ge 1$, $\mathrm{Leb}_{\mathbb{T}^n} \otimes \delta_{e_1}$ is flow-invariant with $\int L = \frac12 > 0$ (not Mather) and $\delta_{([0], e_1)}$ is not flow-invariant. PASS.
5. **Arbitrary choice / junk values:** No `Classical.choose` in `IsMatherMeasure` itself. Explicit `Integrable (torusLagrangian L)` on both `μ` and `ν` eliminates Bochner-integral `0`-value traps, and `IsPeriodicTonelli L θ` ensures `eulerLagrangeFlow` inside `IsFlowInvariant` never triggers its fallback. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Mather-Measure.md` matches the Lean definition and `## Fidelity` notes accurately.
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
