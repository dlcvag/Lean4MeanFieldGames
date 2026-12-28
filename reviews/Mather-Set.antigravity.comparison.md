# Fidelity audit: `Mather-Set`

- **Note:** `vault/PDEBase/Control/Mather-Set.md` (`Mather-Set`)
- **Lean declarations:** `PDEBase.Control.matherSetTorus` and `PDEBase.Control.matherSet` in `lean/PDEBase/Spec/Control/MatherMeasures.lean:84-95`
- **Challenge:** none (`Spec/` definitions)
- **Fingerprint:** `9be886274f5cef8854a511fd55a4830bf2776248714e0700cf66e6acb70b9cc6`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Definition 7.11 (lines 411–423)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decision 1 of 13 December 2026, line 883)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:413-417`, Definition 7.11) defines the Mather set as
   $$\widetilde{\mathcal{M}}_0 = \overline{\bigcup_{\mu} \mathrm{spt}(\mu)} \subseteq \mathbb{T}^n \times \mathbb{R}^n,$$
   where $\mu$ ranges over all Mather measures of $L$.
2. Owner decision 1 (`docs/proposals/TRAN-CH7-STATEMENTS.md:883`) keeps measures on `TorusPhase n` and expresses the Mather set in theorem statements via its lift to $\mathbb{R}^n \times \mathbb{R}^n$.

## Exact Lean signatures and bodies

```lean
def matherSetTorus {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Set (TorusPhase n) :=
  closure (⋃ (μ : MeasureTheory.ProbabilityMeasure (TorusPhase n)) (_ : IsMatherMeasure L μ),
    (μ : MeasureTheory.Measure (TorusPhase n)).support)

def matherSet {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  torusPhaseProj n ⁻¹' matherSetTorus L
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` (both `matherSetTorus` and `matherSet`) | `source` | Dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex:413-417`). |
| `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` (both `matherSetTorus` and `matherSet`) | `source` | Lagrangian $L$ determining the Mather measures (`chapter-weakkam.tex:412-417`). |

## Definition verdicts

1. **Body:** `matherSetTorus L = closure (⋃ (μ : ProbabilityMeasure (TorusPhase n)) (_ : IsMatherMeasure L μ), (↑μ).support)` transcribes $\widetilde{\mathcal{M}}_0 = \overline{\bigcup_\mu \mathrm{spt}(\mu)}$ verbatim using Mathlib's topological support `Measure.support`. `matherSet L = torusPhaseProj n ⁻¹' matherSetTorus L` is the canonical $\mathbb{Z}^n$-invariant lift to $\mathbb{R}^n \times \mathbb{R}^n$ per owner decision 1. PASS.
2. **Carrier / type:** `Set (TorusPhase n)` for `matherSetTorus` (matching $\widetilde{\mathcal{M}}_0 \subseteq \mathbb{T}^n \times \mathbb{R}^n$) and `Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` for `matherSet` (matching owner decision 1). PASS.
3. **Well-defined independently of representatives:** `matherSetTorus` is defined directly on `TorusPhase n`; `matherSet` is the full preimage under `torusPhaseProj n`, so it is $\mathbb{Z}^n$-invariant in position and uses no section representative. Under `IsPeriodicTonelli L θ`, `IsMatherMeasure L μ` is itself independent of `torusSection` representatives. PASS.
4. **Characterizes what the source means:** Faithfully characterizes Definition 7.11's $\widetilde{\mathcal{M}}_0$ on $\mathbb{T}^n \times \mathbb{R}^n$ and its canonical lift to $\mathbb{R}^n \times \mathbb{R}^n$. Non-trivial: under `IsPeriodicTonelli L θ`, Mather measures exist (`isLeast_integral_flowInvariant`) and probability measures on second-countable `TorusPhase n` have nonempty support, so both sets are nonempty; for $L(x, v) = \frac12 \lVert v \rVert^2$, `matherSetTorus L = Set.univ ×ˢ {0}` and `matherSet L = Set.univ ×ˢ {0}`, proper subsets. PASS.
5. **Arbitrary choice / junk values:** Neither definition uses `Classical.choose` or any fallback value; their dependence on `IsMatherMeasure` inherits no junk values under `IsPeriodicTonelli L θ`. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Mather-Set.md` matches both Lean definitions and documents owner decision 1 accurately.
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
