# Fidelity audit: `Closed-Measure`

- **Note:** `vault/PDEBase/Control/Closed-Measure.md` (`Closed-Measure`)
- **Lean declaration:** `PDEBase.Control.IsClosedMeasure` in `lean/PDEBase/Spec/Control/MatherMeasures.lean:58-61`
- **Challenge:** none (`Spec/` definition)
- **Fingerprint:** `3ad35746673b2d52bc14a137e4ed7c39db4a83b644f627c3305bacf5bee73100`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, subsection "A relaxed problem", class $\mathcal{F}$ of holonomic measures (lines 656–661)
- **Rulings / findings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1 and 3 of 13 December 2026, lines 883, 885) and `paper_registry/Tran2021.toml` (`TRAN-LEM-7-17-INTEGRABILITY`, lines 111–118)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. Tran (`chapter-weakkam.tex:656-661`) defines the class $\mathcal{F}$ of holonomic (closed) measures as:
   $$\mathcal{F} = \left\{ \nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n) : \int_{\mathbb{T}^n \times \mathbb{R}^n} v \cdot D\varphi(x) \, d\nu(x, v) = 0, \quad \forall \, \varphi \in C^1(\mathbb{T}^n) \right\}.$$
2. Under owner decision 1 (`docs/proposals/TRAN-CH7-STATEMENTS.md:883`), measures live on `TorusPhase n = UnitAddTorus (Fin n) × EuclideanSpace ℝ (Fin n)`.
3. Under owner decision 3 (`docs/proposals/TRAN-CH7-STATEMENTS.md:885`) and finding `TRAN-LEM-7-17-INTEGRABILITY` (`paper_registry/Tran2021.toml:111-118`), `IsClosedMeasure` additionally requires $\int \lVert v \rVert \, d\nu < \infty$ so the constraint integral is genuine and never falls back to Lean's `0` for non-integrable functions.

## Exact Lean signature and body

```lean
def IsClosedMeasure {n : ℕ} (ν : MeasureTheory.Measure (TorusPhase n)) : Prop :=
  MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖) ν ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → AnalysisBase.Domains.IsPeriodic φ →
      ∫ q, inner ℝ q.2 (gradient φ (AnalysisBase.Domains.torusSection n q.1)) ∂ν = 0
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$ (`chapter-weakkam.tex:658`). |
| `(ν : MeasureTheory.Measure (TorusPhase n))` | `source` | Borel measure on $\mathbb{T}^n \times \mathbb{R}^n$ (`TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`; probability is required separately by theorems via `MeasureTheory.ProbabilityMeasure`). |

## Definition verdicts

1. **Body:** `MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖) ν ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → AnalysisBase.Domains.IsPeriodic φ → ∫ q, inner ℝ q.2 (gradient φ (AnalysisBase.Domains.torusSection n q.1)) ∂ν = 0` captures Tran's $\mathcal{F}$ constraint (`chapter-weakkam.tex:658`) together with the speed-integrability conjunct required by owner decision 3 (`docs/proposals/TRAN-CH7-STATEMENTS.md:885`) and `TRAN-LEM-7-17-INTEGRABILITY`. Because $D\varphi$ is bounded for $C^1$ periodic $\varphi$, `Integrable (fun q => ‖q.2‖) ν` implies integrability of `q ↦ inner ℝ q.2 (gradient φ (torusSection n q.1))` even without assuming `ν` is finite. PASS.
2. **Carrier / type:** `Prop` predicate on `MeasureTheory.Measure (TorusPhase n)`. Separating the probability requirement (`MeasureTheory.ProbabilityMeasure`) to the theorem statements is clean and matches `IsFlowInvariant`. PASS.
3. **Well-defined independently of representatives:** For every `ContDiff ℝ 1 φ` with `IsPeriodic φ`, `gradient φ` is $\mathbb{Z}^n$-periodic, so `gradient φ (AnalysisBase.Domains.torusSection n q.1)` is independent of which Euclidean representative of `q.1 ∈ UnitAddTorus (Fin n)` the section selects. PASS.
4. **Characterizes what the source means:** On probability measures with $\int \lVert v \rVert \, d\nu < \infty$, `IsClosedMeasure ν` characterizes Tran's class $\mathcal{F}$ exactly, since $C^1(\mathbb{T}^n)$ corresponds bijectively to $C^1$ $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$. Non-trivial: $\delta_{([0], 0)}$ is closed, while for $n \ge 1$, $\delta_{([0], e_1)}$ fails the test for $\varphi(x) = \sin(2\pi x_1)$ (integral $2\pi \ne 0$). PASS.
5. **Arbitrary choice / junk values:** No `Classical.choose`. `ContDiff ℝ 1 φ` guarantees `gradient φ` is the true gradient everywhere, and `Integrable (fun q => ‖q.2‖) ν` guarantees the integrand `inner ℝ q.2 (gradient φ (torusSection n q.1))` is genuinely $\nu$-integrable (bounded by $\lVert D\varphi \rVert_\infty \lVert q.2 \rVert$), eliminating Lean's `0`-value fallback for non-integrable Bochner integrals. PASS.

## Note and coherence checks

- `vault/PDEBase/Control/Closed-Measure.md` accurately matches the Lean definition and records owner decision 3 (minor non-blocking line-number note: `## Fidelity` item 1 cites `chapter-weakkam.tex` lines 610–619, whereas $\mathcal{F}$ appears at lines 656–661).
- `python3 tools/mfg.py coherence`: `1544 notes, 0 problems`, zero mechanical warnings.

Verdict: PASS
