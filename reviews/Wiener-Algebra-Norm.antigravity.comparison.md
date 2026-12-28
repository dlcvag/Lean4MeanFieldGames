Verdict: PASS

Note: `Wiener-Algebra-Norm` (`vault/AnalysisBase/FunctionalAnalysis/Wiener-Algebra-Norm.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that it is a project definition adapted from a private formalization).
Lean: `AnalysisBase.FunctionalAnalysis.WienerSummable`, `AnalysisBase.FunctionalAnalysis.wienerNorm` (`lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that it is a project definition, the comparison checks the note's `## Statement` against both Lean definitions:
- Parameters: $\rho \in \mathbb{R}$ and sequence $c : \mathbb{Z} \to \mathbb{C}$.
- `WienerSummable ρ c` ($c \in A_\rho$): $\sum_{k \in \mathbb{Z}} \lvert c_k \rvert e^{\rho \lvert k \rvert} < \infty$.
- `wienerNorm ρ c` ($\lVert c \rVert_\rho$): $\sum_{k \in \mathbb{Z}} \lvert c_k \rvert e^{\rho \lvert k \rvert}$ (equal to $0$ when the series is not summable).

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(ρ : ℝ)` | ruled (plan.md, section 7, project lemma) | Exponential weight level $\rho \in \mathbb{R}$ in `## Statement` |
| `(c : ℤ → ℂ)` | ruled (plan.md, section 7, project lemma) | Complex sequence over $\mathbb{Z}$ in `## Statement` |

## Definition verdicts

- **Body:**
  - `WienerSummable ρ c := Summable (fun k : ℤ ↦ ‖c k‖ * Real.exp (ρ * |(k : ℝ)|))` matches summability of $\sum_{k \in \mathbb{Z}} \lvert c_k \rvert e^{\rho \lvert k \rvert}$.
  - `wienerNorm ρ c := ∑' k : ℤ, ‖c k‖ * Real.exp (ρ * |(k : ℝ)|)` matches $\lVert c \rVert_\rho = \sum_{k \in \mathbb{Z}} \lvert c_k \rvert e^{\rho \lvert k \rvert}$ (returning `0` via Mathlib's `tsum` when not summable).
- **Carrier / type:** `WienerSummable ρ c : Prop` and `wienerNorm ρ c : ℝ` on sequences `ℤ → ℂ`, matching `c ∈ A_ρ` and the real-valued norm.
- **Well-definedness independent of representatives:** Functions `c : ℤ → ℂ` are canonical sequences without equivalence-class representatives.
- **Characterization:** `WienerSummable` characterizes finite weighted $\ell^1$ summability $\sum_{k \in \mathbb{Z}} \lvert c_k \rvert e^{\rho \lvert k \rvert} < \infty$, and `wienerNorm` gives its exact weighted $\ell^1$ sum when summable.
- **Arbitrary choice / junk values:** No `Classical.choose`. When the series is not summable, `wienerNorm` returns `tsum = 0`; both `## Statement` and `## Fidelity` explicitly disclose this `0` convention and note that theorems using `wienerNorm` assume `WienerSummable` explicitly.
