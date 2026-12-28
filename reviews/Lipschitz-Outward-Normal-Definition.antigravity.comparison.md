# Audit comparison: `Lipschitz-Outward-Normal-Definition`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), §4.3 (p. 157) and §5.8 (p. 236); L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Appendix C.1.
- **Premises and definition in source:**
  - On a Lipschitz boundary represented locally as the epigraph $t > \gamma(y)$ of a Lipschitz function $\gamma : \mathbb{R}^n \to \mathbb{R}$ after a rigid motion $m : \mathbb{R}^{n+1} \to \mathbb{R} \times \mathbb{R}^n$, the outward unit normal at a differentiability point of $\gamma$ is $L^{-1}\frac{(-1, \nabla\gamma(y))}{\sqrt{1 + |\nabla\gamma(y)|^2}}$, where $L$ is the linear part of $m$.
  - Globally on $\partial\Omega$, the outward unit normal $\nu$ is a Borel-measurable vector field agreeing $\mathcal{H}^n$-a.e. with this chart formula in every fitting Lipschitz chart.

## Binder table

Target declarations in `AnalysisBase.Spec.Domains.OutwardNormal`:
`graphNormal`, `LipschitzChart.outwardNormal`, `IsOutwardNormal`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` (all three declarations) | `source` | Graph dimension $n \ge 0$ in ambient space $\mathbb{R}^{n+1}$. |
| `(γ : Ambient n → ℝ)`, `(y : Ambient n)` (in `graphNormal`) | `source` | Graph function $\gamma$ and base point $y \in \mathbb{R}^n$. |
| `(c : LipschitzChart n)` (`motion`, `graph`, `lipConst`, `lip`, `radius`, `radius_pos`), `(x : Ambient (n + 1))` (in `outwardNormal`) | `source` | Lipschitz boundary chart of `Lipschitz-Boundary` and ambient point $x \in \mathbb{R}^{n+1}$. |
| `(Ω : Set (Ambient (n + 1)))` (in `IsOutwardNormal`) | `source` | Subset $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(ν : Ambient (n + 1) → Ambient (n + 1))` (in `IsOutwardNormal`) | `source` | Candidate outward unit normal vector field. |

## Definition verdicts

1. **Body:** PASS.
   - `graphNormal γ y = (√(1 + ‖∇ γ y‖ ^ 2))⁻¹ • WithLp.toLp 2 (-1, ∇ γ y)` is orthogonal to the graph tangent space $\{(\langle\nabla\gamma(y), v\rangle, v)\}$, points downward (out of the epigraph $t > \gamma(y)$), and has unit Euclidean norm.
   - `LipschitzChart.outwardNormal c x` pulls `graphNormal c.graph (c.motion x).snd` back by `c.motion.linearIsometryEquiv.symm`.
   - `IsOutwardNormal Ω ν` requires `Measurable ν` and a.e. agreement with `c.outwardNormal` on `ball x₀ c.radius` with respect to `boundaryMeasure Ω` for every fitting chart `(c, x₀)`.
2. **Carrier or type:** PASS. `ChartSpace n` for `graphNormal`, `Ambient (n + 1)` for `outwardNormal`, and `Prop` for `IsOutwardNormal`.
3. **Well-definedness independent of representatives:** PASS. `IsOutwardNormal Ω ν` depends only on the `boundaryMeasure Ω`-a.e. equivalence class of the Borel field `ν` (and `Lipschitz-Domain-Outward-Normal` proves that any two satisfying it agree `boundaryMeasure Ω`-a.e. on bounded Lipschitz domains).
4. **Characterization vs. mere consistency:** PASS. Characterizes the outward unit normal on any Lipschitz boundary (matching Evans Appendix C.1 and Evans–Gariepy §4.3 / §5.8); the note also transparently discloses that on a set with no fitting chart, `IsOutwardNormal` says only `Measurable ν`.
5. **Arbitrary choice / junk values:** PASS. `1 + ‖∇ γ y‖ ^ 2 ≥ 1 > 0` so `√(...)⁻¹` never divides by zero. Where `γ` is not differentiable, `∇ γ y = 0` yields `(-1, 0)`, which affects only a `boundaryMeasure Ω`-null set by Rademacher's theorem and the area formula, so `IsOutwardNormal` is unaffected. No `Classical.choose` is used.

## Source vs. note vs. Lean

- **Source against note:** Faithfully cites Evans Appendix C.1 and Evans–Gariepy §4.3 / §5.8, noting the height-coordinate-first convention.
- **Note against Lean:** All three declarations in `AnalysisBase.Spec.Domains.OutwardNormal` match the note's Statement, Behaviour, and Fidelity verbatim.

## Mechanical warnings

`mfg.py coherence` reports `1069 notes, 0 problems` and no warnings for `Lipschitz-Outward-Normal-Definition`.
