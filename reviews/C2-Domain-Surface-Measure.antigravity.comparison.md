# Audit comparison: `C2-Domain-Surface-Measure`

Verdict: PASS
Rechecked on 13 December 2026 (following commit `3a7400888`): the challenge statement `AnalysisBase.Domains.tendsto_strip_average_euclideanHausdorff` is unchanged; the note now names only this single challenge target (leaving `C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff` as an internal bridge lemma), carries the `project-lemma` tag, and states plainly in `## Fidelity` that no printed source states the formula.

## Source reconstruction (before reading note and Lean)

- **Project-lemma status and background sources:**
  - This is a project lemma with no printed source stating the strip-average formula directly.
  - Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, rev. ed., §3.3–3.4 (Area and Coarea formulas), present in `literature/books/foundations/EvansGariepy2015.pdf`, supplies the area formula underlying the Hausdorff surface measure side.
  - Gomes and Ricciardi (2026), *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (`gomesTimeDependentFirstOrder2024`), present in `literature/papers/GomesRicciardi2026/final_version.tex`, uses the $C^2$ signed-distance formulation of a smooth domain (see `docs/drafts/GomesRicciardi2026/DESIGN-SMOOTH.md`, Q1 and Q3).
- **Mathematical statement:** For a bounded open domain $\Omega \subseteq \mathbb{R}^{n+1}$ ($n \ge 0$) whose signed distance function $d(x) = \operatorname{dist}(x, \partial\Omega)$ on $\Omega$ and $-\operatorname{dist}(x, \partial\Omega)$ outside $\Omega$ is of class $C^2$ on an open neighborhood $U \supseteq \partial\Omega$, the inner strip averages of any continuous $\varphi : \mathbb{R}^{n+1} \to \mathbb{R}$ converge to the boundary surface integral against the $n$-dimensional Euclidean Hausdorff measure $\mathcal{H}^n$ (normalized to agree with Lebesgue measure on $n$-dimensional subspaces):
  $$\lim_{\varepsilon \to 0^+} \frac{1}{\varepsilon} \int_{\{x \in \Omega : \operatorname{dist}(x, \partial\Omega) < \varepsilon\}} \varphi(x) \, dx = \int_{\partial\Omega} \varphi \, d\mathcal{H}^n.$$

## Binder table

Declaration: `AnalysisBase.Domains.tendsto_strip_average_euclideanHausdorff` in `Challenges.AnalysisBase.Domains.C2CollarSurfaceMeasure` (and `AnalysisBase.Domains.C2CollarSurfaceMeasure`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | ruled (plan.md, section 14) | Ambient Euclidean space `Ambient (n + 1)` (`ℝ^(n+1)`, dimension at least 1) per `plan.md` section 14; includes `n = 0` where `μHE[0]` is counting measure on finite boundary points. |
| `{Ω : Set (Ambient (n + 1))}` | source | Bounded open $C^2$ domain $\Omega \subseteq \mathbb{R}^{n+1}$ (empty set allowed; both sides vanish). |
| `{U : Set (Ambient (n + 1))}` | source | Open neighborhood of $\partial\Omega$ on which the signed distance function is $C^2$. |
| `(hΩ : IsOpen Ω)` | source | Openness of $\Omega$. |
| `(hb : Bornology.IsBounded Ω)` | source | Boundedness of $\Omega$ (gives compact $\overline{\Omega}$ and $\partial\Omega$, and finite boundary surface measure). |
| `(hU : IsOpen U)` | source | Openness of the neighborhood $U$. |
| `(hFU : frontier Ω ⊆ U)` | source | $U$ contains $\partial\Omega$. |
| `(hd : ContDiffOn ℝ 2 (fun x => open Classical in if x ∈ Ω then infDist x (frontier Ω) else -infDist x (frontier Ω)) U)` | source | $C^2$ regularity of the signed distance function near $\partial\Omega$ (the `IsC2Domain` formulation for Gomes–Ricciardi). |
| `{φ : Ambient (n + 1) → ℝ}` | source | Continuous test function on $\mathbb{R}^{n+1}$. |
| `(hφ : Continuous φ)` | source | Continuity of $\varphi$. |

## Statement, non-vacuity, and fidelity check

- **Note vs. Lean/Challenge:** `AnalysisBase.Domains.tendsto_strip_average_euclideanHausdorff` in `Challenges/AnalysisBase/Domains/C2CollarSurfaceMeasure.lean` matches the Lean implementation in `lean/AnalysisBase/Domains/C2CollarSurfaceMeasure.lean` verbatim (including `{n : ℕ}`), matches `Challenges/AnalysisBase/Domains/C2CollarSurfaceMeasure.json`, and matches the note's statement and generated signature.
- **Project-lemma compliance:** The note carries `"project-lemma"` in `tags`, states plainly in `## Fidelity` that no printed source states the formula, and explains in `## Why it matters` why the internal measure-identity lemma `C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff` is not a named result of the note.
- **No constants or witnesses:** The theorem introduces no existential constants; the strip-average limit equals the exact integral against `μHE[n]` (`MeasureTheory.Measure.euclideanHausdorffMeasure n`, normalized to agree with Lebesgue measure on $n$-dimensional subspaces).
- **Non-vacuity and junk values:**
  - `ε⁻¹` is evaluated along `𝓝[>] 0`, so `ε > 0` eventually and division by zero never enters the limit.
  - Because `Ω` is bounded, `closure Ω` and `frontier Ω` are compact, so continuous `φ` is bounded and integrable on both the inner strip `{x ∈ Ω : infDist x (frontier Ω) < ε}` (against Lebesgue `volume`) and `frontier Ω` (against `μHE[n]`, which is finite on the compact $C^2$ hypersurface `frontier Ω`).
  - For nonempty bounded open `Ω`, `x ∈ Ω` implies `infDist x (frontier Ω) > 0`, so `{x ∈ Ω : infDist x (frontier Ω) < ε}` coincides with `{0 < d < ε}`. For `Ω = ∅`, `frontier ∅ = ∅`, `infDist x ∅ = 0` so `d ≡ 0` is `C²`, and both sides equal `0`.
  - For `n = 0`, `μHE[0]` is counting measure on the finite boundary endpoints of bounded open subsets of `ℝ`, matching the 1D strip limit; touching intervals like `(0, 1) ∪ (1, 2)` are excluded by `hd` because `d(x) = abs (x - 1)` is not differentiable at `1`.
  - Slits, cusps, and isolated boundary points are excluded by `hd`; along any interior closest-point segment `‖∇d‖ = 1`, so `‖∇d‖ = 1` on `frontier Ω` automatically.
- **Mechanical warnings:** `python3 tools/mfg.py coherence` reports 0 problems (only the expected open-task warning for `C2-COLLAR-SURFACE-MEASURE`).

## Verdict

Theorem verdict: **PASS**. `AnalysisBase.Domains.tendsto_strip_average_euclideanHausdorff` faithfully formalizes the identification of the $C^2$ inner strip-average limit with integration against the normalized Euclidean Hausdorff surface measure `μHE[n]` on $\partial\Omega$, with no excess hypotheses, no junk-value degeneracies, and full project-lemma documentation.
