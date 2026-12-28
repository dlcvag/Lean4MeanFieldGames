# Fidelity comparison: `AG-Arclength`

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Arclength.md`
- **Lean declaration:** `CrowdCollision.arclength` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (line 367) and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean` (line 389)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026` (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 line 364, Assumption A2 lines 614–624, Proposition 5.8 lines 1954 and 1985)
- **Fingerprint:** `b46f11cd94afdf8cfd78cddec58d7d1ea5b0896dd3f2fd022a3db85a80a9ccaa`

## Premises reconstructed from the source

From Section 2 (line 364), Assumption A2 (lines 614–624), and Proposition 5.8 (lines 1954 and 1985):

- On the planar boundary $\Gamma = \partial\Omega$ of a bounded Lipschitz domain $\Omega \subset \mathbb{R}^2$, $ds$ denotes Euclidean arclength measure, i.e., the 1-dimensional Hausdorff measure $\mathcal{H}^1$ on the Euclidean plane $\mathbb{R}^2$, normalized so that a line segment of Euclidean length $\ell$ has measure $\ell$ and a Lipschitz graph $s \mapsto (\varphi(s), s)$ has measure $\sqrt{1 + \varphi'(s)^2}\,ds$.
- Because `ℝ × ℝ` carries the sup norm in Mathlib rather than the Euclidean norm, Euclidean arclength must be defined on `Plane = EuclideanSpace ℝ (Fin 2)` so that diagonal curves are measured by Euclidean length rather than $\ell^\infty$ length.

## Lean definition

```lean
def arclength : Measure Plane := Measure.hausdorffMeasure 1
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| *(none — 0-argument definition `arclength : Measure Plane`)* | typing | Measure-valued constant on the Euclidean plane representing arclength $ds$ (`docs/SPEC_CHANGES.md`, 10 December 2026; Section 2, line 364). |

## Definition audit

1. **Body — PASS.** `Measure.hausdorffMeasure 1` on `Plane` is Mathlib's 1-dimensional Hausdorff measure `μH[1]` built from the gauge $\mathrm{diam}^1$ in the Euclidean metric. Because the 1D volume-to-diameter normalization constant is $\omega_1 / 2^1 = 2/2 = 1$ (matching Mathlib's `MeasureTheory.hausdorffMeasure_real : (μH[1] : Measure ℝ) = volume` and `AnalysisBase.Sobolev.surfaceHausdorff 1`), it assigns exact Euclidean length to every line segment and rectifiable curve without any scaling factor discrepancy.
2. **Carrier / type — PASS.** `Measure Plane` (`Measure (EuclideanSpace ℝ (Fin 2))`) uses the Euclidean norm rather than the sup norm of `ℝ × ℝ`, matching `AG-Plane` and `AG-Outward-Normal`.
3. **Well-definedness / independence of representatives — PASS.** Canonical Euclidean 1-dimensional Hausdorff measure, invariant under all Euclidean rigid motions (`Plane ≃ᵃⁱ[ℝ] Plane`), completely independent of boundary parametrizations or coordinate charts.
4. **Characterization vs consistency — PASS.** Restricted to the boundary $\Gamma = \partial\Omega$ of any Lipschitz domain (or any rectifiable curve), `arclength` equals the Euclidean arclength measure $ds$ of Section 2 and Proposition 5.8. Its behavior on sets of Hausdorff dimension $\neq 1$ (infinite on positive-area sets, zero on countable sets) is standard for $\mathcal{H}^1$ and explicitly noted in `AG-Arclength.md` (line 16).
5. **Arbitrary choices and junk values — PASS.** No `Classical.choose` and no junk values.
6. **Spec match and mechanical checks — PASS.** Identical in `MainTheorems.lean` (line 367) and `Spec/Definitions.lean` (line 389). `mfg.py coherence` reports 0 problems on this branch; `arclength` has type `Measure Plane` (not `Prop`).

Verdict: PASS
