Verdict: PASS

# Fidelity audit: `Cube-Torus-Extended-Lp-Norm`

**Note:** `vault/AnalysisBase/Domains/Cube-Torus-Extended-Lp-Norm.md`
**Challenge:** `Challenges/AnalysisBase/Domains/CubeTorus.lean` (`Challenges.AnalysisBase.Domains.CubeTorus`)
**Declaration:** `AnalysisBase.Domains.cubeToTorus_eLpNorm`
**Sources:** `project-lemma` (no printed source; `brezisFunctionalAnalysisSobolev2010` is listed as background only, as plainly disclosed in `## Fidelity` under `plan.md` section 7, 22 November 2026 ruling).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`). (The note lists all three families in `authored_by`, so every family may audit it.)

## Source premises and quantifiers (reconstructed first)

This is a `project-lemma` bridge theorem for the library's cube-to-torus model (`AnalysisBase.Spec.Domains.CubeTorus` and `AnalysisBase.Spec.Domains.Torus`). No printed theorem in Brezis states this transfer lemma; Brezis (2011) is cited solely as background on $L^p$ norms. The note's `## Fidelity` section states plainly: *"The note is a project lemma with no printed source: the citation of Brezis is background only."*

Expected statement and conventions:
- For any dimension $d \in \mathbb{N}$, any normed abelian group $E$, any function $f : \mathbb{R}^d \to E$ (no measurability or periodicity assumed), and any exponent $p \in [0, \infty]$:
  $$\operatorname{eLpNorm}(\operatorname{cubeToTorus}(f), p, \operatorname{torusMeasure} d) = \operatorname{eLpNorm}(f, p, \operatorname{volume}|_{[0,1)^d}).$$
- Mathlib's `MeasureTheory.eLpNorm f p μ` equals `∞` if `¬ AEStronglyMeasurable f μ`, `0` if `AEStronglyMeasurable f μ ∧ p = 0`, `eLpNormEssSup f μ` if `AEStronglyMeasurable f μ ∧ p = ∞`, and `(∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)` otherwise.

## Lean signature reviewed

In `Challenges/AnalysisBase/Domains/CubeTorus.lean:27-31`:

```lean
theorem cubeToTorus_eLpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (cubeToTorus f) p (torusMeasure d) =
      eLpNorm f p (volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1))
```

With specification definitions:
- `torusMeasure d := Measure.pi (fun _ => AddCircle.haarAddCircle)` (`lean/AnalysisBase/Spec/Domains/Torus.lean:24-25`).
- `cellEquiv d := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)` (`Torus.lean:39-40`).
- `torusSection d x := WithLp.toLp 2 ((cellEquiv d) x).val` (`Torus.lean:51-52`).
- `cubeToTorus f x := f (WithLp.ofLp (torusSection d x))` (`lean/AnalysisBase/Spec/Domains/CubeTorus.lean:29-31`).

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | typing | Dimension index for `Fin d → ℝ` and `UnitAddTorus (Fin d)`. |
| `{E : Type*}` | typing | Universe-polymorphic codomain type of `f`. |
| `[NormedAddCommGroup E]` | typing | Norm structure required by `MeasureTheory.eLpNorm`. |
| `(f : (Fin d → ℝ) → E)` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Arbitrary coordinate-space function (no measurability or periodicity needed). |
| `(p : ℝ≥0∞)` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Extended exponent `p ∈ [0, ∞]` for `MeasureTheory.eLpNorm`. |

## Conclusion, edge cases, and junk values

- **Mathematical correctness:** The map `s : UnitAddTorus (Fin d) → (Fin d → ℝ)` given by `s x = (cellEquiv d x).val` is a `MeasurableEmbedding` (composition of the measurable equivalence `cellEquiv d` onto the measurable cell `∏_i (0, 1]` with subtype coercion), and pushes `torusMeasure d` forward to `volume.restrict (∏_i (0, 1])`. Since the symmetric difference of `∏_i (0, 1]` and `∏_i [0, 1)` lies in the finite union of hyperplanes `{x | x i = 0 ∨ x i = 1}`, which has Lebesgue measure `0`, `volume.restrict (∏_i (0, 1]) = volume.restrict (∏_i [0, 1))`. Applying `MeasurableEmbedding.eLpNorm_map_measure` yields the exact equality for all `f` and `p`.
- **Edge case `d = 0`:** Both `UnitAddTorus (Fin 0)` and `Fin 0 → ℝ` are singletons with unit total mass (`volume.restrict univ = volume`), and `cubeToTorus f` evaluates `f` at the unique point. Both sides equal `‖f 0‖ₑ` for `0 < p ≤ ∞` and `0` for `p = 0`.
- **Edge cases `p = 0`, `p = ∞`, and non-measurable `f`:** Verified against `MeasureTheory.eLpNorm` (`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:92`): for non-`AEStronglyMeasurable` `f`, both sides equal `∞` at every `p` (since `MeasurableEmbedding` preserves `AEStronglyMeasurable` in both directions); for `AEStronglyMeasurable` `f` at `p = 0`, both sides equal `0` (not the measure of the support); at `p = ∞`, both sides equal `eLpNormEssSup`. All of these are plainly disclosed in the note's `## Statement` (`Convention.`) and `## Fidelity` sections.
- **No junk values or hidden choices:** Both sides use Mathlib's canonical `eLpNorm` with no division, no `Classical.choose` dependence on representatives, and genuine probability measures on both sides.
- **Constants and witnesses:** No constants or existential witnesses appear in the conclusion.
- **Non-vacuity:** Satisfied by e.g. `d = 1`, `E = ℝ`, `f = 1` (giving `0` at `p = 0` and `1` for all `0 < p ≤ ∞`) and `f x = x 0` (giving `(p + 1)^{-1/p}` for `0 < p < ∞` and `1` for `p = ∞`).
- **Coherence:** `mfg.py coherence` reports no warnings specific to `Cube-Torus-Extended-Lp-Norm` (only the 2 pre-existing `book --all` status/book edition notices on `main`).

## Fidelity section check

The note's `## Statement` and `## Fidelity` sections accurately document the `project-lemma` status (no printed source; Brezis is background only), the exact `eLpNorm` convention at `p = 0` and for non-measurable `f`, the `d = 0` case, and the challenge reference `Challenges.AnalysisBase.Domains.CubeTorus`.

## Verdict

PASS. `AnalysisBase.Domains.cubeToTorus_eLpNorm` is mathematically sound and accurately documented with the required `project-lemma` and `p = 0` disclosures.
