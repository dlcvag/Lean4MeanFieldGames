# Fidelity comparison: Riemann-Integral-Eq-Lebesgue-Integral

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Friedman1982.pdf, printed pp. 62–63 (PDF 35), Theorem 2.11.2.

For every finite real interval a < b and bounded real function f on [a,b], if all tagged Riemann sums converge as the mesh tends to zero, f is Lebesgue integrable and its Lebesgue integral equals that Riemann limit. Tags include endpoints. Boundedness is explicit in the source; no measurability premise is added.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a : ℝ | source | Explicit source data or assumption. |
| b : ℝ | source | Explicit source data or assumption. |
| hab : a < b | standing | Ordered nondegenerate interval in §2.11 partitions. |
| f : ℝ → ℝ | source | An arbitrary interval function may be extended arbitrarily outside [a,b]. |
| hf : BoxIntegral.Integrable … Riemann … volume | source | Explicit source data or assumption. |
| x : Fin 1 → ℝ in the integrand | typing | Coordinates for the one-dimensional interval; x 0 is the scalar coordinate. |
| Box.lower = a; Box.upper = b; Box.lower_lt_upper = hab | typing | Mathlib box fields encode the same endpoints, without extra premises. |

## Comparison and adversarial checks

Source → note: exactly the real interval consistency theorem. Explicit boundedness is omitted legitimately: convergence of all tagged sums bounds f on the closed interval by varying one tag while holding all others fixed in a sufficiently fine partition. The restriction a<b is visible; this is the source’s ordinary partition convention, and the degenerate interval case would give two zero integrals.

Note → Lean: inspected `lean/AnalysisBase/Lp/RiemannLebesgue.lean:551` and the challenge at line 62. Both assert the identical conjunction of `IntegrableOn` and integral equality. The box uses Fin 1, the volume additive map, and `IntegrationParams.Riemann`; upstream this has bRiemann=true, bHenstock=true, bDistortion=false, hence a constant mesh bound and tags in the closed subboxes. This is not Henstock–Kurzweil integrability. The coordinate identification preserves Lebesgue measure.

Definitions: the upstream integral chooses a limit only when integrability holds, otherwise returns zero. Here hf selects the genuine branch; the nontrivial partition filter and Hausdorff codomain give uniqueness. The conclusion separately establishes Lebesgue integrability, excluding a junk Bochner equality. No local structure or hidden assumption occurs. This is a theorem about actual functions, not chosen a.e. representatives; changing values on arbitrary null sets need not preserve Riemann integrability, and the statement does not claim that.

Vacuity witness: f=1 on [0,1] satisfies the premise and both integrals are 1. There is no solution witness or uniform constant in the conclusion. Readability and target strength match the source. Compact support, L∞ duality, weak L¹ compactness and vector-codomain traps do not apply.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

