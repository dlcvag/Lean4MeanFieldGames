# Fidelity comparison: Lebesgue-Criterion-Riemann-Integrability

Auditor: codex (OpenAI), 2026-11-24. Independent comparison; no other comparison or audit fixture was read.

## Source premises reconstructed before the note and Lean

Source inspected: `literature/books/foundations/Friedman1982.pdf`, section 2.11, printed pp. 61–63 (PDF pages 34–35), including Theorem 2.11.1 and the preceding definitions of Darboux and Riemann integrability. The scanned pages were inspected as rotated page images. The bibliography entry is `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`.

Before reading the note body or either Lean statement: for arbitrary real endpoints a < b, let f be a bounded real-valued function defined on the closed bounded interval [a,b]. No measurability is assumed. The source uses arbitrary finite strictly increasing partitions a=x0<...<xn=b and arbitrary sample points yi in [x(i-1),xi]. Riemann integrability means the existence of one real K to which all such tagged sums converge as the mesh tends to zero, equivalently equality of the upper and lower Darboux integrals. Theorem 2.11.1 states equivalence with continuity almost everywhere on [a,b], with Lebesgue null exceptional set and relative continuity at the endpoints. The theorem does not assert ordinary continuity on all of R. The integral value K may depend on a,b,f; the theorem has no uniform constant. The strict partition convention supplies a < b; degenerate intervals are outside this presentation.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `a : ℝ` | source | Arbitrary finite left endpoint. |
| `b : ℝ` | source | Arbitrary finite right endpoint. |
| `hab : a < b` | standing | The source uses a strict partition a=x0<...<xn=b. |
| `f : ℝ → ℝ` | typing | A total extension of the source's real function on [a,b]; both sides depend only on its restriction. |
| `hb : Bornology.IsBounded (f '' Icc a b)` | source | Precisely the source's boundedness premise on [a,b]. |
| Box field `lower := fun _ : Fin 1 => a` | typing | One-coordinate encoding of the left endpoint. |
| Box field `upper := fun _ : Fin 1 => b` | typing | One-coordinate encoding of the right endpoint. |
| Box field `lower_lt_upper := fun _ => hab` | typing | Supplies the source's endpoint inequality in the box type. |
| `Riemann.bRiemann = true` | source | Mesh is controlled by a constant radius, as in the source. |
| `Riemann.bHenstock = true` | source | Each tag belongs to its own closed subinterval. |
| `Riemann.bDistortion = false` | typing | No extra geometric restriction is imposed; in one dimension box distortion is fixed. |
| `x : Fin 1 → ℝ` in the integrand `f (x 0)` | typing | Canonical identification of a one-dimensional coordinate vector with a real number. |
| `x : ℝ` under `∀ᵐ x ∂volume.restrict (Icc a b)` | source | Almost every point of the interval, for Lebesgue measure. |
| Existential real integral value in `BoxIntegral.Integrable` | source | The source's real K, common limit of every sufficiently fine tagged Riemann sum. |

The Box and IntegrationParams fields are upstream structures and are listed to make their meaning explicit. There are no project-defined structures or bundles in the theorem's statement and no hidden local hypotheses.

## Source against note; note against Lean

The Statement is the complete one-dimensional Lebesgue criterion for a bounded function, with no measurability, differentiability, or preexisting integrability assumption. The source p. 62 has both directions. Relative continuity on [a,b] is the natural meaning of continuity for the source's domain; the ambient total function can be arbitrary outside [a,b]. Since the endpoints form a null set, replacing relative continuity by full continuity in the a.e. clause would also leave the criterion unchanged for a fixed extension, but the relative formulation is clearer.

The theorem at `lean/AnalysisBase/Lp/RiemannLebesgue.lean:619` has exactly the note's assumptions and equivalence. `Challenges/AnalysisBase/Lp/RiemannLebesgue.lean:84` repeats the signature and imports Mathlib alone. The formal result is not merely the easier sufficiency direction. Although the implementation also develops box-level and integral-equality theorems, none is substituted for this requested target.

## Definitions and mathematical checks

- **Body: PASS.** Inspected upstream `BoxIntegral.HasIntegral` and `Integrable` in `Mathlib/Analysis/BoxIntegral/Basic.lean`: integrability is existence of a real limit of tagged sums. `IntegrationParams.Riemann` has the constant-mesh and in-subbox-tag parameters, not gauge-integral parameters. `BoxAdditiveMap.volume` multiplies by the product of side lengths, hence by subinterval length in dimension one.
- **Carrier: PASS.** The box uses `Fin 1`, so `x ↦ x 0` is the canonical real coordinate. It is not a zero-dimensional box and has positive length because a<b.
- **Representatives: PASS with the intended pointwise meaning.** The function is pointwise, not an Lp equivalence class; Riemann integrability must not be defined on a.e.-equivalence classes. The restriction to [a,b] is respected exactly. For example, the rational indicator is equal to zero a.e. but is not Riemann integrable; the target correctly distinguishes it from zero through its discontinuities.
- **Characterization: PASS.** Both sides express the source's original properties. Neither defines Riemann integrability by a.e. continuity, so the equivalence is substantive rather than definitional.
- **Choice dependence: PASS.** No `Classical.choose` or junk integral value occurs in the statement. The upstream numerical `BoxIntegral.integral` has a zero fallback, but the theorem uses the existence predicate `Integrable`, not that totalized value.
- **Vacuity:** a=0, b=1, f=0 satisfy the hypotheses and both conclusions. The bounded rational indicator on [0,1] satisfies the assumptions while both sides of the equivalence are false, showing that the hypotheses do not already impose continuity or integrability.
- **Independent proof sketch:** Riemann integrability makes the total length of subintervals where the oscillation exceeds any fixed ε arbitrarily small; a countable union over ε=1/k gives a null discontinuity set. Conversely, cover the null discontinuity set by open intervals of arbitrarily small total length, bound their contribution by the oscillation bound from hb, and use continuity plus compactness on the remaining closed set to make the difference of upper and lower sums small. This is the source argument and establishes the full equivalence.
- **Junk values:** The statement contains no `fderiv`, quotient by a possibly zero quantity, or Bochner-integral equality. Boundedness is actual boundedness of the entire image, not essential boundedness. The source's integrability premise has not been smuggled into hb.
- **Constants and witnesses:** The existential integral value can depend on a,b,f. The continuity exceptional set also depends on them. No estimate claims a universal constant and no mesh is chosen uniformly for all functions. These dependencies match the source.
- **Readability and known traps:** The explicit box implementation in the prose is somewhat technical but faithfully names the integral used. There is no vector-valued extension, duality claim, compact-support assertion, or L1 weak-compactness claim. The degenerate interval a=b lies outside the source's strict-partition setting, so its exclusion does not discard an exponent endpoint or conceal a false case.

## Mechanical warnings and evidence boundary

The coordinating auditor ran `python3 tools/mfg.py coherence` without writes. It reported no warning for this declaration and no argument-free `Prop` in its closure. Exit status 1 was due to two stale generated book editions; other warnings concerned unrelated GPSM tasks. The local statement introduces no bundle or proposition hiding an extra theorem. This comparison inspected the relevant upstream definitions, note, proof, and independent target; it did not rebuild or record an audit.

Verdict: PASS — The bounded-function hypotheses and the full Riemann-integrability equivalence agree with Friedman, including relative endpoint continuity and the pointwise nature of Riemann integration.
