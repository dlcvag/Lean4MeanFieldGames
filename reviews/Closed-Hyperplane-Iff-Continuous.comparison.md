# Fidelity comparison: Closed-Hyperplane-Iff-Continuous

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Statement or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Proposition 1.5, printed p. 5 (PDF p. 20), with the definition of an affine hyperplane on printed p. 4 (PDF p. 19). Offset PDF = printed + 15, confirmed at printed 6/PDF 21, 46/PDF 61, 86/PDF 101. Text layer used. Standing assumption (p. 4): "In the following, E denotes an n.v.s."; real scalars (Preface).

Definition (p. 4): an affine hyperplane is H = {x in E : f(x) = alpha} where f is a linear functional that does not vanish identically and alpha is a real constant; the footnote says f is NOT assumed continuous. Proposition 1.5: the hyperplane H = [f = alpha] is closed (norm topology) if and only if f is continuous. The proof treats the case f non-identically-zero (that is what makes H^c nonempty).

## Statement of the note against the source

The note drops "f does not vanish identically": f is any linear functional E -> R, alpha any real, and the level set {f = alpha} is closed iff f is continuous. The note's Fidelity section records this as a deliberate generalisation. It is a generalisation, hence allowed under plan.md section 14 (the most general version prevails) provided I prove it. Proof sketch: if f = 0 then f is continuous, and the level set is E (alpha = 0) or empty (alpha != 0), both closed, so both sides of the equivalence hold. If f is nonzero the source applies. So the stronger statement is true. Standalone, LaTeX only; the Statement does not need the f != 0 proviso.

## Lean (`isClosed_hyperplane_iff_continuous`)

`(f : E →ₗ[ℝ] ℝ) (α : ℝ) : IsClosed {x | f x = α} ↔ Continuous f` over a real normed space E; closedness and continuity in the norm topology. `E →ₗ[ℝ] ℝ` is an arbitrary linear functional (not continuous), as in the source's footnote.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, [NormedAddCommGroup E] | typing | the n.v.s. E |
| [NormedSpace ℝ E] | standing | n.v.s. over the reals |
| f : E →ₗ[ℝ] ℝ | source | linear functional, not assumed continuous |
| (missing) f not identically zero | ruled | omitted, a generalisation of the source's setting allowed by plan.md section 14, with my proof sketch above (f = 0 case is trivial) |
| α : ℝ | source | the constant alpha |
| conclusion IsClosed iff Continuous | source | Proposition 1.5 |

## Constants and witnesses

None.

## Traps

- Topology: both "closed" and "continuous" are in the norm topology of E; correct.
- Junk values: none (no division in the statement; the proof's division by f y is internal). Vacuity: none, equivalence has both truth values (f discontinuous implies level sets dense, hence not closed unless E trivial; f continuous gives closed).
- Generalisation: dropped nonvanishing is the only difference; true as shown. For alpha with the level set empty (only possible when f = 0) both sides are true.
- Mathlib restatement: close but not identical. The proof is about 15 lines and reduces to Mathlib's `LinearMap.continuous_iff_isClosed_ker` (continuity of a linear functional iff its kernel is closed) via a translation. Mathlib has the kernel form of the result, not this exact level-set form, so I would not require `restates_mathlib`, but it is a short derivation from Mathlib; mention to the owner.

Verdict: PASS. The Lean statement is Proposition 1.5 with the nonvanishing proviso removed, which I proved harmless; norm topology and linearity-without-continuity match the source.
