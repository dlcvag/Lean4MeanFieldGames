# Audit of Mathlib-Convolution (system claude)

## Premises (from the source, which is Mathlib's definition and docstring)

`convolution f g L mu := fun x => ∫ t, L (f t) (g (x - t)) ∂mu`, for `f : G -> E`, `g : G -> E'`, `L : E ->L[K] E' ->L[K] F`, `mu : Measure G` (default volume), with `[Sub G]`, `[MeasurableSpace G]`, `NontriviallyNormedField K`, normed groups E, E', F, K-spaces, `NormedSpace ℝ F`. G is not a group in this definition. The integral is the Bochner integral, which is 0 when the integrand is not integrable or F is not complete.

## Definition verdicts

- Body: matches Mathlib's `convolution_def` (rfl).
- Carrier/type: `G -> F`; matches the note.
- Representatives: defined pointwise on functions, not classes; the value at a point depends on the representative of f, g only through the integral, so changing f, g on null sets (for f, and for g off a null set of t) leaves it unchanged.
- Characterizes what the source means: it is the convolution integral where it exists; elsewhere the junk value 0 is used. The note states this junk value explicitly in the behaviour section and links to the existence predicate. That is accurate (including the "F not complete" case).
- Arbitrary choice: none beyond the Bochner integral's convention of 0.
- Remark: the note says "normed field K"; Mathlib asks for a nontrivially normed field (needed for the continuous linear maps). Not misleading. The note does not say G needs no group structure; its statement says "subtraction operation", correct.
- Links resolve.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| G with measurable space and subtraction | typing |
| mu measure on G | source |
| K nontrivially normed field, E, E', F normed K-spaces | typing |
| NormedSpace R F | typing |
| L continuous K-bilinear map | source |
| f : G -> E and g : G -> E' | source |

## Mechanical warnings

None: all explicit arguments, function-valued definition.

Verdict: PASS
