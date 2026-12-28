# Audit of Mathlib-Convolution-Exists-At (system claude)

## Premises (from the source, which is Mathlib's definition and docstring)

`ConvolutionExistsAt f g x L mu := Integrable (fun t => L (f t) (g (x - t))) mu`; docstring: the convolution exists at x when that function is integrable. Instances: `[Sub G]`, `[MeasurableSpace G]`, `NontriviallyNormedField K`, normed K-spaces E, E', F.

## Definition verdicts

- Body: matches exactly (note states the same integrand, Bochner integrability with respect to mu).
- Carrier/type: `Prop`.
- Representatives: it depends on f, g, x as functions; integrability is insensitive to a.e. changes, which is not claimed by the note.
- Characterizes what the source means: this is the stated meaning of "exists at x"; the note's behaviour section says correctly that when it fails, `convolution f g L mu x` is 0 (junk value of the Bochner integral). The converse is not claimed.
- Arbitrary choice/junk: none, it is a Prop.
- Link to Mathlib-Convolution and Mathlib-Integrable resolve.
- Remark: the note does not require NormedSpace R F, and Mathlib does not for this definition either; consistent.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| G with measurable space and subtraction | typing |
| K, E, E', F normed structures | typing |
| f, g, x | source |
| L continuous K-bilinear map | source |
| mu measure | source |

## Mechanical warnings

None: a Prop with explicit arguments, not an argument-free Prop.

Verdict: PASS
