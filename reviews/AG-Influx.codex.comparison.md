# Fidelity comparison: AG-Influx

Source premises reconstructed before opening the note or Lean: Lines 362–391 fix a planar bounded simply connected Lipschitz domain, arclength ds, positive part a⁺ = max(a,0), and e(θ) = (cos θ,sin θ). Section 3, lines 424–441, assumes v ∈ C¹,α_loc(Ω;ℝ²) for some α ∈ (0,1], m ∈ C⁰,¹_loc(Ω), and m ≥ 0. For every x ∈ Ω and 0 < r < dist(x,∂Ω), F_r(x) = ∫∂B_r(x) m(y) max(-(v(y)-v(x))·ν(y),0) ds. Under y = x + r e(θ), ν = e(θ) and ds = r dθ, giving the angular integral with factor r. It measures inward relative velocity, not absolute drift. These assumptions ensure a finite integral and avoid radius-zero or negative-radius interpretations.

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the registry-selected author version.

Lean inspected: `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:50`; auxiliary bodies are in the same file.

Verdict: PASS

The angular formula is exactly the source boundary integral on the stated
positive-radius continuous inputs, and the note explicitly describes its
values outside that domain. No asymptotic theorem is claimed by this definition.

## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| m : ℝ × ℝ → ℝ | source |
| v : ℝ × ℝ → ℝ × ℝ | source |
| x : ℝ × ℝ | source |
| r : ℝ | source |
| θ, angular integration variable | source |
| ePlane's θ argument | source |
| dotPlane's two vector arguments | typing |
| Ω planar bounded simply connected Lipschitz domain (source context, not a Lean argument) | standing |
| x ∈ Ω and 0 < r < dist(x,∂Ω) in the source | source |
| α ∈ (0,1], v ∈ C¹,α_loc, m locally Lipschitz, m ≥ 0 (source context) | source |
| Continuous m and v, sufficient for the note's integral interpretation | ruled (plan.md section 14, concrete calculus and measure theory; direct verification below) |
| r > 0 for the note's geometric interpretation | source |

No structure or bundle is used by influx. In particular LocalRegularity is
not an implicit argument or dependency of this definition; the source's A1
assumptions have been listed explicitly rather than presumed encoded.

## Source against note and note against Lean

The circle map γ(θ) = x + r(cos θ,sin θ) has Euclidean speed r when r > 0;
its outward normal is e(θ). Pulling arclength back therefore gives exactly
m(γ(θ)) max(-(v(γ(θ))-v(x))·e(θ),0) r dθ. Lean uses this sign, subtracts
v(x), and includes exactly one factor r. The endpoints 0 and 2π duplicate
one circle point only, which has zero arclength measure. The explicit dot
product is Euclidean despite the product space's sup norm.

The note extends the formula to continuous functions, and even totalizes it
on arbitrary functions. To verify the meaningful extension independently:
continuous m and v yield a continuous angular integrand on [0,2π], hence an
integrable one. The above change of variables needs no derivatives of v,
no Hölder exponent and no density Lipschitz bound. Only the values on the
circle and v(x) enter, so extensions outside Ω do not affect the paper's
quantity when the closed ball lies in Ω. This concrete extension supports
the same local influx construction and is within plan.md section 14.
The source's m ≥ 0 makes the value a nonnegative influx. The note's formula
also permits signed m; in that case it is a signed weighted inward flux,
not a nonnegative physical mass. It does not assert nonnegativity for signed
m. This extension does not change any source value or assume the later
small-radius asymptotics without A1.

## Definition checks

- Body: PASS; exact parametrized inward relative flux.
- Carrier/type: PASS; real scalar integral with the continuous positive-radius
  geometric domain distinguished from the total raw function type.
- Representatives: PASS on the source carrier of continuous functions.
  There is no quotient or arbitrary representative. Continuous functions
  agreeing almost everywhere on an open neighborhood agree at the center
  and circle. For arbitrary measurable representatives, ambient almost-
  everywhere equality alone would not preserve circle values; neither the
  source nor the note claims this is a functional on arbitrary Lp classes.
- Characterization: PASS; the arclength calculation identifies the intended
  boundary integral, not merely a quantity satisfying some of its properties.
- Arbitrary choice/junk: PASS as disclosed. No Classical.choose or fderiv.
  Nonintegrable angular functions give zero by convention; no theorem of
  finiteness for arbitrary inputs is hidden here. For r = 0 the formula is
  zero. For r = -1, x = 0, m = 1, v(y) = y, its value is -2π, exactly the
  note's warning, and not an influx through a positive-radius circle.

Nonvacuity checks: constant velocities give zero relative influx, whereas
m = 1 and v(y) = -y give 2πr² for r > 0, a nonzero inward flux. All dependence
is explicit in m, v, x and r; there are no constants or existential witnesses.
The language and types are readable and concrete. No test-support, scalar
duality, vector-target completeness or L¹ weak compactness claim appears.

The bibliography entry `ashrafyanQuantifyingMinimizingCollision2026` in
`bibliography/mfgv10_nn.bib` matches the title and authors of the local source;
`paper_registry/AshrafyanGomes2026.toml` selects this later author version.
No other auditor's comparison was read. No challenge is assigned to this audit.
`mfg.py coherence` completed with 1142 notes and 0 problems. Its only diagnostic
was the project-wide notice of 446 upstream declarations without notes; there
was no mechanical warning for this declaration, including no argument-free
Prop warning. The inspected definition closure contains no hidden fixed claim.
