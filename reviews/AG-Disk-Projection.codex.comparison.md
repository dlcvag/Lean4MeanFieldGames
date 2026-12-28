# Fidelity comparison: AG-Disk-Projection

Source premises reconstructed before opening the note or Lean: Lines 944–963 define P₀ on W¹,¹(Ω), for a bounded connected planar Lipschitz domain. On the disk Ω = B_R(c), R > 0, lines 849–859 define q₀(z) = (|z-c|²-R²)/2. For each u in W¹,¹(Ω), P₀u is q₀ times (∫Ω u q₀)/(∫Ω q₀²); on other domains P₀u = 0. The disk denominator is strictly positive. This definition does not require zero trace of u; the later coercivity inequality does. Representatives of u must give the same output. The audited disk component should capture this disk formula; no coercivity theorem is being audited.

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, the registry-selected author version.

Lean inspected: `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:189`; auxiliary bodies are in the same file.

Verdict: PASS

The disk formula and the note's explicit totalization agree with Lean and with
the source on its intended inputs. This verdict concerns the disk component,
not the source's coercivity theorem or a definition on all domains.

## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| c : ℝ × ℝ, disk center | source |
| R : ℝ, radius parameter | source |
| u : ℝ × ℝ → ℝ | source |
| p : ℝ × ℝ, evaluation point of the resulting polynomial | typing |
| x, bound variable in each disk integral and disk membership | typing |
| R > 0 (semantic disk domain, not a Lean binder) | source |
| u ∈ W¹,¹(Ω) in the source | source |
| IntegrableOn u (euclDisk c R), the note's sufficient domain | ruled (plan.md section 14, measure theory and Lp estimates; extension proof below) |

There are no project structures, bundled fields, or hidden hypotheses. The
set and generator are explicit scalar polynomials.

## Source against note and note against Lean

The declaration uses the numerator, denominator and multiplier in exactly the
source order. `euclDisk` uses squared coordinate distances, avoiding the sup
norm on ℝ × ℝ. `diskGenerator` includes the required factor 1/2. For R > 0,
polar integration gives

    ∫B_R(c) q₀² = (2π/4) ∫₀ᴿ (s²-R²)² s ds = π R⁶/12 > 0.

The source works on W¹,¹, which embeds into L² on a planar Lipschitz disk.
The note correctly distinguishes the L² orthogonal projection from its L¹
extension. Here is an independent check of that extension, allowed by the
measure-theoretic setting of plan.md section 14: |q₀| ≤ R²/2 on the disk,
so |∫u q₀| ≤ (R²/2)‖u‖L¹. Division by the fixed positive denominator gives
a bounded linear coefficient functional; multiplying by the fixed integrable
q₀ gives a bounded linear map L¹ → span{q₀}. Substitution u = a q₀ returns
a q₀, so this really is a projection. Its use is the normalization already
identified in the note. This does not claim L¹ is a Hilbert space. The example
|z-c|⁻³ᐟ² is in L¹ but not L², as the radial powers s⁻¹ᐟ² and s⁻² show.

The source's off-disk branch is not implemented by this declaration: the name,
note and scope explicitly limit it to disks. The CONVENTIONS reading of
Section 4.3 agrees. The docstring's sentence about off-disk values describes
the source convention, not an extra branch in this function.

## Definition checks

- Body: PASS; exact disk formula, including the denominator and generator.
- Carrier/type: PASS; real-valued polynomial representative, total on raw
  functions, with the positive-radius integrable carrier clearly stated.
- Representatives: PASS; almost-everywhere equal inputs on the disk give
  equal numerators and exactly the same output polynomial. No choice of
  Sobolev representative matters.
- Characterization: PASS; the positive denominator and identity on span{q₀}
  establish the intended projection, not just a consistent formula.
- Arbitrary choice/junk: PASS as disclosed totalization. No Classical.choose.
  For nonintegrable u q₀ the numerator is zero; at R = 0 the disk is empty
  and Lean division gives zero. For R < 0 the squared-radius definition
  gives the same disk and generator as |R|; it is not a negative-radius
  metric ball. No geometric assertion at such radii is made by the note.

The domain is nonvacuous (R = 1, c = 0, u = q₀), and the projection is then
nonzero. No derivative fallback appears. There are no implicit constants or
existential witnesses; all output dependence is explicitly on c, R and u.
The definition is readable and does not stand in for the unproved coercivity
result. No compact-support, L∞ duality, vector-space completeness or L¹ weak
compactness trap occurs.

The bibliography entry `ashrafyanQuantifyingMinimizingCollision2026` in
`bibliography/mfgv10_nn.bib` matches the title and authors of the local source;
`paper_registry/AshrafyanGomes2026.toml` selects this later author version.
No other auditor's comparison was read. No challenge is assigned to this audit.
`mfg.py coherence` completed with 1142 notes and 0 problems. Its only diagnostic
was the project-wide notice of 446 upstream declarations without notes; there
was no mechanical warning for this declaration, including no argument-free
Prop warning. The inspected definition closure contains no hidden fixed claim.
