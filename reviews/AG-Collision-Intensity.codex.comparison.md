# Fidelity comparison

## Source reconstruction (written before reading the note or Lean)

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`. Notation, lines 362–415: the default domain is a bounded simply connected open subset of R² with Lipschitz boundary; volume means planar Lebesgue measure. Vectors have Euclidean norm and symmetric matrices have Frobenius norm. Sobolev and L¹ functions are understood up to almost-everywhere equality.

Lines 641–709: in the dense regime m=1, v=D⊥ψ, for ψ smooth of order two up to the boundary, the local intensity is |(2ψxy, ψxx−ψyy)|/π and J is its volume integral. Lines 730–757 extend the unrelaxed energy to W¹,¹ functions with L¹ distributional TD² density; lines 1139–1167 give a distinct measure-valued relaxed energy. The source permits infinite total energy (lines 499–505). Pointwise classical derivatives must not be used as distributional derivatives at nonsmooth inputs.

The source citation `ashrafyanQuantifyingMinimizingCollision2026` was checked
against `bibliography/mfgv10_nn.bib:16356`, the registered revised TeX, and the
matching SHA256 in `paper_registry/AshrafyanGomes2026.toml`. No other auditor's
comparison was read. These are definitions with no attached challenge.


## Binders and hypotheses

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `intensity`: `ψ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `intensity`: `p : ℝ × ℝ` | source | Point at which intensity is evaluated. |
| `denseEnergy`: `Ω : Set (ℝ × ℝ)` | standing | Planar domain of integration. |
| `denseEnergy`: `ψ : ℝ × ℝ → ℝ` | source | As reconstructed above. |
| `denseEnergy`: integration point `p` | typing | Bound variable under restricted volume. |
| `TD2`: scalar function `ψ` | typing | Same stream function passed to the derivative helper. |
| `TD2`: evaluation point `p` | typing | Same point as intensity. |
| `euclNorm`: vector `v : ℝ × ℝ` | typing | Euclidean norm √(v₁²+v₂²), not product sup norm. |
| Derivative helper `f : ℝ × ℝ → ℝ` | typing | Scalar argument of dx or dy. |
| Derivative helper point `p : ℝ × ℝ` | typing | fderiv evaluated on fixed coordinate vectors. |
| Note condition ψ twice differentiable | ruled (plan.md section 14) | Sufficient for the pointwise algebra; proof below. |
| Note condition intensity integrable on Ω | source | Necessary for the real-valued energy to represent the source integral; explicit in Statement. |
| Dense regime m=1 and v=D⊥ψ | standing | Source specialization; the definition is not the general-density collision intensity. |

## Source against note; note against Lean

`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:93` multiplies the explicitly Euclidean norm of
TD²ψ=(2∂x∂yψ, ∂x²ψ−∂y²ψ) by π⁻¹. At line 96, `denseEnergy` integrates this
intensity over Ω. Both named declarations were inspected; the note's generated
block displays only the first, but its handwritten Statement describes both.
The source's angular integral for the traceless symmetric gradient equals
√(4ψxy²+(ψxx−ψyy)²), so the factor π⁻¹ and the mixed-derivative factor 2 agree.

The note's twice-differentiable setting is a valid pointwise extension under
`plan.md` section 14. Twice Fréchet differentiability gives a symmetric second
bilinear derivative, hence equality of mixed partials. The displayed symmetric
velocity matrix and its two eigenvalues ±√(ψxy²+(ψxx−ψyy)²/4) then give the same
algebraic intensity. No Hölder or continuous-second-derivative estimate is needed
for that pointwise formula. For the total energy, the note separately requires
integrability, and bounded Ω with C² regularity up to its closure is sufficient.

The Statement and Fidelity explicitly distinguish this real, classical energy
from the distributional-density and relaxed-measure energies. They do not assert
that real `denseEnergy` represents an infinite source energy. Thus this is a
clearly identified finite-energy classical formula, not a weakening disguised as
the full variational theory; the source's minimization results are not claimed here.

## Definition verdicts and traps

- Body: PASS for both definitions. Correct normalization, derivatives, Euclidean
  norm and restricted-volume integral.
- Carrier/type: PASS on the stated semantic domains. The real return type of
  denseEnergy is expressly limited to finite integrable intensity for its energy meaning.
- Representatives: PASS in the classical setting. On an open domain two continuous
  representatives agreeing a.e. agree everywhere, so their derivatives and intensity
  agree. Arbitrary nonsmooth representatives cannot be substituted into this
  classical formula as though it were the relaxed functional; the note warns of this.
- Characterization: PASS. It is exactly the dense classical formula, with the
  bridge to an L¹ distributional density valid for C² functions by two integrations
  by parts. The note correctly says that bridge is not stated in Lean.
- Arbitrary choice: PASS. No selected density or `Classical.choose`. π≠0. The
  derivative and integral fallbacks are explicitly described outside the stated domain.

The note's nonintegrable example is valid. For f(x)=x⁵sin(x⁻²) on x>0, extended
by zero on x≤0, f is twice differentiable, including f''(0)=0, and for x>0,
f''(x)=20x³sin(x⁻²)−14x cos(x⁻²)−4x⁻¹sin(x⁻²).
Its absolute value is not integrable near zero: the leading oscillatory term
has integral comparable to ∫₁^∞ |sin t|/t dt, while the other terms are integrable.
Thus ψ(x,y)=f(x) on (0,1)² gives physical energy +∞ but Lean denseEnergy=0.
This is outside the explicit integrability condition, not a counterexample to the
revised Statement. Likewise nonsmooth ψ=|x| can have a zero totalized pointwise
TD² while its distributional derivative has singular mass; the note excludes that
interpretation. Nonvacuity: ψ=0 gives zero, while ψ=xy on a unit square gives
constant intensity 2/π and energy 2/π. No norm or infinite-energy endpoint is hidden.

Verdict: PASS
The note accurately identifies both the meaningful classical domains and the
fallback behavior, without claiming the full relaxed energy is this real integral.

## Mechanical checks and scope

`mfg.py coherence` ran against a current export: 1116 notes, zero problems. It
printed no warning for this note or its declarations. The five open-task warnings
concern FGU/GPSM theorems; the aggregate 446 upstream declarations without notes
does not introduce an assumption here. No project definition in the inspected
closure is an argument-free `Prop`, and there is no hidden structure field.
No theorem constant or existential witness with an uncontrolled dependence occurs.
No assertion of L-infinity duality, weak L¹ sequential compactness, or a general
vector-valued functional-analytic theorem is made by these definitions.

Form verification: `mfg.py audit-form` (all eleven requested comparisons).
