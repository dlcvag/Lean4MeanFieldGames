# Fidelity comparison: AG-Dual-Field

## Source premises, recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
the authors' version identified by `paper_registry/AshrafyanGomes2026.toml`.
The worktree has no literature directory; the source was read from the main
checkout's literature directory. Section 2 (lines 361–405) fixes a bounded,
simply connected planar Lipschitz domain, Lebesgue measure, Sobolev spaces
modulo almost-everywhere equality, and zero trace for W^{1,1}_0.
A2 (lines 611–631) fixes an integrable boundary flux of integral zero and a
boundary primitive with its additive constant fixed. A3 (lines 726–740)
fixes a W^{1,1} lifting psi_b of that trace with distributional TD2 psi_b in L1.
TD2 psi = (2 psi_xy, psi_xx - psi_yy), with Euclidean norm (lines 702–717).

Section 5, lines 1800–1817, defines V_0 as all h in W^{1,1}_0 with TD2 h in L1. A dual field Z is in L-infinity(Omega;R2), has Euclidean norm at most one almost everywhere, and annihilates TD2 h for every h in V_0. The quantifier is over all such variations, not only smooth ones. No existence, maximization, or saturation condition belongs to this definition.

The premises above were written before opening the audited notes, their Lean,
or their challenge. Comparison and verdict follow after that inspection.

## Comparison

Lean: `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:371`.
The note and Lean impose a.e. strong measurability on both scalar
coordinates, the Euclidean unit-ball inequality almost everywhere, and
annihilation of every integrable density of every admissible zero-trace
variation. These match the source's definition of Z. No saturation,
maximization, smoothness, or boundary condition on Z has been added.

For real finite-dimensional fields, a.e. strong measurability and the
squared-norm bound are exactly membership in the unit ball of L-infinity.
On an open domain a locally integrable density is determined a.e. by its
action on smooth compactly supported tests. Thus testing every density is
equivalent to testing the unique L1 equivalence class, rather than a hidden
restriction. This proof uses only openness, so the extension to other open
planar sets used by the duality targets is valid under plan.md section 14.
The note correctly warns that arbitrary nonopen sets need not have this
uniqueness property.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Set (ℝ × ℝ)`: the source domain; open for the intended interpretation | standing |
| Field component `Z₁` | source |
| Field component `Z₂` | source |
| `AEStronglyMeasurable Z₁ (volume.restrict Ω)` | source |
| `AEStronglyMeasurable Z₂ (volume.restrict Ω)` | source |
| Almost-everywhere point `p` and inequality `Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1` | source |
| Every variation `h` | source |
| `h ∈ admissibleVariations Ω` | source |
| Every first density component `g₁` | source |
| Every second density component `g₂` | source |
| `HasTD2Density Ω h g₁ g₂` | source |
| The annihilation identity for the density integral | source |
| `admissibleVariations`: `MemW110 Ω h` | source |
| `admissibleVariations`: existential first TD2 density | source |
| `admissibleVariations`: existential second TD2 density | source |
| `admissibleVariations`: `HasTD2Density` for those witnesses | source |
| Interpretation of `MemW110` as closure of smooth compactly supported functions, equal to zero trace on Lipschitz domains | ruled (plan.md section 7; owner decision of 29 November 2026 recorded in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110`: scalar function `u` | source |
| `MemW110`: integrability of `u` | source |
| `MemW110`: existential first gradient `g₁` | source |
| `MemW110`: existential second gradient `g₂` | source |
| `MemW110`: integrability of `g₁` | source |
| `MemW110`: integrability of `g₂` | source |
| `MemW110`: approximating sequence `φ : ℕ → ℝ × ℝ → ℝ` | source |
| `MemW110`: every index n has `IsTestFn Ω (φ n)` | source |
| `MemW110`: convergence of function and two derivative distances to zero | source |
| `HasTD2Density`: scalar function argument | source |
| `HasTD2Density`: first density component `g₁` | source |
| `HasTD2Density`: second density component `g₂` | source |
| `HasTD2Density`: integrability of `g₁` | source |
| `HasTD2Density`: integrability of `g₂` | source |
| `HasTD2Density`: first test component `Φ₁` | source |
| `HasTD2Density`: second test component `Φ₂` | source |
| `HasTD2Density`: `IsTestFn Ω Φ₁` | source |
| `HasTD2Density`: `IsTestFn Ω Φ₂` | source |
| `HasTD2Density`: equality of the distributional action and density integral | source |
| `IsTestFn`: scalar test argument `φ` | source |
| `IsTestFn`: smoothness `ContDiff ℝ ∞ φ` | source |
| `IsTestFn`: compact support `HasCompactSupport φ` | source |
| `IsTestFn`: interior support `tsupport φ ⊆ Ω` | source |
| Integration/evaluation variable `p : ℝ × ℝ` | typing |
| `dx`/`dy`: function argument, point argument, and the two coordinate directions | typing |

## Separate definition verdicts

- Body: PASS. Measurability, essential unit bound, and annihilation are
  exactly the three conditions required; quantification includes all of V0.
- Carrier/type: PASS. Ordinary scalar representatives of an R2-valued
  L-infinity field suffice. The Euclidean ball is written explicitly,
  avoiding the sup norm on the product type.
- Independence of representatives: PASS. All conditions are a.e. or
  integral conditions on Ω; density uniqueness on open sets eliminates
  dependence on a selected density. Values outside Ω are irrelevant.
- Characterization: PASS. Source dual fields supply the three clauses;
  the three clauses yield an essentially bounded measurable field and its
  annihilation of all source variations. The closure definition of W110
  gives the paper's trace-zero class on its Lipschitz domain. Passing to
  the limit in the weak derivative identities for the approximating
  smooth sequence verifies that W110 members really belong to W11.
- Arbitrary choice/junk values: PASS. There is no selected density and no
  `Classical.choose`. Each coordinate has absolute value at most one a.e.;
  hence the products with the two integrable density components are
  integrable and their sum is integrable. No zero fallback certifies a
  nonintegrable annihilation integral.

Vacuity: Z₁ = Z₂ = 0 is a dual field, and h = 0 is an admissible variation
with zero density and zero approximants. Nonzero smooth compactly supported
variations also belong to V0. Thus neither the field class nor the tested
variation class is vacuous. `IsTestFn` requires actual support inside Ω;
`fderiv` is applied only to smooth tests/approximants. The definition does
not assert (L-infinity)* = L1 and does not use weak compactness of L1
bounded sets. Its finite-dimensional value type has all necessary
measurability and completeness properties. This is the full source dual
class, not a weak substitute involving only smooth variations or a single
chosen density. Every hypothesis has a direct standard mathematical reading.

Verdict: PASS
The definition and note characterize precisely the source's dual fields
on the stated domain, with integrability and representative independence
accounted for.

## Mechanical checks and scope of this audit

`mfg.py coherence` completed with exit code 0: 1168 notes, 0 problems.
The export was current. Its closure check, `coherence.disguised_theorems`,
reported no warning for this note, including no argument-free Prop
assumed as a theorem. Generated proof constants are theorems, not hidden
assumptions. No compilation, audit record, or git write was performed.
The source SHA-256 matches the registry and the bibliography key identifies
the named paper. No other system's comparison or seeded-test fixture was read.

Form validation: `mfg.py audit-form` passed for all five requested comparisons.
