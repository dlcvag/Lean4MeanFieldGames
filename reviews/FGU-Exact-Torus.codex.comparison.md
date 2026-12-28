# Fidelity audit of FGU-Exact-Torus

## Premises from the source

Checked `ferreiraSolvingMeanFieldGames2025` in the bibliography against
`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`
(registry SHA-256 matched) and the companion PDF for numbering.
Problem 1.1 and §2.1 fix an arbitrary natural dimension d, periodic space
Tᵈ with Lebesgue dx, real scalar fields and Euclidean momenta. Derivatives
of Sobolev functions are weak derivatives. Measurable fields are considered up to spatial null sets.

Lines 244–254 and 365–367 use arbitrary x ∈ Tᵈ and p ∈ ℝᵈ.
A scalar field has values in ℝ and a gradient has d real coordinates.
For period one the torus is ℝᵈ modulo integer translations, with one
unit cell for integration. Every translate by an integer vector represents
the same point. Norms in (2.2)–(2.10) are Euclidean. No specific cell
boundary convention is needed in the paper.

## Files compared

In `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Exact.lean:31–54`
I checked the definitions in `StationaryMFGExact` against the note and
the matching block in
`examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean`.
The definition blocks agree.

## Binders and fields

The same d parameter occurs in all seven declarations.

| Binder or hypothesis | Classification |
| --- | --- |
| d, the common natural dimension | standing |
| Point coordinate i ∈ Fin d | standing |
| Field input x ∈ ℝᵈ | standing |
| Gradient input x ∈ ℝᵈ | standing |
| Gradient output coordinate i | standing |
| euclNorm vector q | standing |
| sum index i | standing |
| IsPeriodic scalar field f | standing |
| integer shift k | standing |
| base point x | standing |
| coordinate i of the shift | standing |
| UnitCube coordinate i, interval [0,1) | standing |
| cubeMeasure restricted to that cell | standing |

## Comparison

Verdict: PASS

The note makes the choice of cell explicit. Problem 1.1 uses periodic
boundary conditions, and §2.1 calls ℝᵈ Euclidean. Taking coordinatewise
fractional parts gives the unique point of Q in each orbit. Integer
translations preserve volume, so integrating over this section gives
the usual torus measure. This justifies the model even though the paper
does not specify which faces to retain.

- **Body — pass.** `Point`, `Field` and `Gradient` are exactly the coordinate,
  scalar and vector function types. `euclNorm` takes the real square root of
  a sum of squares. `IsPeriodic` translates the argument by the entire
  integer vector. `Set.pi Set.univ` uses `Ico` in every coordinate and
  `cubeMeasure` restricts volume to that product. Each factor has mass one.
- **Carrier — pass.** The Pi type has the maximum norm by default.
  In positive dimension it is bounded by the Euclidean norm, which is at
  most √d times it. This preserves topology and Lᵖ membership. At d = 0
  there is one point, one empty vector, mass one and norm zero.
- **Representatives — pass.** Restriction and periodic extension are inverse
  on periodic functions. For measurable fields only the restriction up to
  null sets matters. Pointwise periodicity itself is a property of the
  actual lift, and is used for smooth tests. An arbitrary null change
  need not preserve pointwise periodicity.
- **Characterization — pass.** Every function on the cell can be lifted by
  fractional part. Conversely integer invariance makes a lift descend.
  A `Gradient` here means a vector field. Its being a derivative is a
  separate condition. No boundary condition is inferred from volume alone.
- **Choice — pass.** The cell and its endpoints are fixed. The radicand
  is nonnegative, so there is no square-root fallback.

Constant fields supply examples. In dimension one, x ↦ x fails the
shift by 1. In dimension two (1,1) has norm √2, detecting accidental
use of the maximum norm. The names and docstrings distinguish geometry
from function regularity. These are precisely the conventions used by
the targets and involve no division, derivative or potentially empty integral.

## Mechanical checks and common traps

`mfg.py coherence` reported no argument-free Prop in this statement’s
closure. It printed no warning for this note. The
out-of-date ledger is a separate repository check.

There is no compact-support or density argument. All vectors are
finite-dimensional. No identification of the dual of L∞ with L¹ or
weak compactness from mere L¹ boundedness is used.
