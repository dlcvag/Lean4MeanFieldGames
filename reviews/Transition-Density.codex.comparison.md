# Fidelity comparison: Transition-Density

Auditor: codex. Date: 2026-12-19. No challenge is assigned.

## Source premises reconstructed before opening the note or Lean

The source is Øksendal, *Stochastic Differential Equations*, sixth edition,
`MR2001996`, checked in `literature/books/foundations/Oksendal2003.pdf`.
Section 2.1, pp. 8–10, assumes a complete probability space
(Ω, F, P); random variables are measurable and Lp identifies a.e. equal
representatives. Time is nonnegative, and values are finite-dimensional real
vectors. These are source conventions, not hypotheses inferred from Lean.

Section 2.2, p. 12: for arbitrary x,y in R^n and strictly positive t,
p(t,x,y)=(2πt)^(−n/2) exp(−|x−y|²/(2t)), where |.| is the Euclidean norm.
The reference measure is n-dimensional Lebesgue measure. At t=0 the source
specifies the measure δ_x, not a real-valued density. The formula is a
normalized positive Gaussian density for every t>0, not just an expression
consistent with a Gaussian on a subset of its domain.

## Verdict and comparison

Verdict: PASS

`lean/AnalysisBase/Spec/Stochastic/TransitionDensity.lean:30` is exactly the
source's positive-time Gaussian formula. The exponent is a real exponent
`-(n : ℝ) / 2`, not truncated natural-number division; the squared norm is
Euclidean, and the denominator is 2t, not the PDE convention 4t.
The note explicitly excludes nonpositive times from its probabilistic meaning.
The Dirac convention at time zero is a measure and is correctly distinguished
from a value of this real-valued density. The source citation is verified at
printed p. 12, including a visual check of the formula.

| Binder or hypothesis | Classification | Meaning and check |
|---|---|---|
| `n : ℕ` | source | Finite spatial dimension. |
| `t : ℝ` | source | Elapsed time; the source meaning and the note's interpretation require t>0. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Initial point. |
| `y : EuclideanSpace ℝ (Fin n)` | source | Density variable for Lebesgue measure. |
| `t > 0`, semantic domain stated in the note, not a Lean argument | source | Explicit domain of the Gaussian interpretation; no positivity theorem is claimed outside it. |
| Built-in Euclidean inner product, norm and real-power operations | typing | Canonical instances; no extra target-space assumption or user-selected norm. |

## Separate definition checks

- **Body: PASS.** It is (2πt)^(−n/2) exp(−‖x−y‖²/(2t)).
- **Carrier/type: PASS.** Real values and finite Euclidean inputs match the
  formula. The total real-time domain is explicitly documented as totalization.
- **Representatives: PASS.** Inputs are points, not equivalence classes;
  there is no representative dependence.
- **Characterization: PASS.** At t>0 the formula factors into the n scalar
  N(x_i,t) densities. The product Gaussian integral is one and its increment
  covariance is tI. This identifies the transition law, rather than merely
  satisfying an unrelated identity.
- **Arbitrary choice/junk: PASS.** There is no `Classical.choose`. Division and
  real power are totalized, but both bases/denominators are positive on the
  intended domain. At t=0 and n>0 the formula is zero, not a Dirac density;
  the note expressly disclaims that interpretation. Negative times are also
  expressly junk. No claim about those values is used to establish a law.

The n=0 case is the empty Gaussian product: the unique point has density one
with respect to zero-dimensional Lebesgue measure. At n=1, t=1, x=y=0 the
value is 1/sqrt(2π), so this is not a vacuous or identically zero definition.
The p(t,x,y)=Φ(x−y,t/2) normalization check in the note is correct for t>0.
All parameters are explicit; no auxiliary constant can depend on hidden data.
This is a definition, not a weak theorem target. Compact supports, duality,
weak compactness and missing Banach-space structure are not implicated.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific
warnings and no zero-argument Prop warnings for these declarations. Its two
failures were the unrelated stale built book and status editions. It also
reported the global advisory that 430 upstream declarations have no note;
that advisory did not identify a defect in these audited definitions.
No fixed unproved Prop premise was found in the inspected definition bodies.

This is a fidelity audit of the listed definitions, constructors and projections,
not a kernel replay or a certification of the proof-status claims in linked
Behaviour sections. No build was run. Source premises were written above before
opening this note or its Lean; no other system's comparison or audit fixture was
read. `docs/SPEC_CHANGES.md` records the additions but explicitly says it records
no approval, so it was not treated as an owner's approval of a generalization.
The form was checked with `mfg.py audit-form`.
