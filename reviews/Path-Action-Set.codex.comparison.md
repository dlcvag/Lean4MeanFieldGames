# Fidelity comparison: Path-Action-Set

Source reconstruction (written before opening the note, its Lean or its challenge).
The cited source is Tran, Hamilton--Jacobi Equations: Theory and Applications
(2021), bibliography key `tranHamiltonJacobiEquationsTheory2021`. The source
LaTeX is `literature/books/Tran2021/chapter2-HJ.tex`; Euclidean space is R^n,
with its Euclidean norm, and viscosity tests use continuously differentiable
touching functions. BUC means bounded and uniformly continuous.
Section 2.7 assumes H is BUC on every bounded momentum strip, convex in
momentum, and uniformly coercive. The critical level is the infimum of the
levels admitting Lipschitz subsolutions. For each level mu at or above that
critical level, the maximal function is the pointwise supremum of admissible
subsolutions. These are mathematical suprema, not arbitrary real defaults.
For the action formula the source strengthens coercivity to uniform
superlinearity H(x,p)/|p| -> infinity. L is the Legendre transform
sup_p(p dot v - H(x,p)). The infimum ranges over all t>0 and absolutely
continuous curves on [0,t], with the specified endpoints, of
integral_0^t (L(gamma,gamma')+mu). Infinite positive actions do not lower the
infimum. The result is an equality for each endpoint, including the origin
in the point-source theorem. No minimizing curve or common optimal duration
is asserted. See chapter2-HJ.tex:1709-1730.
Section 2.7.4 takes a closed set K and imposes u<=0 on K and H(x,Du)<=mu
only off K. Its critical level uses globally Lipschitz admissible functions;
the maximal envelope uses C(R^n) intersect C^{0,1}(R^n\K). For every
mu>=mu_*(K), the envelope is Lipschitz off K and solves the PDE there, with
the inequality on K. The action formula is asserted for x outside K, with
paths starting at any point of K and otherwise unrestricted. The source's
printed statement does not explicitly exclude empty K or properness failures;
these must be checked rather than treating a real infimum as extended real.
See chapter2-HJ.tex:1911-1981.
The cost set records action values of admissible curves, not a chosen
minimizer. Its carrier must account honestly for divergent actions. AC
curves have an integrable velocity with the fundamental theorem of calculus.

Verdict: PASS — It is precisely the finite-action subset needed by the source formulas, with an explicit integrability guard.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite-dimensional Euclidean setting, including the harmless singleton n=0 case where applicable. |
| K : Set ℝⁿ | source | Starting/constraint set. |
| x : ℝⁿ | source | Endpoint or evaluation point. |
| L : ℝⁿ → ℝⁿ → ℝ | source | Real Lagrangian. |
| μ : ℝ | source | Additive level in the running cost. |
| A : ℝ | typing | Candidate finite action value. |
| t : ℝ | source | Duration; existential in the action set, a membership variable in the time set. |
| 0 < t | source | Positive duration. |
| γ : ℝ → ℝⁿ | typing | A representative extending the interval curve to the whole line. |
| AbsolutelyContinuousOnInterval γ 0 t | source | Absolute continuity on the closed interval. |
| γ(0) ∈ K | source | Starting condition. |
| γ(t)=x | source | Ending condition. |
| IntervalIntegrable (L(γ,deriv γ)) volume 0 t | typing | Genuine finite real cost; explained representation choice. |
| A = integral_0^t (L(γ,deriv γ)+μ) | source | Integral with the correct sign and level inside it. |

Source against note against Lean. The finite actions in Theorems 2.47,
2.53 and corrected Corollary 2.48 are defined at
`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:44`.
There is no challenge. The note explicitly discloses the finite-action
restriction rather than pretending to represent infinite actions in ℝ.

Definition body: PASS. It quantifies over every positive duration and AC
curve, enforces its endpoints, requires integrability of the L term, and
records precisely the integral of L+μ. On a finite interval integrability
of L is equivalent to integrability of L+μ. The source uses the same
orientation from K to x, with +μ rather than −μ.

Carrier/type: PASS as the stated finite-action set. It is not the full
extended-real cost set. Under the hypotheses of the representation theorems
L is continuous and bounded below (L≥−H(x,0), uniformly bounded below, or
the nonnegative explicit squared-potential integrand). A nonintegrable
composition then has extended cost +infinity. Removing it does not alter
the finite infimum because finite-cost straight paths exist. For arbitrary
nonmeasurable or unbounded-below L this equivalence is not asserted by the
definition or proved by the audit; the guarded real set still has a precise
meaning. It does not apply a fallback integral to such curves.

Representative independence: PASS. Restriction and constant extension give
the same admissible interval curves. Agreement on [0,t] gives identical
interior derivatives wherever they exist; by AC the exceptional set is null.
Finite-dimensional AC representatives agreeing a.e. agree everywhere by
continuity. Both integrability and the action are invariant under the
resulting null change of the velocity. No endpoints are taken from an
arbitrary Lp representative.

Characterization: PASS. For each finite-cost source curve its extension is
an existential witness of membership, and conversely each member restricts
to such a curve. This is a full set characterization, not existence of one
convenient curve. Empty K correctly gives an empty set. For L=‖v‖²/4,
μ=1, K={0}, x=1 in one dimension, the straight path of duration 1/2 has
action 1, the GLB; this shows that positivity of the infimum is preserved.

Arbitrary choice/junk values: PASS. There is no `Classical.choose`, selected
minimizer, or totalized infimum in the body. Non-square-integrable velocities
are a genuine danger: γ(s)=s^(1/3) on [0,1] is AC but has infinite quadratic
action. It is excluded by IntervalIntegrable instead of contributing Lean's
zero integral. `deriv`'s null exceptional values are harmless here.

Readability and traps. This is a concrete Euclidean integral over time;
AC and explicit integrability supply exactly the regularity needed.
No compact-support/relative-domain, duality or weak L1 compactness premise
is being used. No hidden project structure fields occur in the definition.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
No argument-free `Prop` warning was printed for this declaration or its closure;
the only notice was 346 upstream declarations without notes across the project.
This audit checks statements and definitions, not a new build. The final
comparison form is checked with `mfg.py audit-form`.
