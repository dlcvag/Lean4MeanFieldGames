# Fidelity comparison: Front-Propagation-Minimal-Time

Source reconstruction (written before opening the note, its Lean or its challenge).
The cited source is Tran, Hamilton--Jacobi Equations: Theory and Applications
(2021), bibliography key `tranHamiltonJacobiEquationsTheory2021`. The source
LaTeX is `literature/books/Tran2021/chapter2-HJ.tex`; Euclidean space is R^n,
with its Euclidean norm, and viscosity tests use continuously differentiable
touching functions. BUC means bounded and uniformly continuous.
Section 2.7.3 assumes a is BUC and there exist alpha,beta>0 with
alpha <= a(x) <= beta for every x. The PDE is a(x)|Du|=1 away from the
source, normalized to zero at the source. For every endpoint x, its maximal
solution is the infimum of positive durations t of AC paths starting at the
source, ending at x, with |gamma'| <= a(gamma) almost everywhere.
See chapter2-HJ.tex:1845-1897. Constants alpha,beta are global; durations and
paths may depend on x. Attainment of the infimum is not asserted.

Verdict: PASS — The AC speed-constrained infimum and maximal envelope agree, including x=0.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite-dimensional real Euclidean space; n=0 is checked separately below. |
| a : ℝⁿ → ℝ | source | Given speed. |
| α : ℝ | source | Global positive lower speed bound. |
| β : ℝ | source | Global upper bound. |
| ha_uc | source | Uniform continuity. |
| hα : 0 < α | source | Strict positivity. |
| haα : ∀ z, α ≤ a(z) | source | Uniform lower bound. |
| haβ : ∀ z, a(z) ≤ β | source | Uniform upper bound; β>0 follows by evaluating at 0. |
| x : ℝⁿ | source | Arbitrary endpoint. |
| Envelope witness v | source | All globally Lipschitz global viscosity subsolutions, via source Corollary 2.41. |
| Lipschitz witness c : NNReal | typing | A nonnegative Lipschitz constant for v; no common constant is assumed. |
| LipschitzWith c v | source | Global Lipschitz regularity. |
| IsStaticViscositySubsolution univ (H−μ) v | source | The source global PDE inequality; continuity follows from Lipschitz regularity. |
| Static subsolution: z ∈ Ω | source | Every point of the open PDE domain. |
| Static subsolution: p ∈ D⁺_Ω v(z) | source | Every supergradient; H(z,p) ≤ μ. |
| D⁺ definition: η > 0 | typing | Every positive error tolerance in the first-order upper expansion. |
| D⁺ definition: nearby z′ ∈ Ω | typing | Eventually v(z′) ≤ v(z)+p·(z′−z)+η‖z′−z‖; no derivative of v is substituted. |
| Duration t : ℝ | source | Membership in the attainable-duration set. |
| 0 < t | source | Strictly positive duration. |
| Curve γ : ℝ → ℝⁿ | typing | Extension outside the closed travel interval is irrelevant. |
| AbsolutelyContinuousOnInterval γ 0 t | source | AC paths. |
| γ(0) ∈ K | source | Starting point, specialized to 0 when K={0}. |
| γ(t)=x | source | Endpoint. |
| a.e. s ∈ (0,t): ‖deriv γ s‖ ≤ a(γ s) | source | The speed limit, with the correct direction and position dependence. |

Source against note, and note against Lean. Theorem 2.49 matches
`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:65`.
The named declaration is currently a challenge target, not a production proof.
The note correctly separates the singular extended-real Lagrangian from this
real duration set; it does not use a real-valued Legendre fallback for a|p|.

Independent mathematical check. Zero is a subsolution. Coercivity bounds every
candidate's gradient by 1/α, so m is finite and vanishes at 0. Mollification
and integration along AC curves bound each candidate by every admissible
duration. The minimal time is finite (straight motion at speed α), globally
1/α-Lipschitz, zero at 0, and its dynamic programming inequality implies
a(x)‖Dφ(x)‖≤1 at upper tests. Hence it belongs to the envelope family and
both inequalities hold. For a=1 the answer is ‖x‖. At x=0 constant paths of
arbitrarily small positive duration give infimum 0, without claiming an
attained positive minimum. In dimension zero this is the same singleton
calculation. All path derivatives exist almost everywhere by AC; the null
exceptional set and endpoints do not affect the speed constraint.

Witness dependence. Each curve and duration depends on its endpoint and
accuracy. The statement adds no uniform travel time or minimizing witness.
Definitions and junk values. The envelope is the `sSup` in
`lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean:59,66`.
Its candidate family is nonempty and pointwise bounded above in this setting,
so no empty/unbounded real-supremum default is used. Static tests are the
relative Fréchet tests in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49,73`;
on the open domains here they coincide with ambient tests. Lipschitz candidates
supply continuity, which is deliberately outside the static predicate.
There is no hidden structure field or assumed fixed theorem in this closure.

Readability and known traps. All objects are concrete Euclidean PDEs and AC
curves; no arbitrary Banach target, L-infinity dual identification, weak L1
compactness, or domain-relative compact-support argument is used. The target
is an actual greatest-lower-bound characterization, not merely one inequality
or an equality between totalized infima. No minimizing path is promised.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
It printed no argument-free `Prop` warning for this statement; its only notice
was the project-wide count of 346 upstream declarations without notes. This is
a statement audit, not a new build or proof check. `mfg.py audit-form` is the
final form check.
