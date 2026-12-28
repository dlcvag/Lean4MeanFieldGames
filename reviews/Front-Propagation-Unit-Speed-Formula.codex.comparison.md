# Fidelity comparison: Front-Propagation-Unit-Speed-Formula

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
Remark 2.50 (chapter2-HJ.tex:1901-1907) reparametrizes to paths xi with
|xi'|<=1 a.e., endpoints 0,x, and freely varying positive duration T.
The cost becomes integral_0^T 1/a(xi(s)) ds. It is not restricted to
paths with exactly unit speed. Positivity of a excludes division by zero.

Verdict: PASS — The reciprocal-speed formula has genuine integrals and the correct at-most-unit-speed paths.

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
| Action A : ℝ | typing | Real cost value. |
| Duration T : ℝ | source | Free travel duration. |
| 0 < T | standing | Positive-duration convention; allowing T=0 only adds the already existing infimum 0 at x=0. |
| Curve ξ : ℝ → ℝⁿ | typing | A whole-line representative of the interval path. |
| AbsolutelyContinuousOnInterval ξ 0 T | source | Absolute continuity. |
| ξ(0)=0 | source | Start. |
| ξ(T)=x | source | End. |
| a.e. s ∈ (0,T): ‖deriv ξ s‖ ≤ 1 | source | At most unit speed, not equality. |
| A = integral_0^T 1/a(ξ(s)) | source | Reciprocal-speed cost. |

Source against note and Lean. Remark 2.50 matches
`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:75`.
The informal title says unit speed, but the actual Statement correctly says
at most unit speed. The named theorem is a challenge target only.

Independent check. For a physical admissible path, discard waiting and
parametrize by arc length: its reciprocal-speed cost is
integral ‖γ′‖/a(γ)≤t. Conversely, given ξ, define physical time by
τ(s)=integral_0^s 1/a(ξ(q))dq; since 1/β≤τ′≤1/α this map is bi-Lipschitz.
The resulting path has speed a(ξ)‖ξ′‖≤a(ξ), and duration exactly the displayed
cost. These two constructions prove equality of infima. Zero-length curves
are handled by arbitrarily short constant paths. Thus x=0 and n=0 are
included without a singular arc-length division.

Junk check. a≥α>0 makes reciprocal division genuine; ξ is continuous and
1/a is continuous and bounded, so its composition is integrable on every
finite interval. No integrability premise was silently omitted. AC makes
deriv correct a.e. The family is nonempty, with straight unit-speed paths,
and at a=1 its GLB is ‖x‖. There is no universal T or minimizing-curve
witness; the infimum witnesses may depend on x and approximation tolerance.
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
