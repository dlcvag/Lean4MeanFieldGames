# Fidelity comparison: Maximal-Subsolution-Action-Formula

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

Verdict: PASS — The finite-action GLB faithfully expresses Theorem 2.47 without junk infima.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite-dimensional real Euclidean space; n=0 is checked separately below. |
| H : ℝⁿ → ℝⁿ → ℝ | source | Given Hamiltonian. |
| hH_bdd: ∀ R>0, ∃ M, ∀ z,q with ‖q‖<R, abs(H(z,q))≤M | source | Bounded on each momentum strip; M may depend on R. |
| hH_uc: ∀ R>0, UniformContinuousOn H (univ×ball 0 R) | source | Uniform continuity on each strip. |
| hH_conv: ∀ z, ConvexOn ℝ univ (H z) | source | Convex in momentum. |
| hH_sup: ∀ k, ∃ R, ∀ z,q, R≤‖q‖ → k‖q‖≤H(z,q) | source | Uniform superlinearity; R depends on k, not z or q. |
| μ : ℝ | source | Level. |
| x : ℝⁿ | source | Endpoint. |
| hμ: criticalSubsolutionLevel H ≤ μ | source | Includes the critical endpoint. |
| Critical-level variable λ and its subsolution witness | source | Infimum of all levels with a global Lipschitz subsolution. |
| Envelope witness v | source | All globally Lipschitz global viscosity subsolutions, via source Corollary 2.41. |
| Lipschitz witness c : NNReal | typing | A nonnegative Lipschitz constant for v; no common constant is assumed. |
| LipschitzWith c v | source | Global Lipschitz regularity. |
| IsStaticViscositySubsolution univ (H−μ) v | source | The source global PDE inequality; continuity follows from Lipschitz regularity. |
| Static subsolution: z ∈ Ω | source | Every point of the open PDE domain. |
| Static subsolution: p ∈ D⁺_Ω v(z) | source | Every supergradient; H(z,p) ≤ μ. |
| D⁺ definition: η > 0 | typing | Every positive error tolerance in the first-order upper expansion. |
| D⁺ definition: nearby z′ ∈ Ω | typing | Eventually v(z′) ≤ v(z)+p·(z′−z)+η‖z′−z‖; no derivative of v is substituted. |
| Action value A : ℝ | typing | The real-valued finite-action set. |
| Duration t : ℝ | source | Existential, may vary with A and the endpoint. |
| 0 < t | source | Positive free time. |
| Curve γ : ℝ → ℝⁿ | typing | An extension of a curve on [0,t]; exterior values do not matter. |
| AbsolutelyContinuousOnInterval γ 0 t | source | Actual absolute continuity, not just existence of an integrable a.e. derivative. |
| γ(0) ∈ K | source | Starts at the target set (K={0} in the point formula). |
| γ(t)=x | source | Ends at the requested endpoint. |
| IntervalIntegrable (L(γ,deriv γ)) volume 0 t | typing | Records finite actions in a real carrier; omitted +infinity costs cannot lower these infima. |
| A = integral (L(γ,deriv γ)+μ) | source | Exact action, with the additive level inside the integral. |

Source against note and Lean. Theorem 2.47 is exactly the target at
`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:37`.
It is not yet a production theorem. The note uses the global characterization
of the pointed envelope from Corollary 2.41; the zero-dimensional case can
also be checked directly without that corollary.

Independent proof sketch and endpoint check. Uniform coercivity and strip
boundedness make the admissible-level set nonempty and bounded below. At
its infimum, normalize approximating global subsolutions at 0; the common
gradient bound and local Arzelà--Ascoli give a subsolution at the critical
level. This normalization is valid for the point-source/global family, unlike
an arbitrary constraint u≤0 on an unbounded K. At any μ≥μ_* the normalized
envelope is finite. Fenchel inequality applied to mollified subsolutions
bounds it by every finite action. Conversely the free-time value satisfies
the local dynamic programming inequality and its viscosity subsolution test;
short segments give a global Lipschitz bound, and short loops plus the lower
bound give value 0 at the origin. Thus it is an admissible candidate.

Legendre and integral checks. `lagrangianOfHamiltonian` at
`lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31` uses the
extended-real conjugate from `lean/AnalysisBase/Spec/Convex/Basic.lean:35`
then `toReal`. Here superlinearity bounds p·v−H(z,p) above and the p=0
value bounds it below, so the conjugate is finite. The real conversion is
not a fallback. Uniform H(z,0) bounds give a global lower bound on L;
on AC paths omitted nonintegrable costs can only contribute +infinity.
Straight paths have finite cost: the conjugate is uniformly bounded on
bounded velocities by the strip and superlinearity bounds. Adding μ on a
finite interval preserves integrability. The set of finite costs is nonempty
and bounded below by any normalized subsolution.

Vacuity and dependence. For H=‖p‖², μ≥0, the answer is sqrt(μ)‖x‖; μ=0
requires an infimum as t tends to infinity when x≠0, not an attained minimum.
For n=0, H=c, μ_* = c, L=−c, and inf_{t>0}(μ−c)t=0=m_μ(0).
Radii and strip bounds depend on the Hamiltonian and their stated thresholds;
path witnesses depend on the endpoint and desired accuracy.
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
