# Fidelity comparison: Eikonal-Potential-Maximal-Solution-Formula

Source reconstruction (written before opening the note, its Lean or its challenge).
The cited source is Tran, Hamilton--Jacobi Equations: Theory and Applications
(2021), bibliography key `tranHamiltonJacobiEquationsTheory2021`. The source
LaTeX is `literature/books/Tran2021/chapter2-HJ.tex`; Euclidean space is R^n,
with its Euclidean norm, and viscosity tests use continuously differentiable
touching functions. BUC means bounded and uniformly continuous.
The corollary at chapter2-HJ.tex:1812-1840 assumes V in BUC(R^n), V>=0,
and claims a representation of the maximal solution of |Du|=V, u(0)=0.
Its displayed integrand is |gamma'|^2/4+V(gamma), but its proof explicitly
squares the equation and obtains L=|v|^2/4+V(x)^2. This is a source
misprint: for V=4 and x=1 the displayed formula gives 2 while the PDE
solution is 4. The mathematically consistent integrand has V squared.
Quantifiers are every endpoint x, every positive duration and every AC path
with endpoints 0,x, followed by the infimum; V may vanish.

Verdict: PASS — The corrected squared-potential formula is justified by the source proof and its recorded misprint.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite-dimensional real Euclidean space; n=0 is checked separately below. |
| V : ℝⁿ → ℝ | source | Given potential. |
| hV_bdd: ∃ C, ∀ z, abs(V(z))≤C | source | Global boundedness. |
| hV_uc: UniformContinuous V | source | Uniform continuity. |
| hV_nonneg: ∀ z, 0≤V(z) | source | Nonnegative; no strict positivity is added. |
| x : ℝⁿ | source | Arbitrary endpoint. |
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

Source against note and Lean. Corollary 2.48 is corrected in both the note
and `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:54`.
The correction is already finding TRAN-COR-2-48-SQUARE and misprint row 7
in `paper_registry/Tran2021.toml` and `paper_registry/misprints/Tran2021.md`.
The source proof explicitly gives V²; this is not a silently changed PDE.
The declaration is an open challenge target, not an implemented proof.

Independent check. For nonnegative V, ‖p‖≤V(z) iff ‖p‖²≤V(z)².
Thus the global subsolution families for ‖p‖−V and ‖p‖²−V² at level 0
are identical. The latter Hamiltonian is convex, uniformly superlinear and
BUC on momentum strips, with conjugate ‖v‖²/4+V(z)². Zero is a global
subsolution. Theorem 2.47's proof then gives the asserted GLB, including
at 0. All candidates have Lipschitz bound sup V, giving a finite envelope.

Vacuity and junk checks. Constant V=c≥0 gives c‖x‖. The literal printed
unsquared formula would give sqrt(c)‖x‖ (c=4, x=1 separates them).
V=0 is allowed: straight paths slowed indefinitely have costs tending to 0.
There is no division by V, so its zeros cause no problem; division by 4 is
safe. AC plus the explicit integrability guard in pathActionSet prevents
non-square-integrable velocities from acquiring a spurious zero cost.
The corrected integrand is nonnegative and straight paths have finite cost.
For n=0 the envelope is zero and costs V(0)²t have infimum zero.
Path witnesses depend on x and the accuracy, not on a nonexistent minimizing
duration. No extra constants are asserted in the conclusion.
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
