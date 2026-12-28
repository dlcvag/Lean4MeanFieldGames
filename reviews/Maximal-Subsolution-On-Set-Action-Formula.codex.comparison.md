# Fidelity comparison: Maximal-Subsolution-On-Set-Action-Formula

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

Verdict: PASS — A clearly disclosed restricted repair of Theorem 2.53; nonnegative running cost makes the representation valid.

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
| K : Set ℝⁿ | source | Closed target set. |
| hK : IsClosed K | source | The source assumes closedness. |
| hK_ne : K.Nonempty | ruled (plan.md section 7, restricted statements) | Explicitly disclosed restriction; empty target gives an infinite envelope, not a real value. |
| hx : x ∉ K | source | The set-source formula is asserted only off K. |
| hμ: ∀ z, H(z,0) ≤ μ | ruled (plan.md section 7, restricted statements) | Explicit stronger condition in Statement and Fidelity; source-error finding TRAN-THM-2-53-PATHS records the repair. |
| Constrained witness v : ℝⁿ → ℝ | source | Candidate subsolution. |
| Continuous v | source | Continuity on all of space, including K. |
| LocallyLipschitzOn Kᶜ v | ruled (plan.md section 14, justified envelope generalization below) | Larger class than the source notation; for these nonnegative-cost formulas its supremum is proved below to be the same. |
| IsStaticViscositySubsolution Kᶜ (H−μ) v | source | PDE inequality only outside K. |
| ∀ z ∈ K, v(z) ≤ 0 | source | Boundary inequality, not an equality imposed on every candidate. |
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

Source against note and Lean. The target at
`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:105`
contains exactly the stronger zero-subsolution assumption in the note.
This is a restricted corrected theorem, not coverage of the full printed
Theorem 2.53. The restriction is independently justified and disclosed in
Statement and Fidelity, meeting plan.md section 7's restricted-result rule.
Finding TRAN-THM-2-53-PATHS and misprint row 40 already record the problem.
The named declaration is currently only in the challenge.

Check of the source counterexample. For H(p)=(p−1)², K=[0,2], μ=0,
the implemented envelope at −1 is −1: on the left component any candidate
has derivative 1 and value at 0 at most 0. The piecewise function equal to
z on z<0, 0 on [0,2], and z−2 on z>2 realizes it. L(v)=v+v²/4, and the
straight path from 2 to −1 costs −3+9/(4t), below −1 for large t.
For the literal bounded C^{0,1} source convention that candidate is excluded;
the source already has a separate function-space inconsistency. A counterexample
that avoids it is H(z,p)=p²+2 max(0,1−abs(z)), K=[−1,1], μ=0, x=2.
Zero is a bounded admissible subsolution, while waiting at 0 for T then
travelling to 2 makes the action tend to −infinity. Hence the repair is
needed even with the source's more restrictive candidate class.

Independent proof of the repaired statement. Since the Legendre supremum
contains p=0, L(z,v)+μ≥μ−H(z,0)≥0. The reverse implication follows by
biconjugacy, so the note's stated equivalence is legitimate under convexity
and continuity. Zero is a global subsolution. The cost value is finite by
straight paths, nonnegative, zero on K, and bounded by C dist(x,K), using
uniform bounds on L for bounded velocities. Short connecting segments in
both directions show a global Lipschitz bound. For any candidate v and any
path to x∉K, take its last visit τ to the closed K. Mollification on the
remaining open-domain segment gives v(x)≤integral_τ^t(L+μ); continuity lets
τ be approached, and nonnegativity bounds this by the full action.
Dynamic programming supplies the converse inequality via the value function.
The Legendre transform is finite by superlinearity, and every action in the
real set is explicitly integrable; excluded infinite positive costs do not
alter the finite infimum. No endpoint or supremum default is used.

Vacuity/dependence. H=‖p‖², μ=1, any nonempty closed K gives dist(x,K).
K=univ or n=0 admits no endpoint outside K, as in the source domain.
Paths/durations depend on x, K and approximation accuracy. No minimizing
curve, common time or parameter-independent auxiliary bound is asserted.
Source convention cross-check. `literature/books/Tran2021/appendix-HJ-notions.tex:186-223`
defines C^{0,1} by a finite global Hölder norm, and explicitly distinguishes
it from merely local Lipschitz regularity. The note's explanation of that
notation is therefore not literally faithful. For this particular formula,
however, the envelope is unchanged: the travel value w is nonnegative,
globally Lipschitz, and zero on K; min(w,M), M>0, is a bounded globally
Lipschitz subsolution. To verify the last claim use the a.e. gradient, which
is either Dw or 0, and H(z,0)≤μ, then the convex a.e.-viscosity equivalence.
Thus the supremum over the source's bounded globally Lipschitz class is at
least w. Every member of the larger implemented class is at most w by the
last-exit argument below. This proves equality of the two envelopes here,
even though the standalone definition's asserted class identification fails.
The critical-level nonattainment counterexample in the separate solution
comparison is excluded here by the explicit zero subsolution.

Readability: standard Euclidean control data and explicit hypotheses.
The full GLB is the target, not a weak one-sided lemma. Relative viscosity
tests are on the open Kᶜ and continuity is a separate candidate condition.
No L-infinity duality, compact-support, or L1 weak-compactness trap applies.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
It printed no argument-free `Prop` warning for this statement; its only notice
was the project-wide count of 346 upstream declarations without notes. This is
a statement audit, not a new build or proof check. `mfg.py audit-form` is the
final form check.
