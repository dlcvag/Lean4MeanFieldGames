# Fidelity comparison: Front-Propagation-Minimal-Time-From-Set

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
Section 2.7.4 takes a closed set K and imposes u<=0 on K and H(x,Du)<=mu
only off K. Its critical level uses globally Lipschitz admissible functions;
the maximal envelope uses C(R^n) intersect C^{0,1}(R^n\K). For every
mu>=mu_*(K), the envelope is Lipschitz off K and solves the PDE there, with
the inequality on K. The action formula is asserted for x outside K, with
paths starting at any point of K and otherwise unrestricted. The source's
printed statement does not explicitly exclude empty K or properness failures;
these must be checked rather than treating a real infimum as extended real.
See chapter2-HJ.tex:1911-1981.

Verdict: PASS — The formula is valid for the disclosed nonempty closed target and the two envelopes agree.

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
| K : Set ℝⁿ | source | Closed target set. |
| hK : IsClosed K | source | The source assumes closedness. |
| hK_ne : K.Nonempty | ruled (plan.md section 7, restricted statements) | Explicitly disclosed restriction; empty target gives an infinite envelope, not a real value. |
| hx : x ∉ K | source | The set-source formula is asserted only off K. |
| Constrained witness v : ℝⁿ → ℝ | source | Candidate subsolution. |
| Continuous v | source | Continuity on all of space, including K. |
| LocallyLipschitzOn Kᶜ v | ruled (plan.md section 14, justified envelope generalization below) | Larger class than the source notation; for these nonnegative-cost formulas its supremum is proved below to be the same. |
| IsStaticViscositySubsolution Kᶜ (H−μ) v | source | PDE inequality only outside K. |
| ∀ z ∈ K, v(z) ≤ 0 | source | Boundary inequality, not an equality imposed on every candidate. |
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

Source against note, and note against Lean. Theorem 2.54 matches
`Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean:121` with
`minimalTimeSet` at `lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:56`.
The note and target have the same positivity, endpoint and closedness assumptions.
It is a stated challenge, not an implemented proof.

Independent check. The travel value is finite by a straight path from any
point of K at speed α. It is globally 1/α-Lipschitz and vanishes on K. For any
path ending off K there is a last visit τ to K, since its preimage is compact;
on (τ,t] integrate the locally Lipschitz subsolution inequality, using
mollification on compact subsets of Kᶜ, then pass to τ by continuity.
This gives v(x)≤t−τ≤t. Conversely the travel value satisfies dynamic
programming and the subsolution test off K, so it belongs to the implemented
class. Zero is a global subsolution, so emptiness of that class is impossible.
For a=1, K={0}, the result is ‖x‖; for general nonempty closed K it is dist(x,K).
K=univ or n=0 gives no admissible x∉K, exactly as the source's stated domain.
No compactness of K is assumed or needed. The statement asserts a GLB, not
existence of a minimizing path. Curves and times may depend on x and K.
The a.e. derivative is genuine, and there is no division or integral fallback.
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

No project structure is hidden in the constrained class: its four conjuncts
are listed in the table, and the viscosity-test binders are expanded there.
The statement is readable and gives both sides of the representation formula.
None of the compact-support, L-infinity-duality, L1 weak-compactness or
vector-target traps occurs here.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
It printed no argument-free `Prop` warning for this statement; its only notice
was the project-wide count of 346 upstream declarations without notes. This is
a statement audit, not a new build or proof check. `mfg.py audit-form` is the
final form check.
