# Fidelity comparison: Minimal-Time-Set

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
The set before taking the infimum consists of positive real durations
with existence of a path. AC is essential: an a.e. speed bound alone does
not prohibit singular displacement. See chapter2-HJ.tex:1878-1897,1974-1981.

Verdict: PASS — The definition characterizes exactly the AC paths satisfying the a.e. speed constraint.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite-dimensional Euclidean setting, including the harmless singleton n=0 case where applicable. |
| K : Set ℝⁿ | source | Starting/constraint set. |
| x : ℝⁿ | source | Endpoint or evaluation point. |
| a : ℝⁿ → ℝ | source | Prescribed position-dependent speed. |
| t : ℝ | source | Duration; existential in the action set, a membership variable in the time set. |
| 0 < t | source | Positive duration. |
| γ : ℝ → ℝⁿ | typing | A representative extending the interval curve to the whole line. |
| AbsolutelyContinuousOnInterval γ 0 t | source | Absolute continuity on the closed interval. |
| γ(0) ∈ K | source | Starting condition. |
| γ(t)=x | source | Ending condition. |
| s, a.e. for volume restricted to (0,t) | source | Quantification ignores only Lebesgue-null times. |
| ‖deriv γ s‖ ≤ a(γ s) | source | Magnitude of velocity at that position. |

Source against note against Lean. The sets in Theorems 2.49 and 2.54
are transcribed at `lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:56`.
There is no challenge for this definition. The arbitrary speed and set merely
parameterize the admissible set; the representation theorems separately
supply positivity, continuity, closedness and nonemptiness. This does not
assert existence or a real infimum for arbitrary data.

Definition body: PASS. Membership means positive time and existence of an
AC path with exactly the two endpoints and the position-dependent a.e.
speed bound. In particular AC is not replaced by a.e. differentiability.

Carrier/type: PASS. The object is a set of real times, not a supposedly finite
minimal time. Empty K, a negative speed everywhere, and unreachable endpoints
may give the empty set without assigning a false infimum. At a=0, only
constant AC paths can move, so membership requires x∈K.

Independence of representatives: PASS. Every interval AC curve has a
constant extension outside the interval. Two extensions agreeing on [0,t]
have the same derivatives at all interior differentiability points; endpoints
are a null set. The speed constraint is therefore independent of the extension.
If one considers a.e.-equal AC representatives, continuity makes them equal
on the whole interval, including endpoints. These are functions, not an Lp
quotient with arbitrary endpoint values.

Characterization: PASS. Both directions are simply restriction and constant
extension of the witnessing path. Under the source's hypotheses the set is
nonempty by a straight path at speed α from a point in K. With a=1 and
K={0}, it consists of positive t with t≥‖x‖; for x=0 it is all positive t.
For n=0 the same conclusion follows for the unique point of nonempty K.

Arbitrary choice/junk values: PASS. No choice operator, supremum, infimum,
or integral is used. `deriv` is zero at nondifferentiability points, but AC
ensures those points are null in finite-dimensional Euclidean space. A
Cantor-function path with derivative zero a.e. and nonzero displacement is
excluded by AC, so this cannot fake instantaneous motion.

Readability and traps. The definition is ordinary free-time reachability.
It makes no claim of minimum attainment and hides no project bundle fields.
No compact-support, L-infinity duality or L1 weak-compactness argument occurs;
the finite-dimensional target supplies the required a.e. differentiability.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
No argument-free `Prop` warning was printed for this declaration or its closure;
the only notice was 346 upstream declarations without notes across the project.
This audit checks statements and definitions, not a new build. The final
comparison form is checked with `mfg.py audit-form`.
