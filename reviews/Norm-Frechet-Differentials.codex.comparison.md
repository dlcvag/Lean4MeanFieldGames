# Fidelity comparison: Norm Fréchet differentials

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter1-HJ.tex, definition at lines 391–398 and Exercise 1.5 at lines 578–585. The ambient space is finite-dimensional real Euclidean space, with its inner product and Euclidean norm; the exercise implicitly uses positive dimension. The domain is the open unit ball. The function is fixed as u(x)=|x|. For every point x of that ball one must compute both differentials, whose elements p range over all Euclidean vectors. The definition uses punctured approach y→x within the open domain, a lower residual limit ≥0 for D− and an upper residual limit ≤0 for D+. There is no differentiability assumption on u at zero. At zero the expected answers are the closed unit ball and the empty set; away from zero both are {x/|x|}. The exercise also asks to disprove the viscosity solution property for |Du|=1; that is a separate conclusion whose coverage must be checked.

## Source against note and note against Lean

Verdict: PASS

The note accurately states the differential-computation part of Exercise 1.5 (the sixth exercise), and explicitly assigns the separate viscosity conclusion to Norm-Eikonal-Viscosity. This is not a replacement of that PDE conclusion by a weaker result. Its Fidelity section identifies the extension from the open unit ball to the whole Euclidean space and the dimension-zero convention. The source citation was checked against the local LaTeX, not another review. The misprint register contains no correction to this exercise.

The three signatures in `lean/PDEBase/HamiltonJacobi/EikonalExamples.lean:135,176,200` agree with their counterparts in `Challenges/PDEBase/HamiltonJacobi/EikonalExamples.lean:62,69,75`. The third conclusion is a conjunction of two singleton equalities, precisely the chained equality in the note. The closed ball is centred at zero with radius one, including its boundary. No hidden hypothesis requires a gradient to exist at zero. The generated excerpt displays only the first theorem; the handwritten Statement correctly describes all three.

## Binder and hypothesis inventory

Rows for repeated binders apply to each occurrence in the indicated declarations. There are no project-defined structures or bundles with additional fields in these statements; the four project definitions used here are expanded below.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` in each of the three theorems | standing | Finite Euclidean dimension; zero-dimensional extension checked below. |
| `hn : 0 < n` in the superdifferential-at-zero theorem | standing | Positive dimension implicit in the source's norm-kink exercise; essential for emptiness. |
| `x : EuclideanSpace ℝ (Fin n)` in the nonzero theorem | ruled (plan.md section 14) | Explicit Euclidean setting extended outside the unit ball; proof below. |
| `hx : x ≠ 0` | source | The nonzero branch of the requested computation; excludes its singular point. |
| Lambda variable `x` or `y` defining the norm function in each conclusion | typing | Binds the argument of the fixed source function u. |
| `E`, `NormedAddCommGroup E`, `InnerProductSpace ℝ E` in the differential definitions | typing | Instantiated by the fixed real Euclidean space here; no extra theorem assumption. |
| `u : E → ℝ` in each of the four definitions | source | The real function whose differential is being taken, here the norm. |
| `x : E` in each definition | source | Point at which the differential is computed. |
| `p : E` in `IsSupergradient`, `IsSubgradient` and each set comprehension | source | Arbitrary candidate differential vector. |
| `ε : ℝ` in each gradient predicate | typing | Epsilon formulation of the source's limit inequality. |
| `0 < ε` in each gradient predicate | typing | Positive tolerances for that formulation. |
| Eventually quantified displacement `h` near zero in each predicate | typing | Translates the source's variable y approaching x via y=x+h. |

The dimension-zero addition in part 1 is consistent: E has just zero, the predicate at h=0 is equality, and both sets are {0}. Part 2 does not claim emptiness there; part 3 has no admissible x there. Thus treating n as a natural number does not conceal a false endpoint.

## Independent computation and permitted extension

For any p with norm at most one, Cauchy–Schwarz gives ⟨p,h⟩≤‖h‖, so the subgradient inequality at zero holds for every positive epsilon, even globally. Conversely if ‖p‖>1, insert h=tp for arbitrarily small t>0 and choose epsilon<(‖p‖−1). The lower residual bound would require 1≥‖p‖−epsilon, a contradiction. For the superdifferential choose a unit vector e (positive dimension) and insert h=te and h=−te with epsilon=1/2. Adding the two upper inequalities gives 2t≤t, impossible for t>0.

At any nonzero x, elementary differentiation of sqrt(⟨x,x⟩) gives derivative h↦⟨x/‖x‖,h⟩. Its residual is o(‖h‖), so that vector belongs to both sets. Testing the defining inequalities along both signs of each direction forces every other candidate to equal it. This proves the statement at every nonzero Euclidean point, not merely inside the unit ball. At points inside that ball, a whole neighbourhood stays inside it, so the source's domain-relative differential is identical. This is a valid concrete Euclidean generalization under plan.md section 14, with the identified eikonal use stated in the note.

## Definition checks and dependencies of conclusions

Inspected `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean:33–62`.

- Body: PASS for `IsSubgradient` and `IsSupergradient`: for every epsilon>0 the residual is respectively at least −epsilon‖h‖ or at most epsilon‖h‖ near h=0. `frechetSubdiff` and `frechetSuperdiff` collect exactly the corresponding candidates, with no global convex-support requirement.
- Carrier/type: PASS for all four definitions. Real Euclidean vectors identify the dual via the inner product; these are sets of vectors, not an inappropriate scalar or a quotient.
- Independence of representatives: PASS. Functions and vectors are pointwise objects, not almost-everywhere classes.
- Characterization: PASS. For h≠0 dividing by the positive norm yields exactly the source's punctured lower/upper limit condition. At h=0 both inequalities are identities, so using an unpunctured neighbourhood adds no constraint. Conversely multiply the epsilon residual condition by ‖h‖ and include the zero identity.
- Arbitrary choice: PASS. The bodies contain no `Classical.choose`, selected representative or fallback value.

The conclusions have no existential constants: the radius is exactly one, and the nonzero singleton vector depends only on x. The inverse norm is safe because hx implies ‖x‖>0. The proof establishes an actual derivative before using the gradient singleton theorem; no default-zero derivative is exploited.

## Vacuity, readability, traps and mechanical warnings

In dimension one, x=1 supplies a nonzero case, p=0 belongs to the subdifferential at zero and no p belongs to the superdifferential there. The zero-dimensional conditional third theorem is vacuous only in the explicitly disclosed degenerate case. The note's sentence “every function is 0” in its dimension-zero discussion is imprecise for arbitrary real-valued functions on a singleton (constant 1 is a counterexample to that aside); the fixed norm function is zero, and the Statement and all differential conclusions are unaffected.

The statements use readable standard Euclidean notions. There are no integrals, compact-support density claims, L-infinity duality identifications, or L-one weak-compactness arguments. Vector geometry is supplied by the Euclidean inner product, rather than assumed for an arbitrary norm.

Read-only `python3 tools/mfg.py coherence` reported no warning for any of these three declarations, and no argument-free Prop warning. It exited 1 for stale built book/status editions. Its other warnings concerned open tasks FGU-MAIN-CONGESTION, FGU-MAIN-SIMPLE-POWER, GPSM15-PARAMETER-LEMMA, GPSM15-THRESHOLD-REMARK and GPSM16-PARAMETER-LEMMA; it also reported 422 upstream declarations without notes globally. None is evidence of a defect in these statements. No records or generated files were updated. This audit compares source and statements; it does not claim a fresh kernel replay.
