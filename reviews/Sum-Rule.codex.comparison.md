# Fidelity comparison: Sum-Rule

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises recorded before opening the note body, Lean, or challenge

EkelandTemam1999 Chapter I §5.3, Propositions 5.6–5.7, pp. 26–27, gives the qualified sum and linear-chain rules; Chapter III §4 pp. 59–61 supplies the composition qualification: real locally convex spaces with continuous duals, continuous linear A:E→F, proper convex f,g, some x₀ with f(x₀),g(Ax₀) finite and g continuous at Ax₀. At each finite point x, ∂(f+g∘A)(x)=∂f(x)+A*∂g(Ax). Equivalently every subgradient ℓ splits as ℓ₁+A*ℓ₂ with supporting ℓ₁,ℓ₂. The decomposition may depend on ℓ,x and all input data, and need not be unique. No differentiability, strict convexity, or primal minimizer assumption is made.

The cited local editions were checked against bibliography/mfgv10_nn.bib. No other panel comparison or seeded fixture was read.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E : Type* | typing | Carrier for the stated real normed space. |
| [NormedAddCommGroup E] | standing | Source normed-vector-space setting; its topology is the norm topology. |
| [NormedSpace ℝ E] | standing | Real linear structure and continuous real dual. |
| [CompleteSpace E] | ruled | Disclosed Banach restriction; plan.md section 7, recorded decision of 22 November 2026 allowing explicitly disclosed restricted cases. |
| F : Type* | typing | Carrier for the stated real normed space. |
| [NormedAddCommGroup F] | standing | Source normed-vector-space setting; its topology is the norm topology. |
| [NormedSpace ℝ F] | standing | Real linear structure and continuous real dual. |
| [CompleteSpace F] | ruled | Disclosed Banach restriction; plan.md section 7, recorded decision of 22 November 2026 allowing explicitly disclosed restricted cases. |
| f : E → EReal | source | First proper convex function. |
| g : F → EReal | source | Second proper convex function. |
| hf : IsProper f | standing | Proper extended-real function convention. |
| hf.1: ∀ z, f z ≠ ⊥ | standing | No value −∞; z ranges over the entire domain carrier. |
| hf.2: ∃ z, f z ≠ ⊤ | source | A finite point exists; z is existential and may differ between functions. |
| hg : IsProper g | standing | Proper extended-real function convention. |
| hg.1: ∀ z, g z ≠ ⊥ | standing | No value −∞; z ranges over the entire domain carrier. |
| hg.2: ∃ z, g z ≠ ⊤ | source | A finite point exists; z is existential and may differ between functions. |
| hfc : ConvexOn ℝ {x : f x < ⊤} f.toReal | source | Includes convexity of the effective domain and the convex inequality there. |
| hgc : ConvexOn ℝ {y : g y < ⊤} g.toReal | source | Same for g; no undefined toReal value on the domain. |
| hfl : LowerSemicontinuous f | ruled | Explicitly disclosed extra regularity; plan.md section 7, recorded decision of 22 November 2026 allowing explicitly disclosed restricted cases. |
| hgl : LowerSemicontinuous g | ruled | Explicitly disclosed extra regularity; plan.md section 7, recorded decision of 22 November 2026 allowing explicitly disclosed restricted cases. |
| A : E →L[ℝ] F | source | Continuous linear map, with linearity and continuity encoded in its upstream bundle. |
| hCQ : ∃ x₀, f x₀ < ⊤ ∧ g (A x₀) < ⊤ ∧ ContinuousAt g (A x₀) | source | Continuity qualification from Ekeland–Témam (4.21). |
| x₀ in hCQ | source | One common feasible point, not every point. |
| f x₀ < ⊤ in hCQ | source | Finite first summand. |
| g (A x₀) < ⊤ in hCQ | source | Finite second summand. |
| ContinuousAt g (A x₀) in hCQ | source | Continuity in the ambient target at that finite point. |
| x : E | source | Arbitrary point of the joint effective domain. |
| hfx : f x < ⊤ | source | Finite first contact value. |
| hgx : g (A x) < ⊤ | source | Finite second contact value. |
| p, variable in the equality of sets | source | Every continuous primal functional, not a single selected subgradient. |
| u, existential decomposition functional | source | First summand of the subgradient decomposition. |
| u ∈ subdifferential f x | source | Finite contact and support at every primal point. |
| q, existential target functional | source | Second summand, pulled back by A. |
| q ∈ subdifferential g (A x) | source | Finite contact and support at every target point. |
| p = u + q.comp A | source | Exact equality of functionals, with the positive transpose sign. |
| z in each supporting inequality | source | Every comparison point; contact finiteness clauses are supplied by properness, hfx and hgx. |

## Source against note; exact Lean target

Ekeland–Témam I Propositions 5.6–5.7, printed pp. 26–27, state the sum and continuous-linear chain rules. At a common feasible point where g is continuous at Ax₀, g∘A is continuous at x₀; apply the sum rule to f+(g∘A) and the chain rule to g∘A. This recovers exactly the source formula used by the note. The precise composition qualification is also printed as (4.21) in Chapter III, p. 61.

The note explicitly adds Banach completeness and lower semicontinuity and says it proves less. Its Statement names both restrictions, so their ruled classifications invoke the recorded §7 decision, rather than incorrectly attributing them to the source theorem. Finite contact f(x),g(Ax) is stated and agrees with the effective-domain subgradient convention. The source also yields empty subdifferentials outside this domain, but the note does not claim to cover those points.

The Lean conclusion is equality of sets of continuous functionals: on the right, each p has a decomposition into u∈∂f(x) plus q∘A with q∈∂g(Ax). There is no erroneous negative sign; this is a sum rule, unlike the sign convention for a dual minimization problem. The independent challenge and production signatures agree.

## Independent proof and witness dependence

The easy inclusion adds the two supporting inequalities. For the reverse, let p support f+g∘A at x. Then x minimizes z↦f(z)−p(z)+g(Az), with finite minimum f(x)−p(x)+g(Ax). Tilting by a continuous linear functional preserves properness, convexity, lower semicontinuity and the qualification. Finite-value Fenchel–Rockafellar duality gives q with the two Fenchel equalities; rearranging yields p−A*q∈∂f(x) and q∈∂g(Ax). Choose u=p−A*q. This is the required decomposition. Equivalently it follows from the source sum and chain rules noted above.

The decomposition u,q is allowed to depend on p, x, f,g,A and the spaces. It is not asserted unique. It is chosen separately for each member p of the left-hand set. There are no universal constants or uniform dependence claims.
## Definitions and extended-real checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. Body verdict: PASS for `IsProper` (never −∞ and finite somewhere), `subdifferential` (finite contact value plus every global supporting inequality), and `conjugate` (supremum over every point of the continuous-dual pairing minus the function). Carrier verdict: PASS, EReal preserves infinities and StrongDual is the continuous real dual, not an algebraic dual. Representative-independence verdict: PASS, these are pointwise functions and sets with no quotient representatives. Characterization verdict: PASS: the supporting inequalities are precisely Ekeland–Témam Definition I.5.1 and equation (5.2), checked on printed pp. 20–21. Arbitrary-choice verdict: PASS: supremum/infimum denote unique order values; `noncomputable` is not a default-zero selector.

For convexity, `ConvexOn` includes convexity of the domain itself. Properness and the guard f(x)<⊤ make every evaluated `toReal` an actual finite value. A conjugate of a proper function cannot be −∞, since evaluating at a finite point bounds it below by a real number. Thus dual expressions never involve subtraction of two +∞ conjugates from each other: they are sums of negatives of conjugates, hence either finite or −∞. In a continuity qualification, EReal continuity at a finite value yields a neighborhood with finite real values, so it is the usual continuity condition. No theorem is smuggled into an argument-free Prop.

## Vacuity and traps

On ℝ take f(t)=g(t)=t² and A=id. At x the left subgradient is 4x and the decomposition is 2x+2x. All qualification and regularity hypotheses hold. Functions such as a closed convex indicator for f and a finite continuous quadratic for g also show that +∞ values are genuinely supported, with the formula evaluated only at finite contact points.

No integral or derivative is used, and toReal occurs only in the guarded convexity predicates. The target proves set equality, not just the always-true inclusion. No assumption of subgradient decomposition is hidden in hCQ. There is no L∞ duality, weak-L¹ compactness, or compact-support issue.

## Mechanical check and audit limits

`python3 tools/mfg.py coherence` printed no warning for this note, its target, or a nullary Prop in its closure. Its exit status 1 concerned the stale generated book and ledger; its three task warnings concern GPSM15/GPSM16. Neither was rewritten. I inspected the actual production signature and independent challenge, which are identical after whitespace normalization. This comparison does not claim a new compilation or kernel replay. No other panel comparison or seeded fixture was read, and no audit record was written.

Verdict: PASS
The exact qualified set equality matches the source calculation, the decomposition quantifiers and signs are correct, and all additional restrictions are disclosed and permitted.
