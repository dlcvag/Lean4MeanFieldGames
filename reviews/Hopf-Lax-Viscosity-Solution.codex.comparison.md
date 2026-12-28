# Fidelity comparison: Hopf-Lax-Viscosity-Solution

Auditor: codex. Independent comparison; no other system’s comparison consulted.

## Source premises and quantifiers (written before opening Lean)

Source: `literature/books/Tran2021/chapter2-HJ.tex:860–930`, Theorem 2.26. Fix finite n and a spatially homogeneous finite convex superlinear Hamiltonian H:ℝⁿ→ℝ. Let L=H* be its Legendre transform. For every bounded uniformly continuous initial datum u₀, the viscosity solution of u_t+H(Du)=0 with u(·,0)=u₀ satisfies, at every x and t>0, u(x,t)=inf_y [t L((x-y)/t)+u₀(y)] = min_y [t L((x-y)/t)+u₀(y)]. The source assumes BUC, not Lipschitz, initial data. The initial trace and positive-time PDE are both material. No smoothness or strict convexity of H or L is stated. Existence/uniqueness is in the usual Cauchy solution class of the surrounding theory; any extra solution-class bound in Lean needs examination. Constants cannot depend on the spatial evaluation point.

Verdict: PASS

This passes as the expressly disclosed Lipschitz-data stepping stone authorized by plan.md section 7, “Restricted statements and project lemmas.” It does not establish or count as the full BUC-data Theorem 2.26. The title names the restriction, the Statement includes it, and Fidelity explicitly identifies the BUC case left open. Within that scope the note, all five targets and their definitions agree, including the newly supplied representation/minimum direction.

## Binder and hypothesis inventory

The common rows cover all occurrences in the five named targets. Lagrangian-first targets are `hopfLax_isViscositySubsolution`, `hopfLax_isViscositySupersolution`, and `hopfLax_isViscositySolution_of_lagrangian`; Hamiltonian-first targets are `hopfLax_isViscositySolution` and `isViscositySolution_eq_hopfLax_of_lipschitz`.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `K : ℝ≥0`, the initial-data Lipschitz bound | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `g : ℝⁿ → ℝ` | source |
| `H : ℝⁿ → ℝ` in Hamiltonian-first targets | source |
| `L : ℝⁿ → ℝ` in Lagrangian-first targets | source |
| `hH : ConvexOn ℝ univ H` | source |
| `hL : ConvexOn ℝ univ L` | source |
| `hs : Superlinear H` or `Superlinear L` | source |
| `hg : LipschitzWith K g` | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `hg_bdd : ∃ M, ∀ x, abs(g x) ≤ M`, in the representation target | source |
| `M : ℝ` existential in hg_bdd | source |
| `x : ℝⁿ` universal in hg_bdd | source |
| `u : ℝ × ℝⁿ → ℝ` in the representation target | source |
| `hu_lip`, global space-time Lipschitz regularity on nonnegative times | ruled (plan.md section 7, Restricted statements and project lemmas) |
| `A : ℝ` existential in hu_lip | ruled (plan.md section 7, disclosed Lipschitz-solution class) |
| `B : ℝ` existential in hu_lip | ruled (plan.md section 7, disclosed Lipschitz-solution class) |
| `0 ≤ A` in hu_lip | typing |
| `0 ≤ B` in hu_lip | typing |
| `t : ℝ` universal in hu_lip | source |
| `0 ≤ t` in hu_lip | source |
| `s : ℝ` universal in hu_lip | source |
| `0 ≤ s` in hu_lip | source |
| `x : ℝⁿ` universal in hu_lip | source |
| `y : ℝⁿ` universal in hu_lip | source |
| The inequality abs(u(t,x)-u(s,y)) ≤ A norm(x-y)+B abs(t-s) | ruled (plan.md section 7, disclosed Lipschitz-solution class) |
| `hu_sol : IsViscositySolution (Ioi 0) ... u` | source |
| `hu_init : ∀ x, u(0,x)=g(x)` | source |
| `x : ℝⁿ` in the initial-value condition and conclusion | source |
| Let-bound L=H* in the two Hamiltonian-first conclusions | source |
| `t : ℝ` universal in the representation conclusion | source |
| `0 < t` in that conclusion | source |
| `x : ℝⁿ` universal in that conclusion | source |
| `y : ℝⁿ` in the range defining the minimum | source |
| `IsLeast` membership witness and lower-bound clauses | source |
| `Superlinear` internal q, quantified as norm q tends to infinity | source |
| `hopfLaxInf` parameter L | source |
| `hopfLaxInf` parameter φ | source |
| `hopfLaxInf` parameter x | source |
| `hopfLaxInf` parameter τ | source |
| `hopfLaxInf` internal minimization variable y | source |
| `hopfLax` parameter L | source |
| `hopfLax` parameter g | source |
| `hopfLax` parameter x | source |
| `hopfLax` parameter t | source |
| `hopfLax` branch t≤0 returning g(x) | ruled (plan.md section 14; extension at negative times checked below) |
| `conjugate` carrier E, instantiated by ℝⁿ | typing |
| `conjugate` normed-additive-group instance | typing |
| `conjugate` real-normed-space instance | typing |
| `conjugate` function f, instantiated by the real embedding of H or L | source |
| `conjugate` dual p, instantiated via the Euclidean inner product | source |
| `conjugate` supremum variable x | source |
| `IsViscositySolution` conjunct: subsolution predicate | source |
| `IsViscositySolution` conjunct: supersolution predicate | source |
| Both predicates' dimension d, instantiated by n | typing |
| Both predicates' I, instantiated by (0,∞) | source |
| Both predicates' H, instantiated by the dual representation of the target Hamiltonian | source |
| Both predicates' u, instantiated by u or the Hopf–Lax function | source |
| Test function `φ : ℝ × ℝⁿ → ℝ` | source |
| `ContDiff ℝ 1 φ` | standing |
| Test time `t₀ : ℝ` | source |
| Membership `t₀ ∈ I` | source |
| Test point `x₀ : ℝⁿ` | source |
| `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` for subsolutions | source |
| `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` for supersolutions | source |
| Derivative inequality ≤0 for subsolutions and ≥0 for supersolutions | source |

The predicates have no additional structure fields. Riesz conversion and time-first coordinates are representations, not new assumptions. Globally C¹ tests give the usual local C¹ tests by localization on the open cylinder.

## Source against note

The restriction is substantive. For n=1, H(p)=p²/2 and g(x)=min(1,sqrt(abs(x))), g is bounded and uniformly continuous: abs(g(x)-g(y))≤sqrt(abs(x-y)). It is not Lipschitz, since (g(h)-g(0))/h=1/sqrt(h) for 0<h<1. This source datum cannot satisfy hg for any K. Nor can any solution with this initial trace satisfy hu_lip, because setting s=t=0 in that premise would make g Lipschitz. This is a counterexample to treating these targets as the full theorem, not to the restricted statements. The note itself gives and correctly interprets this example.

Conversely g(x)=x with the same quadratic Hamiltonian is allowed in the solution-construction targets, and yields u(x,t)=x-t/2, so those targets also allow unbounded data outside the source's BUC class. The note explicitly states this and supplies boundedness separately for the representation direction. These are mathematically valid concrete Euclidean extensions; they are not represented as full BUC coverage.

I checked the cited `literature/books/Tran2021/chapter1-HJ.tex:1911–1918`: its preceding argument and closing remark discuss Lipschitz solutions and BUC∩Lip initial data. This explains the available uniqueness route. It does not amend the literal BUC assumption of Theorem 2.26, and the comparison does not infer failure of BUC uniqueness from the absence of that broader theorem here. `docs/SPEC_CHANGES.md:821` logs the new target but expressly records no approval; the authority for accepting the restriction is the owner's rule in plan.md section 7, not that change log.

## Note against Lean and independent mathematics

The signatures at `lean/PDEBase/HamiltonJacobi/HopfLaxViscosity.lean:94,195,345,361,396` agree with the five challenge targets. The representation target concludes both equality to `hopfLax` and `IsLeast` of the range of the action. `IsLeast` includes membership, so attainment is genuinely present. It quantifies over every positive time and every point, not just almost everywhere. All three Lagrangian-first results use the actual conjugate L*, and the Hamiltonian-first result uses biconjugacy to recover H. The initial condition is a conjunct of the Hamiltonian-first construction. Continuity is outside the viscosity predicates but follows from the Lipschitz estimates for this data; the representation target assumes sufficient continuity through hu_lip.

Independent check: finite convex functions on all of ℝⁿ are continuous. Superlinearity of L makes tL((x-y)/t)+g(y) coercive in y for each t>0 despite at most linear growth of a Lipschitz g. A minimum therefore exists and is finite. Jensen's inequality along a straight broken path gives the semigroup formula. For an upper test at (t,x), compare with the earlier point (t-h,x-hv), for arbitrary v, and divide by h to get φ_t+Dφ·v≤L(v); take the supremum over v. For a lower test, choose a minimizing velocity for the semigroup step. Spatial K-Lipschitz regularity bounds its action by L(0)+K norm(v), hence superlinearity bounds all such velocities independently of small h. A subsequence and the lower-test inequality give φ_t+H(Dφ)≥0. Finite-dimensional compactness, not weak compactness of an L¹ bounded set, is used. These arguments also cover unbounded Lipschitz g, so the disclosed construction extension is valid under plan.md section 14.

Spatial translation preserves the constant K. The bounded set of minimizing velocities gives a global time Lipschitz constant depending on K and L, hence continuity up to time zero. For bounded g the same function is bounded on each finite slab, and Lipschitz-solution comparison yields the representation direction. This proves that the construction and representation targets are substantive, not a.e. statements or a theorem assuming the desired formula.

## Definitions, junk values, constants and vacuity

`lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean` defines the real infimum and its t≤0 branch. Body PASS, carrier PASS under the hypotheses, representative independence PASS (these are pointwise continuous functions), characterization PASS for positive times and the initial trace, arbitrary-choice check PASS. At negative times the extension is g by definition and no PDE is asserted; at t=0 the division is never used. For positive times coercivity supplies the lower bound and a minimizing point, so no real-infimum fallback is involved.

`Superlinear` is exactly divergence of L(q)/norm(q) as norm(q)→∞. The zero denominator at q=0 is outside that limiting regime. For n=0 that filter is empty, but all minimizations have one point and the resulting time-affine formula still solves the scalar time equation; this is not a counterexample.

The extended-real `conjugate` in `lean/AnalysisBase/Spec/Convex/Basic.lean` is the supremum of the dual pairing minus the function. At a fixed dual momentum, superlinearity makes the maximization finite and attained, with a finite competitor at zero. Thus `.toReal` never converts ±∞ to a junk zero. Body, carrier, characterization, representative independence and arbitrary-choice checks PASS on these inputs. `IsViscositySolution` is the conjunction of the two correct test inequalities, not a fixed Prop. Its tests are C¹, so every `fderiv` used is genuine. The cylinder is open, hence relative and ambient local extrema agree. The predicates omit continuity by the recorded convention in `docs/SPEC_CHANGES.md`; continuity is supplied here, as noted above.

Nonvacuity: H(p)=norm(p)²/2, g=0, u=0 satisfies the assumptions and conclusion. The affine g example above checks a nonconstant solution in the construction direction. A minimizing y may depend on H or L, g, t and x; no universal minimizer is claimed. A,B,K,M are global bounds chosen before the universally quantified points. Continuity radii and minimizing-velocity bounds depend on the data and Lipschitz bounds, as the proofs require. No stronger constant-independence assertion is hidden in the result.

The familiar compact-support and L∞-duality traps are inapplicable. The vector calculus is explicitly finite-dimensional Euclidean. The only weak-target limitation is the clearly identified Lipschitz-data and Lipschitz-solution restriction, accepted under section 7 and ineligible for full source-coverage credit.

## Mechanical checks

`mfg.py coherence` emitted no statement-specific warning for this note and no nullary-Prop warning. Its only failure was stale `docs/ledger.csv`, with a separate global notice of 457 missing upstream notes. I did not regenerate it. All local definitions that determine these targets were read, and no assumption hides a theorem-shaped fixed proposition. The production and challenge signatures agree; the challenge imports only Mathlib and specification modules. No build or fresh kernel/challenge receipt is claimed. Source labels, the Chapter 1 cross-citation and the canonical bibliography entry were checked. The final format check is `mfg.py audit-form`.

Validation result: `mfg.py audit-form` accepted this comparison (PASS). Only the six requested comparison files were modified; no audit record or git write was made.
