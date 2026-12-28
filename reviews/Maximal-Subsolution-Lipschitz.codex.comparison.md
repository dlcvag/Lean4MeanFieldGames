# Fidelity comparison: Maximal-Subsolution-Lipschitz

Auditor: codex. Independent comparison; no other system’s comparison consulted.

## Source premises and quantifiers (written before opening Lean)

Source: `literature/books/Tran2021/chapter2-HJ.tex:1460–1538,1618–1667`, Theorems 2.39 and 2.45(i). H is uniformly bounded and uniformly continuous on ℝⁿ×B(0,R) for every R>0, convex in momentum, and uniformly coercive as |p|→∞. Define μ* as the infimum of levels admitting a globally Lipschitz viscosity subsolution (normalized at the puncture). For EVERY μ≥μ*, the supremum mμ(x,y)=sup_v(v(x)-v(y)) over global Lipschitz subsolutions is globally Lipschitz in x, vanishes at x=y, and solves H(x,Dm)=μ away from y. The proof chooses a coercivity radius Cμ uniformly in x, bounding all admissible gradients; it yields mμ(x,y)≤Cμ|x-y|. Theorem 2.39 is y=0. The quantifier includes μ=μ*: replacing it with an unexplained existence premise must be justified, including endpoint attainment. The radius can depend on H and μ but not on the subsolution, x or y. The solution claim is on the punctured space, not globally.

Verdict: PASS

The note accurately states and proves the admissible-level form, including the supersolution property and full punctured-space solution. Its remaining distinction from the source's μ≥μ* formulation is explicitly disclosed in Statement and Fidelity and is accepted as a restricted result under plan.md section 7. This pass does not certify a formal critical-level-attainment bridge or full coverage of Theorems 2.39 and 2.45(i).

## Binder and hypothesis inventory

This table covers all eight requested declarations: `maximalSubsolution_isStaticViscositySolution`, `metricSubsolution_isStaticViscositySolution`, `metricSubsolution_isStaticViscositySupersolution`, `metricSubsolution_exists_lipschitzWith`, `metricSubsolution_lipschitzWith`, `metricSubsolution_self`, `metricSubsolution_le_mul_dist`, and `lipschitzWith_of_isStaticViscositySubsolution_sub`. Common rows cover every occurrence. The coercive bundle is completely unpacked; convexity is not a hidden field.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `μ : ℝ` | source |
| `Cμ : NNReal` in the three specified-bound targets | source |
| `hCμ : ∀ x p, H x p ≤ μ → norm(p) ≤ Cμ` | ruled (plan.md section 14; source-proof coercivity consequence isolated below) |
| `x : ℝⁿ` universal inside hCμ | source |
| `p : ℝⁿ` universal inside hCμ | source |
| `H x p ≤ μ` inside hCμ | source |
| `hμ : μ ∈ admissibleSubsolutionLevels H` | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed admissible-level restriction) |
| `hH : IsCoerciveStaticHamiltonian H` in the four coercive targets | standing |
| `hH.bdd_ball`: H uniformly bounded on each spatial-universe/momentum ball | standing |
| `hH.uc_ball`: H uniformly continuous on each such product | standing |
| `hH.coercive`: infₓ H(x,p) tends to infinity as p leaves bounded sets | standing |
| `R : ℝ` universal in bdd_ball and uc_ball | standing |
| `0 < R` in those fields | standing |
| `p : ℝⁿ` tending to infinity in coercive | standing |
| `x : ℝⁿ` in the infimum in coercive | standing |
| External `y : ℝⁿ` in all metric targets | source |
| External `x : ℝⁿ` in metricSubsolution_le_mul_dist | source |
| `u : ℝⁿ → ℝ` in the arbitrary-subsolution target | source |
| `hu_cont : Continuous u` in that target | standing |
| `hu_sub : IsStaticViscositySubsolution univ (H-μ) u` | source |
| `K : NNReal` existential in the three Lipschitz-existence conclusions | source |
| Metric evaluation x bound inside the Lipschitz function and solution predicate | source |
| `globalLipschitzSubsolutions` parameter n | standing |
| `globalLipschitzSubsolutions` parameter H | source |
| `globalLipschitzSubsolutions` parameter μ | source |
| Its element `v : ℝⁿ → ℝ` | source |
| Its first-conjunct witness `K : NNReal` | source |
| Its first-conjunct hypothesis `LipschitzWith K v` | source |
| Its second conjunct: global static subsolution of H-μ=0 | source |
| `admissibleSubsolutionLevels` nonemptiness witness v | source |
| Membership of that v in globalLipschitzSubsolutions | source |
| `metricSubsolution` parameter n | standing |
| `metricSubsolution` parameter H | source |
| `metricSubsolution` parameter μ | source |
| `metricSubsolution` parameter x | source |
| `metricSubsolution` parameter y | source |
| Its supremum variable v ranging over globalLipschitzSubsolutions | source |
| Normalization by subtracting v(y) | source |
| `maximalSubsolution` parameter n | standing |
| `maximalSubsolution` parameter H | source |
| `maximalSubsolution` parameter μ | source |
| `maximalSubsolution` parameter x; vertex fixed at zero | source |
| Static-predicate dimension n | standing |
| Static-predicate domain Ω | source |
| Static-predicate equation F | source |
| Static-predicate candidate function u | source |
| Static-predicate test point z | source |
| Membership z∈Ω, Ω=univ or univ minus the vertex | source |
| Static-predicate gradient p | source |
| Membership p∈frechetSuperdiffWithin Ω u z, for the subsolution | source |
| Membership p∈frechetSubdiffWithin Ω u z, for the supersolution | source |
| The equation inequality F(z,u(z),p)≤0 or ≥0 | source |
| IsStaticViscositySolution subsolution conjunct | source |
| IsStaticViscositySolution supersolution conjunct | source |
| Relative differential carrier E, instantiated by ℝⁿ | typing |
| Relative differential normed-additive-group instance | typing |
| Relative differential real-inner-product-space instance | typing |
| Relative differential parameter Ω | source |
| Relative differential parameter u | source |
| Relative differential parameter z | source |
| Relative differential element p | source |
| Relative differential tolerance ε : ℝ | source |
| Hypothesis 0<ε in that differential | source |
| Nearby point w quantified in the neighbourhood filter | source |
| Remainder inequality with +ε norm(w-z) or -ε norm(w-z) | source |

The continuity-outside-predicates convention is ruled in `pending_decisions.md`, R13. All domains here are open, so the relative differentials coincide with Tran's ambient differentials. There is no additional regularity or conclusion bundled into the coercive Hamiltonian.

## Source against note and the endpoint

The source assumes convexity, BUC on momentum balls and uniform coercivity. The note separates the proof's sublevel-radius estimate from the final coercive-H theorem, drops convexity where unnecessary, and states nonemptiness of the global subsolution class as admissibility. These differences are not concealed. In particular its Fidelity paragraph explicitly says the μ=μ* case needs attainment of the infimum. The reason for the missing endpoint bridge is stated (the required stability/compactness argument is not formalized in this target); this meets section 7's requirement that an omitted endpoint have a reason. It is not a mathematical assertion that the endpoint is false.

For clarity, here is the independent argument that the bridge is mathematically available under the source assumptions. The set of admissible levels is nonempty because a constant function works at a sufficiently large level, and is bounded below because H has a global lower bound. Choose μⱼ↓μ* with global Lipschitz subsolutions vⱼ, normalize vⱼ(0)=0, and discard finitely many terms so μⱼ≤μ*+1. Coercivity at level μ*+1 gives a common gradient bound and hence a common Lipschitz constant. Normalization gives local uniform boundedness. Arzelà–Ascoli on each closed ball, followed by a diagonal subsequence, gives a locally uniform limit v on ℝⁿ with that same global Lipschitz constant. Stability of viscosity subsolutions for continuous H gives H(x,Dv)≤μ*. Thus μ* is admissible, and upward closure covers all μ≥μ*. This is a mathematical proof sketch, not a claim that the audited Lean has proved the bridge. For positive dimension, the source's punctured and global admissible classes coincide by removability at a point for Lipschitz subsolutions of convex H; the Lean also separately proves that characterization. For n=0, the current global-class formulation has its own elementary meaning and the punctured PDE has no points; the positive-dimensional punctured/global characterization is not being asserted at n=0.

## Note against Lean; strength and constants

`lean/PDEBase/HamiltonJacobi/MetricSubsolutions.lean:171` states the arbitrary-continuous-subsolution estimate; lines 288, 304 and 344 state the vertex value, uniform Lipschitz bound and distance bound. Lines 407, 422, 626 and 646 supply the four newer targets: existence of a Lipschitz constant, supersolution away from y, the conjunction of Lipschitz regularity/vertex value/PDE solution, and its y=0 specialization. Their challenge signatures match, including the punctured domain and both PDE inequalities. The note's “regularity half” wording in Why it matters is stale understatement: item 7 and the actual targets now also contain the solution assertion. It does not falsely claim an extra theorem.

The ∃K in `metricSubsolution_exists_lipschitzWith` syntactically follows y, so that isolated statement permits dependence on y. The specified-Cμ targets and the coercivity proof together give the source's stronger uniformity: choose Cμ using H and μ alone, then the same Cμ works for every admissible v and every vertex y. The proof at line 407 uses precisely this construction. Neither the note nor the existence signature asserts a constant independent of H or μ. The `metricSubsolution_le_mul_dist` bound is one-sided as stated in the source; the two-sided bound follows from Lipschitz regularity and the zero vertex value.

## Independent proof sketch for the generalizations

Given hCμ and a continuous subsolution u, every Fréchet supergradient p satisfies H(x,p)≤μ and hence norm(p)≤Cμ. The supergradient-bound characterization of Lipschitz functions gives Lip(u)≤Cμ; no convexity or continuity of H is used for this implication. For each global Lipschitz subsolution v, v(x)-v(y) is therefore Cμ-Lipschitz in x and bounded in absolute value by Cμ dist(x,y). The nonempty pointwise supremum is finite, Cμ-Lipschitz, and zero at y. This proves the weaker-assumption, specified-bound targets in the same Euclidean setting and supplies the plan.md section 14 generalization justification.

For the coercive targets, boundedness on momentum balls prevents an infₓ fallback; uniform coercivity gives hCμ. The finite continuous envelope is a viscosity subsolution by stability of suprema. Suppose a smooth lower test at x₀≠y violated the supersolution inequality. Strictify the contact by a small quadratic perturbation. Continuity of H and the test gradient gives a ball disjoint from y on which the test is a strict subsolution. On the boundary keep the raised test below the envelope. Replace the envelope by its maximum with the raised test inside the ball, leaving it unchanged outside. The result is globally Lipschitz and a subsolution (finite maxima preserve viscosity subsolutions), has the same value at y, and is strictly larger at x₀. It is therefore a competitor contradicting the defining supremum. This is an actual Perron bump argument; it does not assume the desired supersolution property, invoke compactness of an L¹ bounded set, or require convexity. Dropping convexity for this global-class result is a genuine generalization, with an identified use in these metric problems under plan.md section 14.

## Definitions, vacuity and junk values

In `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean`, the global family is exactly Lipschitz functions satisfying the static subsolution test; admissible levels mean that family is nonempty; metricSubsolution is the supremum of v(x)-v(y); maximalSubsolution fixes y=0. Body PASS, carrier PASS on admissible levels with the specified radius or coercivity, representative independence PASS for pointwise Lipschitz functions, characterization PASS, arbitrary-choice check PASS. There is no selected solution in the definitions and no hidden choice of vertex. Normalizing by subtraction removes additive constants exactly. The admissibility and uniform gradient bound jointly prevent an empty or unbounded supremum. `metricSubsolution_self` needs no coercivity because its nonempty defining set is just {0}.

The real infimum inside `IsCoerciveStaticHamiltonian.coercive` is genuine: for each fixed p choose R>norm(p); `bdd_ball` bounds H(x,p) below uniformly in x and the x-space is nonempty. Thus coercivity cannot be faked by infimum-zero fallback. The static predicates in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` have the correct signs and differentials. Body/carrier/characterization PASS on the open domains here; the candidate functions are continuous by the separately assumed or proved Lipschitz bound. No `fderiv` of a nondifferentiable candidate is being used as a gradient.

Nonvacuity: H(x,p)=norm(p), μ=1, Cμ=1 admits v=0 and has mμ(x,y)=norm(x-y). For n>0 this is a nontrivial punctured solution and is not a global supersolution at its vertex, verifying why the puncture matters. At μ=0 the same H has constant subsolutions and m=0, so the critical level is not excluded when its admissibility is supplied. At n=0 the spatial domain is a singleton, all normalized differences vanish and the punctured PDE is vacuous but the Lipschitz and normalization conclusions are true. This harmless boundary case does not make the positive-dimensional theorem vacuous. Compact-support density, duality of L∞ and arbitrary vector targets are not involved.

## Mechanical checks

`mfg.py coherence` emitted no statement-specific or nullary-Prop warning for these targets. It failed only on the stale ledger and separately reported 457 missing upstream notes globally; no generated file was changed. The three fields of the coercive bundle and all local definitions above were inspected as text. Production and challenge statements match, and the challenge has no solution import. This audit is not a new build or kernel replay. Citation labels and bibliography were checked in the supplied source. `mfg.py audit-form` is the final form validation.

Validation result: `mfg.py audit-form` accepted this comparison (PASS). Only the six requested comparison files were modified; no audit record or git write was made.
