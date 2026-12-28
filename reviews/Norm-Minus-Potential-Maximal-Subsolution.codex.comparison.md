# Fidelity comparison: Norm-Minus-Potential-Maximal-Subsolution

Auditor: codex. Independent comparison; no other system’s comparison consulted.

## Source premises and quantifiers (written before opening Lean)

Source: `literature/books/Tran2021/chapter2-HJ.tex:1575–1612`, Proposition 2.43. In finite Euclidean dimension, for EVERY bounded uniformly continuous V≥0, H(x,p)=|p|-V(x), and μ=0, the maximal subsolution normalized at zero is a global viscosity solution iff V(0)=0. The zero function is a global subsolution, hence μ*≤0, m₀≥0 and m₀(0)=0. If V(0)>0 the constant zero test touches m₀ from below at zero and violates the supersolution inequality. If V(0)=0 the punctured-space solution extends across zero (the supersolution inequality there is automatically |p|≥0). No Lipschitz assumption on V, strict positivity, or pre-assumed solution is allowed. This is a full iff, not only the obstruction direction.

Verdict: PASS

All of Proposition 2.43 is present, including the positive direction and the iff, not merely the obstruction when V(0)>0. Its standing BUC and nonnegativity assumptions are exactly the main target's hypotheses. The preliminary statements remove BUC only where their conclusions do not require it.

## Binder and hypothesis inventory

This covers `maximalSubsolution_norm_sub_isStaticViscositySolution_iff`, `maximalSubsolution_norm_sub_isStaticViscositySolution`, `maximalSubsolution_norm_sub_not_isStaticViscositySupersolution`, `zero_mem_globalLipschitzSubsolutions_norm_sub`, `zero_mem_admissibleSubsolutionLevels_norm_sub`, `maximalSubsolution_norm_sub_nonneg`, and `maximalSubsolution_norm_sub_zero`. Repeated binders have the same classification in every target. The complete local predicate closure is unpacked below; no coercive-Hamiltonian bundle is an input to these targets.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `V : ℝⁿ → ℝ` | source |
| `hV_bdd : Bornology.IsBounded (Set.range V)`, in nonnegativity and the three solution targets | source |
| `hV_uc : UniformContinuous V`, in those same four targets | source |
| `hV_nonneg : ∀ x, 0 ≤ V x`, in every target | source |
| `x : ℝⁿ` universal inside hV_nonneg | source |
| `hV0 : 0 < V 0`, in the negative-direction target | source |
| `hV0 : V 0 = 0`, in the positive-direction target | source |
| External `x : ℝⁿ` in maximalSubsolution_norm_sub_nonneg | source |
| Hamiltonian lambda binder x in norm(p)-V(x) | source |
| Hamiltonian lambda binder p in norm(p)-V(x) | source |
| Unused scalar-value lambda binder in the static equation F(x,r,p) | typing |
| Zero-function binder x in the family-membership conclusion | source |
| `globalLipschitzSubsolutions` parameter n | standing |
| `globalLipschitzSubsolutions` parameter H=norm(p)-V(x) | source |
| `globalLipschitzSubsolutions` parameter μ=0 | source |
| Element v of globalLipschitzSubsolutions | source |
| Its first-conjunct witness `K : NNReal` | source |
| Its first-conjunct hypothesis `LipschitzWith K v` | source |
| Its second conjunct: global static subsolution of H-μ | source |
| `admissibleSubsolutionLevels` parameter n | standing |
| `admissibleSubsolutionLevels` parameter H | source |
| Its element μ | source |
| Its nonemptiness witness v | source |
| Membership of that witness in the global family | source |
| `metricSubsolution` parameter n | standing |
| `metricSubsolution` parameter H | source |
| `metricSubsolution` parameter μ | source |
| `metricSubsolution` parameter x | source |
| `metricSubsolution` parameter y=0 | source |
| Its supremum variable v in the global family | source |
| Normalization v(x)-v(y) | source |
| `maximalSubsolution` parameter n | standing |
| `maximalSubsolution` parameter H | source |
| `maximalSubsolution` parameter μ=0 | source |
| `maximalSubsolution` parameter x | source |
| Static-predicate dimension n | typing |
| Static-predicate domain Ω, instantiated by univ | source |
| Static-predicate equation F, instantiated by norm(p)-V(x) | source |
| Static-predicate candidate u, instantiated by zero or m₀ | source |
| Static-predicate universal point z | source |
| Membership z∈Ω | source |
| Static-predicate universal gradient p | source |
| p∈frechetSuperdiffWithin Ω u z, for the subsolution | source |
| p∈frechetSubdiffWithin Ω u z, for the supersolution | source |
| Static test inequality F(z,u(z),p)≤0 or ≥0 | source |
| IsStaticViscositySolution first conjunct, subsolution | source |
| IsStaticViscositySolution second conjunct, supersolution | source |
| Relative differential carrier E, instantiated by ℝⁿ | typing |
| Relative differential normed-additive-group instance | typing |
| Relative differential real-inner-product-space instance | typing |
| Relative differential parameter Ω | source |
| Relative differential parameter u | source |
| Relative differential parameter z | source |
| Relative differential element p | source |
| Relative differential tolerance ε : ℝ | source |
| Hypothesis 0<ε | source |
| Nearby point w quantified in the neighbourhood filter | source |
| First-order remainder bound with +ε norm(w-z) or -ε norm(w-z) | source |

There are no extra bundle fields: the five metric definitions are sets/functions and the static definitions are the listed universal test conditions. `pending_decisions.md`, R13, permits keeping continuity outside the static predicates. The functions in the present solution conclusions are Lipschitz, so that convention does not weaken the intended meaning here.

## Source against note; note against Lean

The five numbered note items correspond to the seven declarations at `lean/PDEBase/HamiltonJacobi/MaximalSubsolutionExamples.lean:237,249,258,270,280,309,339`. The zero-family and zero-level membership results express existence constructively, rather than merely infimum-of-levels≤0. The value at zero is exactly zero. Nonnegativity is asserted for every spatial x under BUC. The negation is of the global supersolution predicate, which is stronger than saying it is not a solution. The positive direction concludes the global conjunction of both viscosity inequalities. Finally the iff has no hypothesis fixing V(0) in advance: it assumes only boundedness, uniform continuity and nonnegativity, then concludes solution iff V(0)=0.

All requested challenge signatures agree with production. Domain is `Set.univ`, not the punctured space. The potential has the correct minus sign and the equation is at level zero; the ignored scalar u-value in F correctly represents an equation with no zero-order term. `Bornology.IsBounded (range V)` is exactly boundedness of a real-valued function on the whole state space, not boundedness only on compact sets. No Lipschitz or differentiability hypothesis on V is added. The note accurately says the elementary zero-family/zero-level/zero-vertex statements need only V≥0. Their weaker hypotheses are valid extensions in the same Euclidean setting under plan.md section 14; the proof below verifies them.

## Independent proof and quantifiers

For v=0 the only supergradient is zero, so H(x,Dv)=-V(x)≤0. This is a global Lipschitz subsolution, proving the two membership conclusions with K=0. Every normalized difference v(0)-v(0) is zero, and the family is nonempty; its supremum at zero is exactly zero without requiring any boundedness or continuity of V. This explains the weaker assumptions of these three targets.

If 0≤V≤M, any subsolution gradient satisfies norm(p)≤V(x)≤M. Thus all members of the family are M-Lipschitz and all normalized differences at x are bounded in absolute value by M norm(x). The supremum is genuine and includes the value zero from the constant competitor, yielding m₀≥0. BUC of V makes H a continuous, uniformly coercive static Hamiltonian: on each momentum ball it is bounded and uniformly continuous, and infₓ(norm(p)-V(x))≥norm(p)-M→∞. No extra coercivity hypothesis is smuggled into the theorem; it is derived from V.

The finite envelope is a global subsolution and a supersolution off zero by the maximal-envelope/Perron argument. If V(0)>0, the constant test zero touches m₀ from below at its minimum at zero. The supersolution test would give 0≤-V(0), a contradiction. If V(0)=0, at zero every lower test has an arbitrary gradient p and the required inequality is simply 0≤norm(p), true for every p. This joins the punctured supersolution with the global subsolution. Nonnegativity of V(0) makes V(0)≠0 equivalent to V(0)>0, proving the iff.

This is the same mathematical mechanism as Tran's proposition. The positive-direction proof does not need Tran's stronger differentiability-at-the-vertex argument or integration of an a.e. gradient along a specific ray. It proves exactly the test inequality needed at the vertex. All quantifiers are global in x and all nonnegative BUC potentials are covered. There are no constants or optimizing witnesses in the final iff. The auxiliary bound M and derived Lipschitz constant depend only on the chosen global bound for V, and not on x or a member of the subsolution family. A zero-function witness is explicit; no arbitrary choice of a maximizing subsolution enters the formula.

## Definition checks and nonvacuity

The definitions in `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean` really are the normalized supremum over all globally Lipschitz subsolutions, with vertex zero. Body PASS, carrier PASS under the hypotheses where finite values are compared away from zero, representative independence PASS for pointwise continuous functions, characterization PASS, arbitrary-choice check PASS. At zero even an unbounded V causes no supremum problem, because the defining image is exactly {0}. Away from zero the BUC hypotheses provide M and the common bound, so no comparison relies on a zero fallback for an unbounded set. The zero-membership targets do not take a supremum at all.

The definitions in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` test the correct Fréchet super/subdifferentials with ≤0/≥0 and define solution as their conjunction. Body PASS, carrier PASS, representative independence PASS on the pointwise functions used, characterization PASS with their supplied continuity, arbitrary-choice check PASS. On the open set univ relative differentials agree with ambient ones. There is no evaluation of `fderiv` at a nonsmooth candidate; viscosity tests are not identified with its possibly junk derivative. These definitions do not hide a proposition with no arguments.

For V≡0, m₀≡0, so the positive branch and iff have real instances. For V≡1, m₀(x)=norm(x); it solves the eikonal equation off zero and fails the global supersolution test at zero. Thus the obstruction is not vacuous and the distinction between global and punctured solutions is essential. The same positive/negative distinction holds in dimension zero: the only gradient is zero, the normalized supremum is zero, and the global equation is -V(0)=0. The underlying space is not empty. These examples agree with the Lean norm-Hamiltonian results and the source's own examples; no additional files were created to instantiate them.

No integral, division, or extended-real conversion occurs in these seven conclusions. Compact-support density, L∞-duality and weak compactness of L¹ are irrelevant; the target space and norm are explicitly Euclidean. The targets are readable and include the full proposition, not merely a one-direction lemma.

## Mechanical checks

`mfg.py coherence` printed no statement-specific or nullary-Prop warning for this note. Its only failure was the stale ledger, with a separate global notice of 457 upstream declarations without notes; I changed neither. The full local definition closure and the three main theorem proof bodies were inspected. The challenge is independent of production and imports the specification. Textual signature comparison agrees for every requested target. No fresh build, kernel replay or challenge receipt is claimed. The actual source proposition, proof, example and canonical bibliography key were checked. The final comparison check is `mfg.py audit-form`.

Validation result: `mfg.py audit-form` accepted this comparison (PASS). Only the six requested comparison files were modified; no audit record or git write was made.
