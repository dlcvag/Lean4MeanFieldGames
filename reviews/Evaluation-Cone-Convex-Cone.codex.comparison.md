# Fidelity comparison: Evaluation-Cone-Convex-Cone

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter-convextorus.tex:107–128, Lemma 6.2. Fix n, h>0, lambda>0 and z in T^n. For every continuous phi on T^n times the closed h-ball, use H_phi=max(p dot v-phi). F_lambda is the set of continuous viscosity-subsolution pairs (phi,u). G_{z,lambda} is all functions phi-lambda*u(z) for such pairs. It contains zero and is closed under addition and multiplication by all nonnegative real scalars. No particular background L is fixed in this definition.

## Binders and hypotheses

Rows apply to each named target in which the binder occurs. Nested rows expand the predicates rather than adding assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `h : ℝ` | standing |
| `hh : 0 < h` | standing |
| `lam : ℝ` | source |
| `_hlam : 0 < lam` | source |
| `z : ℝⁿ` representing the torus evaluation point | standing |
| `φ : ℝⁿ × ℝⁿ → ℝ` in `evalSet` and cone witnesses | ruled (plan.md section 14, The setting; proof sketch below) |
| `u : ℝⁿ → ℝ` in `evalSet` and cone witnesses | source |
| `IsPeriodicContinuousOnBall.continuity`: `ContinuousOn φ (univ ×ˢ closedBall 0 h)` | source |
| `IsPeriodicContinuousOnBall.periodicity`: each velocity slice is integer-periodic | standing |
| Velocity `v : ℝⁿ` in that periodicity condition | source |
| `v ∈ closedBall 0 h` in that condition | source |
| Lattice vector `k : Fin n → ℤ` in `IsPeriodic` | standing |
| Base point `x : ℝⁿ` in `IsPeriodic` | standing |
| Coordinate `i : Fin n` in the lattice vector | typing |
| `evalSet` conjunct: `Continuous u` | source |
| `evalSet` conjunct: `IsPeriodic u` | standing |
| `evalSet` conjunct: viscosity subsolution of `lam*u+Hφ ≤ 0` | source |
| Subsolution test point `y : ℝⁿ` | source |
| `y ∈ univ` in subsolution tests | typing |
| Superjet vector `q : ℝⁿ` | source |
| Membership `q ∈ frechetSuperdiffWithin univ u y` | source |
| Superjet tolerance `ε : ℝ` | standing |
| Superjet tolerance hypothesis `0 < ε` | standing |
| Nearby point in the eventual superjet inequality | standing |
| Velocity `v` under the `evalHamiltonian` supremum | source |
| Restriction `‖v‖ ≤ h` under that supremum | source |
| Two elements in the definition of convexity | source |
| First element belongs to the specified set | source |
| Second element belongs to the specified set | source |
| First weight `a : ℝ` | source |
| Second weight `b : ℝ` | source |
| `0 ≤ a` | source |
| `0 ≤ b` | source |
| `a + b = 1` | source |
| Scalar `s : ℝ` in the conclusion | source |
| `0 ≤ s` in the conclusion | source |
| Cost `f` in the conclusion | source |
| `f` belongs to the cone | source |
| Cone witness equality `f = φ − lam * u z` | source |

## Source against note; note against Lean

Verdict: PASS

`lean/PDEBase/HamiltonJacobi/EvaluationCones.lean:605` and `Challenges/PDEBase/HamiltonJacobi/EvaluationCones.lean:41` assert precisely the three properties printed in the note: convexity, zero membership and closure under every nonnegative scalar. Together these give the convex cone with vertex zero of Lemma 6.2. The fixed point z and positive discount have the source's quantifier order. In particular, “cone” is not being used to mean only convexity, and zero is not lost through a strict positivity restriction on the scaling factor.

## Definition checks and independence of the extension

The definitions are in `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean:41`–`:98`. Body verdict: PASS on the specified domain. `evalHamiltonian` is the supremum of p·v−φ(y,v) over the closed h-ball. For h>0 the ball is nonempty and compact, and membership requires continuity there, so this is a finite attained maximum. `evalSet` separately requires cost continuity and periodicity, u continuity and periodicity, and the full viscosity inequality. `evalCone` is the image under (φ,u)↦φ−λu(z); `evalSetZero` sets λ=0 and `evalConeZero` existentially projects out u. There is no omitted conjunct in those definitions.

Carrier verdict: PASS with the note's explicit convention. Costs are total real functions on ℝⁿ×ℝⁿ, with regularity required only on the closed velocity strip. The source's carrier is continuous functions on the compact torus cylinder. Restriction followed by descent to the torus is a surjective linear map from the formal carrier to that source space: any source cost lifts and can be extended arbitrarily outside the strip. Membership in F and G depends only on that restriction. Thus the formal sets are preimages of the source sets, and their convexity/cone assertions have exactly the same mathematical content. The extra unrestricted values do not restrict any source cost.

Representative independence verdict: PASS for these properties. Costs agreeing on the strip give identical Hφ. Changing an extension outside the strip preserves membership (use the same u and adjust φ outside the strip); integer translations of a lift leave all relevant data unchanged. In the discounted cone u(z) is invariant under an integer change of representative z. Characterization verdict: PASS. These are the exact subsolution sets and their evaluation images after restriction, not merely subsets with smooth witnesses. Choice verdict: PASS. No extension is selected inside a definition, and no `Classical.choose` affects a cost or the set. The supremum's junk value is excluded by positive h and continuous admissible costs.

`IsStaticViscositySubsolution` uses all superjets at all points in univ, and its missing internal continuity is supplied explicitly by `evalSet`. The epsilon form of `frechetSuperdiffWithin` agrees on univ with Tran's Definitions 1.7 and 1.9 (`chapter1-HJ.tex:392` and `:475`). No boundary testing convention or zero derivative changes this meaning.
## Independent argument, witnesses and strength

For each admissible φ, periodic continuity bounds φ on the cell times the ball, so Hφ(y,q)≥h‖q‖−C. A continuous periodic viscosity subsolution u is consequently Lipschitz, and the convex-Hamiltonian a.e./viscosity equivalence applies. At almost every common differentiability point of u₁,u₂ and every admissible velocity w,

`(a Du₁+b Du₂)·w − (aφ₁+bφ₂)(y,w) ≤ a Hφ₁(y,Du₁)+b Hφ₂(y,Du₂)`.

Taking the supremum in w and adding λ(au₁+bu₂) proves the a.e. inequality for the convex combination. It is Lipschitz, hence a viscosity subsolution. Continuity and periodicity are preserved. This proves the full F convexity, not just midpoint convexity. The argument also validates the lift/extension carrier used here under plan.md section 14.

The zero pair is admissible because H₀(y,0)=0. For s>0, scaling u and φ scales every superjet and the Hamiltonian at the scaled momentum; for s=0 use the zero pair directly. Taking the evaluation image gives convexity, zero membership and nonnegative scaling of G. Convexity and scaling imply closure under addition: multiply the midpoint by two. Setting λ=0 gives the cell statement and eliminates dependence on z. All combination witnesses depend only on the original witnesses and weights; there is no universal choice of subsolution assumed.

There are many admissible costs: φ≥0 on the strip with u=0 works for λ=0 and every positive λ. Taking h=1 (and λ=1 for the discounted statement) is a concrete nonempty parameter regime. The cell cone excludes the constant −1: any continuous periodic u has a maximum, the zero superjet is available there, and H_{−1}(y,0)=1 contradicts the subsolution inequality. The discounted cone likewise excludes constant −1: its representation would give φ=−1+λu(z), and at a maximum of u the required inequality becomes 1+λ(max u−u(z))≤0. These checks show that convexity is asserted for meaningful nonempty proper sets, not an empty or universal predicate. The same reasoning covers n=0, where the spaces reduce to a point and the sets become elementary half-spaces.

These are exactly the source's structural lemmas, not substitutes for Theorems 6.3 or 6.6, which are not claimed here. The zero scalar is explicitly included; negative scalar closure is not claimed. There are no integrals or divisions in the target and no vector-space or compactness hypothesis concealed in a project bundle.


## Mechanical checks and scope

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365`. The source LaTeX files used above match their SHA-256 entries in `paper_registry/inventory/Tran2021-sources.sha256`; locators refer to the author’s source, as specified in `paper_registry/Tran2021.toml`.

The existing export was checked current against this tree. Its challenge checks record PASS for every target of this note; no new compilation or kernel replay was run for this audit. `mfg.py coherence` reported no statement-specific warnings and the same `disguised_theorems` check on these declarations' exported closures returned none. The command did report an out-of-date `docs/ledger.csv` and the project-wide count of 459 upstream declarations lacking notes. Those are bookkeeping findings, not extra premises or a mathematical refutation; no ledger was changed.

The compact-support/density, scalar-dual identification, and weak compactness of L¹ traps do not occur in these targets. Every differentiation or Rademacher argument used here takes place in finite-dimensional real Euclidean spaces; the bounded-continuous-function spaces, where used, have their standard complete uniform norm. There is no unsupported Banach-valued differentiation claim. Source files were read independently, and no other system's comparison of this note was consulted. This comparison changes no statement or audit record. The completed file is checked with `mfg.py audit-form`.
