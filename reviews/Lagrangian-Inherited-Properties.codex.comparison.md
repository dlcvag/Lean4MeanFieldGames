# Fidelity comparison: Lagrangian inherited properties

## Source reconstruction, written before reading the note or Lean

Source: `literature/books/Tran2021/chapter2-HJ.tex:688–740`, the lemma
“Properties of L,” under `optimal control L` at lines 651–659, with the
Legendre transform defined at lines 488–492 and its uniform superlinearity
proved at lines 545–563. Bibliography key
`tranHamiltonJacobiEquationsTheory2021` resolves to Hung Vinh Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (2021). The local
source is the author's LaTeX, as described by `paper_registry/Tran2021.toml`.

Before inspecting the formalization, the source data and quantifiers are:

- Fix a finite Euclidean dimension n and a real Hamiltonian
  H : R^n × R^n → R. It is C² jointly, bounded and uniformly continuous
  on R^n × B(0,R) for every R > 0, and convex in its second variable at
  every position x.
- Superlinearity is uniform in x: for each real slope A there is a radius
  K, independent of x and p, beyond which H(x,p)/|p| ≥ A.
- Define L(x,v) = sup_p (p·v − H(x,p)), with all momenta p in R^n.
  Superlinearity and continuity ensure this is a finite real value.
- For every R > 0, L is bounded and uniformly continuous on
  R^n × B(0,R). The bound and modulus may depend on H, n and R, but
  not on x or v within that set.
- For every x, v ↦ L(x,v) is convex; its superlinearity is uniform in x:
  for each real slope A there is a radius K independent of x and v
  such that |v| ≥ K implies L(x,v) ≥ A|v|. Equivalently the infimum over
  x of L(x,v)/|v| tends to +∞ as |v| tends to infinity.
- There is one C > 0, depending on H and n alone, such that for every x
  and every ξ in the viscosity subdifferential D⁻_v L(x,0), |ξ| ≤ C.
  Convexity makes this exactly the supporting-hyperplane subgradient:
  for every v, L(x,v) ≥ L(x,0) + ξ·v. The printed proof uses the bound
  on the unit velocity ball, independently of x and ξ.
- No C² regularity of L is a premise or needed conclusion of this lemma.
  The subsequent remark claiming that regularity is separate from it.

## Verdict

Verdict: PASS

All six theorems express the corresponding parts of Lemma 2.20, with genuinely
weaker regularity premises, and the note accurately separates the conclusions
and their hypotheses. Convexity is supplied by the explicitly linked
`Legendre-Transform-Duality` note. No additional assumption is smuggled into a
bundle. The strengthening is valid by the independent argument below.

## Source against note; note against Lean

The note's source locations agree with the local LaTeX: the lemma is at
`literature/books/Tran2021/chapter2-HJ.tex:711`, with the uniform subgradient
bound at line 721 and its proof at line 728. Its standing Hamiltonian hypotheses
are displayed at lines 653–660 and repeated at lines 697–702. The note does
not import the subsequent incorrect assertion that C² regularity of H alone
makes L C². That assertion is unnecessary here: for example H(p)=p⁴ has a
conjugate proportional to |v|^(4/3), which is not C² at zero.

The note drops C² everywhere and drops uniform continuity only from the five
conclusions that do not need it. Those are weakenings of premises, not
restrictions excluding source cases. Convexity of a finite function on the
whole finite-dimensional space already supplies continuity in momentum, enough
for maximizers. The hypotheses, conclusions and quantifier order in the note
match the following declarations of
`lean/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean`:

| Declaration suffix | Production line | Challenge line | Content |
|---|---:|---:|---|
| `bounded_on_ball` | 187 | 72 | One bound for all positions and velocities in each open ball |
| `uniformContinuousOn_ball` | 223 | 85 | Uniform continuity on the full position–velocity product |
| `uniform_superlinear` | 285 | 101 | One threshold for every slope, uniform in position |
| `tendsto_iInf_div_norm` | 318 | 112 | The source's infimum-over-position limit |
| `subdifferential_zero_bounded` | 341 | 125 | Uniform operator-norm bound for supporting functionals |
| `subgradient_zero_bounded` | 395 | 141 | Uniform Euclidean bound for supporting vectors |

Here every suffix follows `lagrangianOfHamiltonian_`, and the challenge is
`Challenges/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean`. Each displayed
signature agrees with the corresponding challenge; the challenge imports only
Mathlib and specification modules, not its solution. This was a textual fidelity
check, not a new build or kernel replay.

## Binder and hypothesis table

Rows shared by several targets apply separately to every listed occurrence.
Nested quantifiers are included so that uniformity can be checked without
opening the Lean. There is no project-defined structure in these signatures.
The project predicates and definitions used transitively are unpacked below.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, in all six targets, finite Euclidean dimension (including n=0) | ruled (plan.md section 14, explicit Euclidean setting; zero-dimensional case verified below) |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, in all six | source |
| `hH_bdd`, uniform boundedness on every positive momentum ball, in all six | source |
| `hH_bdd.R : ℝ`, arbitrary ball radius | source |
| `hH_bdd` premise `0 < R` | source |
| `hH_bdd.M : ℝ`, existential absolute bound before position and momentum | source |
| `hH_bdd.x`, every position | source |
| `hH_bdd.p`, every momentum | source |
| `hH_bdd` premise `‖p‖ < R` | source |
| `hH_conv`, convexity on the entire momentum space, in all six | source |
| `hH_conv.x`, every position independently | source |
| `hH_sup`, quantified uniform superlinearity, in all six | source |
| `hH_sup.K : ℝ`, every real slope | source |
| `hH_sup.R : ℝ`, existential threshold before x and p | source |
| `hH_sup.x`, every position | source |
| `hH_sup.p`, every momentum | source |
| `hH_sup` premise `R ≤ ‖p‖` | source |
| `hH_uc`, only in `uniformContinuousOn_ball` | source |
| `hH_uc.R : ℝ`, every radius | source |
| `hH_uc` premise `0 < R` | source |
| Target radius `{R : ℝ}`, in `bounded_on_ball` and `uniformContinuousOn_ball` | source |
| `hR : 0 < R`, in those two targets | source |
| Boundedness conclusion `∃ M : ℝ`, before all x and v | source |
| Boundedness conclusion `∀ x`, every position | source |
| Boundedness conclusion `∀ v`, every velocity | source |
| Boundedness conclusion premise `‖v‖ < R` | source |
| Uniform-continuity conclusion: every ε : ℝ | source |
| Uniform-continuity conclusion: `0 < ε` | source |
| Uniform-continuity conclusion: one δ : ℝ before both product points | source |
| Uniform-continuity conclusion: `0 < δ` | source |
| Uniform-continuity conclusion: first product point (x,v) | source |
| Uniform-continuity conclusion: first point belongs to `univ ×ˢ ball 0 R` | source |
| Uniform-continuity conclusion: second product point (y,w) | source |
| Uniform-continuity conclusion: second point belongs to `univ ×ˢ ball 0 R` | source |
| Uniform-continuity conclusion: distance between the points is less than δ | source |
| Uniform-superlinearity conclusion `∀ K : ℝ` | source |
| Uniform-superlinearity conclusion `∃ R : ℝ`, before x and v | source |
| Uniform-superlinearity conclusion `∀ x` | source |
| Uniform-superlinearity conclusion `∀ v` | source |
| Uniform-superlinearity conclusion premise `R ≤ ‖v‖` | source |
| Limit conclusion lambda `v`, tending to infinity in norm | source |
| Limit conclusion infimum binder `x`, over all positions | source |
| Each subgradient conclusion `∃ C : ℝ` | source |
| Each subgradient conclusion `0 < C` | source |
| Each subgradient conclusion `∀ x`, after C | source |
| Functional conclusion `φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))` | typing |
| Functional conclusion membership `φ ∈ subdifferential (↑(L x)) 0` | source |
| Vector conclusion `ξ : EuclideanSpace ℝ (Fin n)` | source |
| Vector conclusion supporting inequality hypothesis | source |
| Supporting inequality `∀ v`, every velocity, with `L(x,0)+⟪ξ,v⟫ ≤ L(x,v)` | source |
| `lagrangianOfHamiltonian` dimension n | standing |
| `lagrangianOfHamiltonian` parameter H | source |
| `lagrangianOfHamiltonian` fixed position x | source |
| `lagrangianOfHamiltonian` tested velocity v | source |
| `conjugate` carrier E, specialized to the same Euclidean space | typing |
| `conjugate` instance `NormedAddCommGroup E` | typing |
| `conjugate` instance `NormedSpace ℝ E` | typing |
| `conjugate` function argument `p ↦ (H x p : EReal)` | source |
| `conjugate` dual argument `innerSL ℝ v` | typing |
| `conjugate` supremum binder p, every momentum | source |
| `subdifferential` carrier E, specialized to the same Euclidean space | typing |
| `subdifferential` instance `NormedAddCommGroup E` | typing |
| `subdifferential` instance `NormedSpace ℝ E` | typing |
| `subdifferential` function argument `v ↦ (L x v : EReal)` | source |
| `subdifferential` base point 0 | source |
| `subdifferential` member p, here the functional φ | typing |
| `subdifferential` condition `f 0 ≠ ⊥` | typing |
| `subdifferential` condition `f 0 ≠ ⊤` | typing |
| `subdifferential` condition `∀ y, f 0 + (φ (y - 0) : EReal) ≤ f y` | source |
| Supporting-function inequality variable y, every point of the velocity space | source |

The functional carrier is not an extra mathematical hypothesis: Euclidean
Riesz identification sends ξ to v ↦ ⟪ξ,v⟫ isometrically and onto the real
continuous dual. Thus the two final statements have the same geometric content.
No arbitrary Banach dual or assertion about the dual of L∞ is involved.

## Independent proof and dependence of constants

Fix an output velocity radius r>0. Boundedness at momentum zero gives one
M₀≥0 with |H(x,0)|≤M₀ for all x. Uniform superlinearity at slope r+1
implies that, for sufficiently large |p| and every |v|<r,
p·v−H(x,p)≤−|p|. Beyond a radius also larger than M₀+1 this is strictly
less than the candidate −H(x,0). Convex finite H(x,·) is continuous, so
maximization reduces to a compact momentum ball of radius r′ independent of x
and v. The maximizer argument remains valid with no differentiability of H.

The uniform bound on H on a slightly larger momentum ball gives an upper
bound r′r+M′ on L; the p=0 competitor gives the lower bound −M₀. Hence the
absolute bound depends on H,n,r only. If H is uniformly continuous on that
ball, comparison using the maximizers at either point gives
|L(x,v)−L(y,w)| ≤ r′|v−w| + ω(|x−y|), where ω is a uniform modulus of H
on the momentum ball. This gives a δ depending on H,n,r,ε, never on the
particular product points. It also explains why the product topology and
open-ball domain in the Lean are the correct ones.

For any requested slope K, put A=max(K,0)+1. Choose a common bound B≥0 on
H(x,p) for |p|<A+1. For v≠0 test with p=A v/|v|, which lies strictly
inside this ball. Then L(x,v)≥A|v|−B≥K|v| for |v|≥max(1,B).
Thus the output threshold depends on H,n,K only, uniformly in x and direction
of v. The note's informal choice p=K v/|v| in its proof idea should be read
with a larger positive slope, as here; the formal theorem and proof make this
slack explicit. The open-ball boundary causes no loss.

For every fixed nonzero v, the p=0 competitor also supplies the uniform lower
bound −M₀/|v| for L(x,v)/|v|, and x=0 supplies a finite member. Hence the
real infimum is genuine. Dividing the previous inequality only when |v|≥1
shows the exact limit in the fourth theorem. The source's uniform-infimum
form for H and the quantified premise are equivalent by the same argument,
using boundedness on momentum balls to ensure each fixed-p infimum is finite.

Finally bound |L(x,v)| by M on the open ball of radius 2. A subgradient
satisfies ξ·w≤L(x,w)−L(x,0)≤2M for every unit w. Applying the same bound
to −w bounds the absolute value of each supporting functional there. Thus
C=2M+1>0 bounds every vector or functional norm, independently of x, ξ and φ.
The source's Fréchet subgradient agrees with this global supporting inequality:
apply its local inequality along t v and combine with convexity, then let
positive t tend to zero; the converse follows directly from the global
inequality. This does not require L to be differentiable.

For n=0, the space has one point, L(0,0)=−H(0,0), all linear functionals
and vectors are zero, and both growth assertions have an empty tail. The
boundedness, continuity and subgradient assertions still hold. This is the
harmless degenerate Euclidean endpoint permitted by plan.md section 14,
not an empty-domain device used to establish the positive-dimensional claims.

## Definitions, vacuity, junk values and remaining checks

The definition in
`lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31` takes
`EReal.toReal` of the conjugate defined in
`lean/AnalysisBase/Spec/Convex/Basic.lean:35`. The latter is exactly the
supremum of the affine payoffs. The helper
`exists_lagrangianOfHamiltonian_maximizer` at production line 41 identifies
this extended-real conjugate with a finite attained value before converting
it to a real. Thus the formalization does not exploit `toReal (+∞)=0`.
Without these assumptions, H=0 and v≠0 would indeed produce this unwanted
fallback; that example is excluded by uniform superlinearity in n>0.

For the definitions used here, the separate checks are: **body PASS** (the
conjugate is the stated supremum and the subdifferential is the supporting
inequality); **carrier/type PASS** (finite-dimensional real Euclidean vectors
and their isometric real dual); **representative independence PASS** (ordinary
pointwise functions, no quotient representatives); **characterization PASS on
the theorem's hypotheses** (attained finite conjugate and convex subgradients,
not just compatible predicates); **arbitrary choice PASS** (no chosen maximizer
occurs in the definitions and all suprema have their unique mathematical
values). `EReal` coercions of L at the base point are finite automatically,
so the two finiteness conjuncts of `subdifferential` cannot hide a hypothesis.

A nonvacuous instance in every positive dimension is H(x,p)=|p|², independent
of x, with L(x,v)=|v|²/4. On the momentum ball take bound R²; uniform
continuity follows from | |p|²−|q|² |≤2R|p−q|; convexity and uniform
superlinearity are immediate. The unique subgradient at zero is zero, so
the final implication is exercised by an actual member. All constants above
can be chosen explicitly in this example.

There is no integral, derivative or unguarded normalization in any conclusion.
The only division, by |v| in the limit, is used on tails with |v|≥1; its
formal value at zero is irrelevant. Real conditional infima and extended-real
suprema have their necessary lower/upper bounds as verified above. The
statements use neither compact support on a restricted measure nor weak
compactness inferred from L¹ bounds. The finite-dimensional vector setting
supplies precisely the continuity and compactness used. All six targets are
substantive conclusions, and together with the explicitly linked convexity
theorem they recover the entire lemma; no uniform-in-position claim has been
replaced with a pointwise one.

`mfg.py coherence` printed no warning for any of these declarations and no
argument-free Prop warning. It exited with the pre-existing report that
`docs/ledger.csv` is out of date and noted 436 upstream declarations without
notes. Those global reports were not repaired. Inspection of the project
statement definitions found no argument-free proposition or hidden theorem
assumption. No production or challenge file, note, ledger, audit record or
source was changed, and no other system's comparison was consulted.

Validation: `mfg.py audit-form` was run on this comparison after writing it;
the final form check passed.
