# Fidelity comparison: Action-Inequality-Lipschitz-Curves

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter-convextorus.tex:629–638, 741–789, 1384–1448. Standing Tonelli assumption: H is C^2 on T^n times R^n and some theta>0 bounds its p-Hessian between theta I and theta^{-1} I everywhere; L is its Legendre transform. Fix arbitrary p in R^n and a Lipschitz periodic v. Lemma 6.14 gives the action bound for a cell solution, and Remark 6.15 expressly extends it to subsolutions. For every T>0 and every Lipschitz lifted curve gamma on [-T,0], the integral of L(gamma,gamma prime)+Hbar(p) is at least p dot (gamma(0)-gamma(-T))+v(gamma(0))-v(gamma(-T)). The slope p and level Hbar(p) are fixed before the curve is universally quantified. Curves on the torus are interpreted by lifts for the displacement. Their a.e. derivatives are bounded, so the continuous finite Lagrangian is integrable along every such curve. The integrability fact is implicit in the source, rather than a separately numbered theorem.

## Binders and hypotheses

Rows apply to each named target in which the binder occurs. Nested rows expand the predicates rather than adding assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | ruled (plan.md section 14, The setting; proof sketch below) |
| `hH_bdd` (uniform boundedness on each momentum slab) | ruled (plan.md section 14, The setting; proof sketch below) |
| `R : ℝ` in `hH_bdd` | ruled (plan.md section 14, The setting; proof sketch below) |
| `0 < R` in `hH_bdd` | ruled (plan.md section 14, The setting; proof sketch below) |
| Bound `M : ℝ` existentially chosen after R in `hH_bdd` | ruled (plan.md section 14, The setting; proof sketch below) |
| `x : ℝⁿ` universally quantified after the bound | ruled (plan.md section 14, The setting; proof sketch below) |
| `q : ℝⁿ` universally quantified after the bound | ruled (plan.md section 14, The setting; proof sketch below) |
| `‖q‖ < R` in `hH_bdd` | ruled (plan.md section 14, The setting; proof sketch below) |
| `hH_uc` (uniform continuity on each open momentum slab) | ruled (plan.md section 14, The setting; proof sketch below) |
| `R : ℝ` in `hH_uc` | ruled (plan.md section 14, The setting; proof sketch below) |
| `0 < R` in `hH_uc` | ruled (plan.md section 14, The setting; proof sketch below) |
| `hH_conv : ∀ x, ConvexOn ℝ univ (H x)` | standing |
| `x` in `hH_conv` | standing |
| `hH_sup` (uniform superlinearity) | ruled (plan.md section 14, The setting; proof sketch below) |
| Slope `L : ℝ` (named `K` in the integrability target) | ruled (plan.md section 14, The setting; proof sketch below) |
| Radius `R : ℝ` existentially chosen after that slope | ruled (plan.md section 14, The setting; proof sketch below) |
| `x` in `hH_sup` | ruled (plan.md section 14, The setting; proof sketch below) |
| `q` in `hH_sup` | ruled (plan.md section 14, The setting; proof sketch below) |
| `R ≤ ‖q‖` in `hH_sup` | ruled (plan.md section 14, The setting; proof sketch below) |
| `p : ℝⁿ` (action and equivalence targets) | source |
| `c : ℝ` replacing the effective level | ruled (plan.md section 14, The setting; proof sketch below) |
| `K : NNReal` bounding the Lipschitz constant of v | typing |
| `v : ℝⁿ → ℝ` | ruled (plan.md section 14, The setting; proof sketch below) |
| `hv : LipschitzWith K v` | source |
| `T : ℝ` | source |
| `hT : 0 < T` | source |
| `M : NNReal` bounding the Lipschitz constant of the curve | typing |
| `γ : ℝ → ℝⁿ` with relevant domain [-T,0] | ruled (plan.md section 14, The setting; proof sketch below) |
| `hγ : LipschitzOnWith M γ (Icc (-T) 0)` | source |
| Static subsolution tests: each `x ∈ univ` | source |
| Static subsolution tests: each jet `q ∈ frechetSuperdiffWithin univ v x` | source |
| Superdifferential test `ε : ℝ` | standing |
| Superdifferential test `0 < ε` | standing |
| Nearby `y` in the eventual superdifferential inequality | standing |
| Legendre supremum momentum variable | source |
| Time integration variable `t : ℝ` | typing |
| `hsub` (action target only): viscosity subsolution at level c | ruled (plan.md section 14, The setting; proof sketch below) |

## Source against note; note against Lean

Verdict: PASS

The note accurately discloses the changes from periodic C² Tonelli data to a Euclidean Hamiltonian bounded and uniformly continuous on momentum slabs, convex and uniformly superlinear. Those are weaker requirements, not concealed restrictions. The arbitrary level c and nonperiodic Lipschitz v are explicit. Section 14 permits this concrete Euclidean generalization for the identified action/weak KAM use; the independent proof below checks it. `docs/TRAN2021_PLAN.md:428` also explicitly records the arbitrary-level formulation.

The integrability and action signatures at `lean/PDEBase/HamiltonJacobi/ActionInequality.lean:264` and `:310` agree with `Challenges/PDEBase/HamiltonJacobi/ActionInequality.lean:31` and `:54`. Integrability has no v, K, p or subsolution premise; these rows apply only to the action target. The momentum p is added to Dv with a plus sign; the endpoint increment is γ(0)−γ(−T); integration proceeds from −T to 0 with L+c. The inequality direction is correct. The source's continuous past curve may be restricted to this interval, and every interval-Lipschitz curve extends constantly past its endpoints with a finite Lipschitz constant. Thus the total-function representation imposes no extra curve hypothesis.

## Independent proof of the generalized claims

First, the source's assumptions imply these hypotheses: periodic C² functions and their first derivatives are bounded on every compact momentum slab, hence the lifted H is bounded and uniformly continuous there. The positive Hessian lower bound gives H(x,q)≥a‖q‖²−C for some a>0 uniform in x (absorb the bounded linear term at zero into a smaller quadratic coefficient). Hence uniform superlinearity follows.

For a velocity bound B, choose the superlinearity slope B+1. Outside a single sufficiently large momentum ball, q·w−H(x,q)≤−‖q‖ for all x and ‖w‖≤B. Enlarge that ball until this is below the competitor at q=0, using the uniform bound on H(x,0). The supremum defining L is therefore over one compact momentum ball, uniformly in x and bounded w. H's slab continuity gives continuity of L, and the slab bound gives a uniform finite bound for L on bounded velocity slabs. Along γ, its derivative is measurable and has norm at most M almost everywhere; composition with continuous L is measurable, and bounded on a finite measure interval. Adding c preserves integrability.

Set u(x)=p·x+v(x), or equivalently shift H to H(x,p+q)−c. For Lipschitz v and convex H, the viscosity and a.e. inequalities agree. Mollification gives smooth v_ε, with ‖Dv_ε‖≤Lip(v) and H(x,p+Dv_ε(x))≤c+ω(ε), uniformly in x. Here the slab radius must exceed ‖p‖+Lip(v), not merely Lip(v); the Lean proof correctly applies slab continuity to the shifted Hamiltonian. The note's shorthand proof idea should be read with this shift. Jensen's inequality supplies the convexity step. Fenchel's inequality gives (p+Dv_ε(γ))·γ′≤L(γ,γ′)+c+ω(ε). The fundamental theorem along the Lipschitz curve and ε→0 give the result since the Lipschitz mollifications converge uniformly even when v is unbounded. This proof avoids pulling back a spatial null set along γ, which need not preserve null sets.

All bounds and mollifier radii may depend on H, p, c and Lip(v), and the integrated error is Tω(ε). They disappear from the conclusion. There is no hidden constant allowed to depend on γ in place of the universal curve claim. c is fixed independently of the curve. The bounds in `hH_bdd` and `hH_sup` are chosen before x and q, so uniformity in space is genuine.
## Definitions, nonvacuity, junk values and readability

Body verdict: PASS on the stated domain. `lagrangianOfHamiltonian` at `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31` is the EReal Fenchel supremum followed by `toReal`; `AnalysisBase.Convex.conjugate` at `lean/AnalysisBase/Spec/Convex/Basic.lean:35` is the genuine supremum. The inner-product argument is symmetric over ℝ, so the order of the two vectors is harmless. The preceding compact-ball argument bounds the supremum above, while q=0 supplies a finite lower bound. Thus neither infinity is passed to `toReal`. Carrier verdict: PASS here; the transform is genuinely real-valued under these hypotheses, without claiming that it is so for arbitrary H.

Representative independence: PASS. H,v and γ are pointwise functions, and only the restriction of γ to [-T,0] matters almost everywhere; external values can affect endpoint derivatives only on a null set. Characterization verdict: PASS. The subsolution predicate in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73` tests every Fréchet superjet, matching source Definitions 1.7 and 1.9 (`chapter1-HJ.tex:392` and `:475`). Continuity is outside that predicate but follows here from Lipschitz continuity. The relative superjet reduces to the ordinary one on univ; its epsilon-neighbourhood condition is equivalent to the source limsup condition. Choice verdict: PASS. No chosen minimizer or fallback enters the theorem; `gradient` and `deriv` are genuine at almost every point by finite-dimensional Rademacher. Possible zero values on nondifferentiability sets do not change the a.e. claim or the action integral. The separate integrability theorem prevents the zero fallback for a nonintegrable Bochner integral.

For n≥1, H(x,q)=‖q‖²/2, p=0, c=0, v=0 satisfies all premises, and any finite-interval Lipschitz γ is allowed. The action is ∫‖γ′‖²/2≥0. Omitting the subsolution condition would fail for v(x)=2x₁ and γ(t)=t e₁ on [-1,0]: the endpoint increment is 2 but the action is 1/2. Thus the subsolution premise has real content. K=0 and M=0 include constant functions and constant paths. In n=0, Euclidean space is a singleton, L=−H at its only point and the action assertion reduces correctly to H≤c. T>0 is the source's range; at T=0 both sides of the action inequality are zero. No exponent endpoint has been suppressed. All hypotheses are standard analytic conditions and no theorem is smuggled into a bundle.


## Mechanical checks and scope

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365`. The source LaTeX files used above match their SHA-256 entries in `paper_registry/inventory/Tran2021-sources.sha256`; locators refer to the author’s source, as specified in `paper_registry/Tran2021.toml`.

The existing export was checked current against this tree. Its challenge checks record PASS for every target of this note; no new compilation or kernel replay was run for this audit. `mfg.py coherence` reported no statement-specific warnings and the same `disguised_theorems` check on these declarations' exported closures returned none. The command did report an out-of-date `docs/ledger.csv` and the project-wide count of 459 upstream declarations lacking notes. Those are bookkeeping findings, not extra premises or a mathematical refutation; no ledger was changed.

The compact-support/density, scalar-dual identification, and weak compactness of L¹ traps do not occur in these targets. Every differentiation or Rademacher argument used here takes place in finite-dimensional real Euclidean spaces; the bounded-continuous-function spaces, where used, have their standard complete uniform norm. There is no unsupported Banach-valued differentiation claim. Source files were read independently, and no other system's comparison of this note was consulted. This comparison changes no statement or audit record. The completed file is checked with `mfg.py audit-form`.
