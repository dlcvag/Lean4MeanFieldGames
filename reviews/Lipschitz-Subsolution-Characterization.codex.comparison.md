# Fidelity comparison: Lipschitz-Subsolution-Characterization

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter-convextorus.tex:629–638, 741–789, 1384–1448. Standing Tonelli assumption: H is C^2 on T^n times R^n and some theta>0 bounds its p-Hessian between theta I and theta^{-1} I everywhere; L is its Legendre transform. Fix arbitrary p in R^n and a Lipschitz periodic v. Lemma 6.14 gives the action bound for a cell solution, and Remark 6.15 expressly extends it to subsolutions. For every T>0 and every Lipschitz lifted curve gamma on [-T,0], the integral of L(gamma,gamma prime)+Hbar(p) is at least p dot (gamma(0)-gamma(-T))+v(gamma(0))-v(gamma(-T)). The slope p and level Hbar(p) are fixed before the curve is universally quantified. Curves on the torus are interpreted by lifts for the displacement. Their a.e. derivatives are bounded, so the continuous finite Lagrangian is integrable along every such curve. Theorem 6.27 asserts equivalence of viscosity subsolution, a.e. subsolution, and the action inequality for every such curve and T. None of the three equivalent claims is an additional premise. The source explicitly notes extension to R^n or bounded domains at lines 1386–1388.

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
| `y` in the Lebesgue-a.e. clause | source |
| Membership of `q` in the superjet in clause (i), not a global assumption | source |

## Source against note; note against Lean

Verdict: PASS

The note gives all three clauses of Theorem 6.27, and explicitly explains the generalized H assumptions, arbitrary level c and lifted Euclidean setting. In `lean/PDEBase/HamiltonJacobi/ActionInequality.lean:575` and `Challenges/PDEBase/HamiltonJacobi/ActionInequality.lean:79`, `List.TFAE` relates exactly the three printed claims. Neither a.e. inequality, viscosity condition nor action inequality is assumed as an outer premise. The curve is universally quantified inside clause (iii), after p,c,v have been fixed; its Lipschitz constant is also universally quantified. Hence this is the full characterization, not just one implication or a claim about a selected curve.

The source explicitly notes the Rⁿ version before the theorem. Section 14 authorizes this concrete generalization and `docs/TRAN2021_PLAN.md:428` records the arbitrary level. Source Tonelli data imply the listed conditions by compactness of the periodic cell on bounded momentum slabs and a quadratic lower bound obtained by absorbing the linear term into a smaller positive quadratic coefficient. There is no additional restriction on the source's data.

## Independent proof of the generalized equivalence and dependence

For (i)⇔(ii), differentiability points of a Lipschitz viscosity subsolution obey the Hamiltonian inequality; conversely mollify the a.e. inequality and use convexity in momentum, uniform continuity on a slab containing p+Dv, and stability of viscosity subsolutions under locally uniform limits. For (i)⇒(iii), the same mollification yields H(x,p+Dv_ε)≤c+ω(ε); integrate Fenchel's inequality along γ and let ε→0. This is valid along every Lipschitz curve, including curves confined to a spatial nondifferentiability set, because the chain rule is applied to smooth v_ε rather than the a.e. gradient of v.

For (iii)⇒(ii), choose any differentiability point x of v and any vector e, and apply (iii) to γ(t)=x+te. Divide by T>0. Continuity of L(x,e) gives, as T decreases to zero, p·e+Dv(x)·e≤L(x,e)+c. Supremizing over all e yields H(x,p+Dv(x))≤c by finite-dimensional convex biconjugation: H(x,·) is finite continuous convex, and its Legendre transform is finite by superlinearity. Rademacher supplies a full-measure set of such x. This proof checks the entire generalization without imposing smoothness, periodicity or a special value of c.

Uniform superlinearity and slab bounds imply a compact momentum maximization region uniformly over x and bounded velocities. L is continuous and bounded on velocity slabs; γ′ is measurable and essentially bounded, so the displayed action is integrable. The momentum radius, mollifier modulus and other proof constants depend on H,p and Lip(v), with time error Tω(ε); no such constants occur in the conclusion. No witness c or γ is chosen after the fact to make a clause true.
## Definitions, nonvacuity, junk values and readability

Body verdict: PASS on the stated domain. `lagrangianOfHamiltonian` at `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31` is the EReal Fenchel supremum followed by `toReal`; `AnalysisBase.Convex.conjugate` at `lean/AnalysisBase/Spec/Convex/Basic.lean:35` is the genuine supremum. The inner-product argument is symmetric over ℝ, so the order of the two vectors is harmless. The preceding compact-ball argument bounds the supremum above, while q=0 supplies a finite lower bound. Thus neither infinity is passed to `toReal`. Carrier verdict: PASS here; the transform is genuinely real-valued under these hypotheses, without claiming that it is so for arbitrary H.

Representative independence: PASS. H,v and γ are pointwise functions, and only the restriction of γ to [-T,0] matters almost everywhere; external values can affect endpoint derivatives only on a null set. Characterization verdict: PASS. The subsolution predicate in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73` tests every Fréchet superjet, matching source Definitions 1.7 and 1.9 (`chapter1-HJ.tex:392` and `:475`). Continuity is outside that predicate but follows here from Lipschitz continuity. The relative superjet reduces to the ordinary one on univ; its epsilon-neighbourhood condition is equivalent to the source limsup condition. Choice verdict: PASS. No chosen minimizer or fallback enters the theorem; `gradient` and `deriv` are genuine at almost every point by finite-dimensional Rademacher. Possible zero values on nondifferentiability sets do not change the a.e. claim or the action integral. The separate integrability theorem prevents the zero fallback for a nonintegrable Bochner integral.

For n≥1, H(x,q)=‖q‖²/2, p=0, c=0, v=0 satisfies all premises, and any finite-interval Lipschitz γ is allowed. The action is ∫‖γ′‖²/2≥0. Omitting the subsolution condition would fail for v(x)=2x₁ and γ(t)=t e₁ on [-1,0]: the endpoint increment is 2 but the action is 1/2. Thus the subsolution premise has real content. K=0 and M=0 include constant functions and constant paths. In n=0, Euclidean space is a singleton, L=−H at its only point and the action assertion reduces correctly to H≤c. T>0 is the source's range; at T=0 both sides of the action inequality are zero. No exponent endpoint has been suppressed. All hypotheses are standard analytic conditions and no theorem is smuggled into a bundle.

For the nontriviality test, H=‖q‖²/2, p=c=0 and v=0 make all three clauses true. With v(x)=2x₁ all three are false: H(Dv)=2 and the straight curve above violates (iii). This tests the equivalence rather than mistakenly treating a false clause as an unsatisfiable outer premise.


## Mechanical checks and scope

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365`. The source LaTeX files used above match their SHA-256 entries in `paper_registry/inventory/Tran2021-sources.sha256`; locators refer to the author’s source, as specified in `paper_registry/Tran2021.toml`.

The existing export was checked current against this tree. Its challenge checks record PASS for every target of this note; no new compilation or kernel replay was run for this audit. `mfg.py coherence` reported no statement-specific warnings and the same `disguised_theorems` check on these declarations' exported closures returned none. The command did report an out-of-date `docs/ledger.csv` and the project-wide count of 459 upstream declarations lacking notes. Those are bookkeeping findings, not extra premises or a mathematical refutation; no ledger was changed.

The compact-support/density, scalar-dual identification, and weak compactness of L¹ traps do not occur in these targets. Every differentiation or Rademacher argument used here takes place in finite-dimensional real Euclidean spaces; the bounded-continuous-function spaces, where used, have their standard complete uniform norm. There is no unsupported Banach-valued differentiation claim. Source files were read independently, and no other system's comparison of this note was consulted. This comparison changes no statement or audit record. The completed file is checked with `mfg.py audit-form`.
