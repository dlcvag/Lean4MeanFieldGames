# Fidelity comparison for `Control-Hamiltonian-Properties`

## Source premises and quantifiers

I read the author's Chapter 2 LaTeX before the note or Lean. Its SHA-256 agrees with the `chapter2-HJ.tex` entry in `paper_registry/inventory/Tran2021-sources.sha256:16`.

Fix a Euclidean state and momentum space $\mathbb R^n$ and a compact metric control space $V$. A control value is understood to exist so that the section's constant controls and real-valued supremum make sense. The source fixes jointly continuous maps $b\colon\mathbb R^n\times V\to\mathbb R^n$ and $f\colon\mathbb R^n\times V\to\mathbb R$. Each is globally bounded and spatially Lipschitz uniformly over $V$, with positive real bounds. One can take the maximum of the bounds to use a single constant. The section's measurable control paths and positive discount pertain to the trajectory and the value function. The theorem about $H$ uses its pointwise supremum over control values. `literature/books/Tran2021/chapter2-HJ.tex:43–72,108–135,144–153`.

With $H(x,p)=\sup_{v\in V}(-b(x,v)\cdot p-f(x,v))$, part (a) gives joint continuity and convexity in $p$ for each fixed $x$. The chapter assumes convexity of its Hamiltonians in general, and this theorem derives it from the supremum of affine functions. Part (b) places one existential $C>0$ after the data and before the universal $x,y,p,q\in\mathbb R^n$. Its two conclusions are $|H(x,p)-H(x,q)|\le C|p-q|$ and $|H(x,p)-H(y,p)|\le C(1+|p|)|x-y|$. The proof gives the simultaneous estimate $|H(x,p)-H(y,q)|\le C(1+|p|)|x-y|+C|p-q|$ using any common positive bound for the drift size and spatial Lipschitz constants of the drift and cost. The cost bound also ensures finiteness of the supremum. No point, momentum or individual control may affect the estimate's constant. `literature/books/Tran2021/chapter2-HJ.tex:14–24,165–195`.

## Binders and hypotheses

The following rows apply to all five theorems. Every occurrence of `controlHamiltonian` has the same `n`, `V`, `b`, `f` and relevant evaluation points. This imported definition introduces only its supremum index `v : V`. There are no project bundle fields. The generated `Nonempty` instance argument represents the existence of one control value and doesn't fix any value used in the supremum. `lean/PDEBase/Spec/Control/ControlHamiltonian.lean:29–33`, `lean/PDEBase/Control/ControlHamiltonian.lean:102–108,130–139,166–172,188–197,204–211`.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean dimension | source (`chapter2-HJ.tex:16–18,168–174`) |
| `V : Type*`, an index type with no topology required | ruled (section 14 of `plan.md:1024–1039`, see proof below) |
| `[Nonempty V]`, at least one control value | standing (`chapter2-HJ.tex:53,150–153,401`) |
| `b`, Euclidean drift on the state and control product | source (`chapter2-HJ.tex:54–62`) |
| `f`, real cost on the state and control product | source (`chapter2-HJ.tex:114–122`) |
| `C_b : ℝ`, uniform drift bound | ruled (separate bounds under section 14 of `plan.md:1024–1039`, see proof below) |
| `C_f : ℝ`, uniform cost bound | ruled (separate bounds under section 14 of `plan.md:1024–1039`, see proof below) |
| `hb_bound`, for every state `x` and control value `v`, the norm of `b x v` is at most `C_b` | standing (`chapter2-HJ.tex:58`) |
| `hb_bound` nested `x`, arbitrary state | standing (`chapter2-HJ.tex:58`) |
| `hb_bound` nested `v`, arbitrary control value | standing (`chapter2-HJ.tex:58`) |
| `hf_bound`, for every state `x` and control value `v`, the absolute value of `f x v` is at most `C_f` | standing (`chapter2-HJ.tex:118`) |
| `hf_bound` nested `x`, arbitrary state | standing (`chapter2-HJ.tex:118`) |
| `hf_bound` nested `v`, arbitrary control value | standing (`chapter2-HJ.tex:118`) |
| `v : V` in the dependent definition, index of the supremum for each evaluation | source (`chapter2-HJ.tex:152,180–181`) |

The following rows apply to continuity, the spatial estimate and the joint estimate. Convexity and the momentum estimate have only the drift and cost bounds from the first table. Spatial Lipschitz inequalities both quantify over two arbitrary states and a single arbitrary control value used at both states. `lean/PDEBase/Control/ControlHamiltonian.lean:102–108,130–139,166–172,188–197,204–211`.

| Binder or hypothesis | Classification |
|---|---|
| `L_b : ℝ`, uniform spatial Lipschitz coefficient of `b` | ruled (separate bounds under section 14 of `plan.md:1024–1039`, see proof below) |
| `L_f : ℝ`, uniform spatial Lipschitz coefficient of `f` | ruled (separate bounds under section 14 of `plan.md:1024–1039`, see proof below) |
| `hb_lip`, the difference of `b` at any two states with the same control is bounded by `L_b` times the state distance | standing (`chapter2-HJ.tex:59`) |
| `hb_lip` nested `x`, first arbitrary state | standing (`chapter2-HJ.tex:59`) |
| `hb_lip` nested `z`, second arbitrary state | standing (`chapter2-HJ.tex:59`) |
| `hb_lip` nested `v`, arbitrary common control value | standing (`chapter2-HJ.tex:59`) |
| `hf_lip`, the difference of `f` at any two states with the same control is bounded by `L_f` times the state distance | standing (`chapter2-HJ.tex:119`) |
| `hf_lip` nested `x`, first arbitrary state | standing (`chapter2-HJ.tex:119`) |
| `hf_lip` nested `z`, second arbitrary state | standing (`chapter2-HJ.tex:119`) |
| `hf_lip` nested `v`, arbitrary common control value | standing (`chapter2-HJ.tex:119`) |

The remaining binders are the evaluation points in the corresponding theorem. In the convexity and continuity rows the displayed lambdas encode the domains quantified by Mathlib's `ConvexOn` and `Continuous`.

| Binder or hypothesis | Classification |
|---|---|
| Convexity `x`, any state | source (`chapter2-HJ.tex:168`) |
| Convexity `p`, momentum of the function on `Set.univ` | source (`chapter2-HJ.tex:168`) |
| Convexity conclusion, first arbitrary momentum in the whole space | standing (ordinary meaning of convexity at `chapter2-HJ.tex:168`) |
| Convexity conclusion, second arbitrary momentum in the whole space | standing (ordinary meaning of convexity at `chapter2-HJ.tex:168`) |
| Convexity conclusion, first real weight | standing (ordinary meaning of convexity at `chapter2-HJ.tex:168`) |
| Convexity conclusion, second real weight | standing (ordinary meaning of convexity at `chapter2-HJ.tex:168`) |
| Convexity conclusion, nonnegativity of the first weight | standing (ordinary meaning of convexity at `chapter2-HJ.tex:168`) |
| Convexity conclusion, nonnegativity of the second weight | standing (ordinary meaning of convexity at `chapter2-HJ.tex:168`) |
| Convexity conclusion, weights sum to one | standing (ordinary meaning of convexity at `chapter2-HJ.tex:168`) |
| Continuity of `Function.uncurry (controlHamiltonian b f)`, argument a pair of state and momentum | source (`chapter2-HJ.tex:168`) |
| Continuity conclusion, arbitrary open set in the real codomain whose preimage must be open | standing (ordinary meaning of continuity at `chapter2-HJ.tex:168`) |
| Momentum estimate `x`, state shared between the evaluations | source (`chapter2-HJ.tex:169–172`) |
| Momentum estimate `p`, first momentum | source (`chapter2-HJ.tex:169–172`) |
| Momentum estimate `q`, second momentum | source (`chapter2-HJ.tex:169–172`) |
| Spatial estimate `x`, first state | source (`chapter2-HJ.tex:169–174`) |
| Spatial estimate `z`, second state called `y` in the statement | source (`chapter2-HJ.tex:169–174`) |
| Spatial estimate `p`, momentum shared between the evaluations | source (`chapter2-HJ.tex:169–174`) |
| Joint estimate `x`, first state | source (`chapter2-HJ.tex:184–192`) |
| Joint estimate `z`, second state | source (`chapter2-HJ.tex:184–192`) |
| Joint estimate `p`, first momentum | source (`chapter2-HJ.tex:184–192`) |
| Joint estimate `q`, second momentum | source (`chapter2-HJ.tex:184–192`) |

## Source, note and Lean

The note discloses the weaker control assumptions and separation of constants. Its convexity conclusion uses the whole momentum space and the continuity conclusion uses the Euclidean product. The two single-variable estimates have the correct shared variable and linear factors. The joint estimate keeps the momentum norm at the first evaluation as in the source proof. The spatial and joint estimates and continuity require both uniform bounds and both Lipschitz conditions. The first item's convexity and momentum estimate require only the two uniform bounds. The five signatures match the note and corresponding challenge declarations. The JSON names precisely these five targets. `vault/PDEBase/Control/Control-Hamiltonian-Properties.md:13–24,34–41`, `lean/PDEBase/Control/ControlHamiltonian.lean:102–108,130–139,166–172,188–197,204–211`, `Challenges/PDEBase/Control/ControlHamiltonian.lean:27–89`, `Challenges/PDEBase/Control/ControlHamiltonian.json:2–10`.

The following proof checks the generalization under section 14. For each $x,p$, Cauchy–Schwarz gives $C_b\|p\|+C_f$ as an upper bound for every summand. Nonemptiness gives a finite real supremum. Each summand is affine in $p$, and its value at any convex combination is at most the same combination of the two suprema, proving convexity including both endpoints. The difference of the summands at $(x,p)$ and $(z,q)$ is bounded in absolute value by $(L_b\|p\|+L_f)\|x-z\|+C_b\|p-q\|$. This follows by adding and subtracting $b(z,v)\cdot p$ and applying Cauchy–Schwarz and the uniform bounds. A pointwise bound $D$ on both differences bounds the difference of suprema, since each summand is bounded by the other family’s supremum plus $D$ in the corresponding direction. Taking $z=x$ leaves the momentum estimate, whose direct proof only uses boundedness, and taking $q=p$ leaves the spatial estimate. With $(x,p)$ fixed the right-hand side tends to zero as $(z,q)\to(x,p)$, giving joint continuity. The argument requires no topology or continuity in the control index. It retains the Euclidean state geometry and gives the structure bounds used for the discounted control Hamiltonian. `plan.md:1024–1039`, `vault/PDEBase/Control/Control-Hamiltonian-Properties.md:26–32`, `lean/PDEBase/Control/DiscountedViscosity.lean:566–567`.

The output constants are the input bounds $C_b,L_b,L_f$ with the displayed dependence on $\|p\|$ for spatial variation. A single positive constant usable at every $x,z,p,q$ is $\max(1,C_b,L_b,L_f)$. Under the source assumptions use its common positive bound directly. The note's maximum in its displayed inequalities can be zero for zero coefficients, which preserves those inequalities. The zero-dimensional case has all spatial and momentum differences zero, so even the vacuous Lipschitz sign restrictions at that dimension cause no problem. No conclusion needs a selected maximizer, and there are no existential pointwise witnesses hidden in any estimate. The five declarations together give all of Theorem 2.4, including a joint estimate from the proof. `literature/books/Tran2021/chapter2-HJ.tex:165–195`, `vault/PDEBase/Control/Control-Hamiltonian-Properties.md:15–24,38–41`.

## Vacuity and conventions

With $n=1$ and one control value, take $b=1$, $f=0$, $C_b=1$, and $C_f=L_b=L_f=0$. The assumptions hold, $H(x,p)=-p$, and the momentum bound can be equality at distinct momenta. All targets exclude the empty index and the established upper bound excludes the real supremum's unbounded fallback. `lean/PDEBase/Control/ControlHamiltonian.lean:37–55,102–108,130–139,166–172,188–197,204–211`, `.lake/packages/mathlib/Mathlib/Algebra/Order/Archimedean/Real/Basic.lean:114–125`.

No integral, division or derivative is used. All bounds and continuity have their ordinary pointwise meanings. The vector target uses the real Euclidean norm and inner product. Compact-support density, functional duality and weak compactness are absent. Each assumption is expressible as an ordinary norm bound or a uniform spatial Lipschitz estimate on the stated drift or cost.

## Checks

`mfg.py coherence` reported no statement warnings for this comparison when run against the current exports. It exited with a stale `docs/ledger.csv` and also noted globally that 436 upstream declarations lack notes. `mfg.py audit-form` accepted this comparison.

Verdict: PASS
