# Fidelity comparison: Sup-Convolution-Of-Viscosity-Subsolution

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-sup-convolution.tex:115–144`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Example F.3: H:Rⁿ×Rⁿ→R is continuous; u is bounded USC with M>0 bounding its displayed L∞ norm (pointwise bound used in Proposition F.2); u is a viscosity subsolution of H(x,Du)≤0 on all Rⁿ. For every ε>0 put δ=2√(Mε). The sup convolution is a subsolution of H(x+εDu^ε,Du^ε)≤0 and |Du^ε|≤δ/ε, is globally Lipschitz with that constant, and is a subsolution for H̃(x,p)=min_{|z|≤δ}H(x+z,p). The minimum exists by compactness and continuity. Bounds depend only on M,ε, not H,x or a test function.

Verdict: PASS

The four targets faithfully state the shifted subsolution property, the quantitative gradient bound, global Lipschitz regularity, and the perturbed-Hamiltonian subsolution property. The continuity hypothesis is retained exactly where the real infimum needs it.

## Source against note; note against Lean

Compared `lean/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean:59`, `:76`, `:95` and `:217` with all four targets in `Challenges/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean`. The signatures agree. The note makes the dropped hypotheses explicit: H need not be continuous for the shift result; the gradient and Lipschitz conclusions need no PDE assumption on u at all. These are valid strengthenings, not extra premises or weakened conclusions. Part 4 assumes joint continuity of H and the original subsolution condition.

The source's L∞ notation is interpreted as a pointwise bound, as the note explicitly says and as Definition F.1 and the proof of Proposition F.2 use. This is not an inference that a USC function with an essential bound obeys that bound at every point: a positive spike at a singleton refutes that inference. With M taken as an actual bound on the bounded function of F.1, the stated estimates and proof agree. M=0 is also admitted correctly, forcing u=0. From any bound one obtains M≥0 by evaluating at zero.

The static viscosity predicate is unpacked in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73`: for every x in the domain and every relative Fréchet supergradient p, the Hamiltonian inequality holds. On `Set.univ` the relative differential is precisely the ambient differential used by the source. Continuity is kept outside that predicate; here USC is explicitly assumed, as Example F.3 requires, and the sup convolution is in fact continuous by the Lipschitz conclusion. No weaker a.e. PDE has been substituted.

## Binder and definition inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, in each theorem | standing |
| `ε : ℝ`, in each theorem | source |
| `M : ℝ`, in each theorem | source |
| `hε : 0 < ε`, in each theorem | source |
| `H : Rⁿ → Rⁿ → ℝ`, shift and minimum theorems | source |
| `u : Rⁿ → ℝ`, in each theorem | source |
| `husc : UpperSemicontinuous u` | source |
| `hbound`, the pointwise absolute bound | standing |
| Universal point `y` in `hbound` | source |
| `hsub`, the original static subsolution, in shift and minimum theorems | source |
| `hH_cont : Continuous (Function.uncurry H)`, minimum theorem | source |
| Predicate binder `x` in the original and resulting subsolution statements | source |
| Predicate membership `x ∈ Set.univ` | typing |
| Predicate binder `p` in those subsolution statements | source |
| Predicate hypothesis `p ∈ frechetSuperdiffWithin univ u x` (or for the convolution) | source |
| Differential parameter `η : ℝ` | source |
| Differential premise `0 < η` | source |
| Differential point `y` in the neighbourhood of x | source |
| Differential local upper affine bound with error η‖y−x‖ | source |
| Supremum index `y` in `quadraticSupConvolution` | source |
| Minimum index `z` | source |
| Minimum constraint `‖z‖ ≤ 2√(Mε)` | source |
| Ignored scalar argument of the Hamiltonian lambda | typing |
| Nonnegativity proof in the NNReal Lipschitz constant | typing |
| Universal pair of spatial points in `LipschitzWith` | source |

No project-defined bundle hides additional premises. The relative-supergradient definition uses the neighbourhood filter and the inequality u(y)≤u(x)+p·(y−x)+η‖y−x‖ for every η>0. This is the genuine local Fréchet differential, not a global supporting-plane condition and not an assumed regularization result.

## Independent checks of the strengthenings

For ε>0 and bounded u the convolution is finite. USC and the coercive quadratic penalty give a maximizing y at each x; the bounds give ‖y−x‖≤δ. For a supergradient p of the convolution, comparing with the quadratic branch through that maximizing y gives p=(y−x)/ε, and shifting the comparison transfers p to a supergradient of u at y=x+εp. Applying the original PDE inequality there gives the shifted result without needing continuity of H. The same maximizing-point estimate gives ‖p‖≤2√(M/ε)=δ/ε independently of H.

For Lipschitz regularity one can avoid relying on an empty superdifferential at nonsmooth points. Comparing the maximizing quadratic at x with its value at x+h yields a one-sided difference estimate with linear term at most (δ/ε)‖h‖ and error ‖h‖²/(2ε). Repeat with x and x+h exchanged. Divide a segment into N equal pieces and sum these estimates; the quadratic errors tend to zero as N tends to infinity. The result is the exact global Lipschitz bound δ/ε, with no hidden PDE or smoothness premise.

For the minimum result, εp lies in the closed ball of radius δ. Hence the minimum is at most H(x+εp,p)≤0. Joint continuity supplies a continuous function of z on that compact nonempty ball for every fixed x,p. Its image is nonempty and bounded below and the infimum is attained. This validates use of real `sInf` in place of a minimum; without continuity or another lower-bound condition, that totalized operation would need separate protection.

## Vacuity, junk values, dependencies and readability

Take u=0, M=0, ε=1 and H(x,p)=‖p‖. The assumptions hold, the convolution is zero, δ=0, and the perturbed-Hamiltonian ball is the singleton {0}. Thus zero radius and zero Lipschitz constant are meaningful endpoints, not empty-set conventions. The zero-dimensional Euclidean case similarly reduces to a singleton.

For every targeted theorem ε is strictly positive, M/ε and Mε are nonnegative, and the supremum family is nonempty and bounded above. No unbounded real supremum or zero-division fallback is used. The minimum has the compactness safeguards just proved. These targets do not use the unrestricted inf/sup identity whose prose interpretation is defective in `Quadratic-Sup-Convolution-Properties`; their guarded mathematical statements remain valid independently of that issue.

The constants δ and δ/ε depend only on M,ε, not on H, x, u beyond its bound, or a test gradient. H̃ depends on H,M,ε, and its minimizing z may depend on x,p; no single z is incorrectly required to work everywhere. There is no integral, choice-dependent witness or unspecified derivative. The Euclidean target supports the needed compactness. The compact-support, scalar L∞-duality and weak L¹-compactness traps are absent. Each conclusion is the corresponding full claim of Example F.3, including the norm and global Lipschitz bounds.

## Mechanical checks

`mfg.py coherence` emitted no statement warnings, including no argument-free `Prop` warning. It reported only an out-of-date `docs/ledger.csv` (1445 notes, one problem), plus an aggregate upstream-note count. No records were rewritten and no new compilation is claimed. No other auditor's comparison was read. The form is checked with `mfg.py audit-form`.
