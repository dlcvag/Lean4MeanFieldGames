# Fidelity comparison: static viscosity comparison under a modulus

Auditor: codex (OpenAI). Date: 2026-12-09.

## Source premises, recorded before opening the note, Lean, or challenge

Source: `literature/books/Tran2021/chapter1-HJ.tex:809`, especially
lines 811-831 (static equation and comparison), 957-976 (uniqueness and
modulus replacement), and 468-489 (viscosity definitions).
The bibliography key `tranHamiltonJacobiEquationsTheory2021` names Hung Vinh
Tran, *Hamilton--Jacobi Equations: Theory and Applications* (2021).
The worktree has no local literature directory; I read the shared checkout's
copy of this same registered source, without changing it.

The domain is all of finite-dimensional Euclidean space R^n. The equation is
u(x) + H(x, Du(x)) = 0, with the coefficient of u equal to one. H maps two
Euclidean vectors to a real number. For comparison, u and v are arbitrary
bounded uniformly continuous real functions on R^n; u is a viscosity
subsolution and v a viscosity supersolution of this same equation. The
conclusion is u(x) <= v(x) for every x. For uniqueness both functions are
viscosity solutions and the conclusion is equality everywhere.

The theorem initially assumes one C > 0 bounding both spatial differences
by C(1+|p|)|x-y| and momentum differences by C|p-q|. The subsequent remark
explicitly replaces those bounds by a single modulus omega_H from
[0,infinity) to [0,infinity), tending to zero as r tends to zero:

- For every x,y,p in R^n, |H(x,p)-H(y,p)| <= omega_H((1+|p|)|x-y|).
- For every x,p,q in R^n, |H(x,p)-H(x,q)| <= omega_H(|p-q|).

The source does not impose monotonicity, concavity, differentiability, or a
Lipschitz bound on this modulus. Its values away from nonnegative radii are
irrelevant. H's continuity, standing in the general viscosity definition,
follows from these estimates and the limit at zero. No boundedness of H,
coercivity, convexity, or Lipschitz regularity of u or v is assumed here.

Viscosity sub/supersolutions use every C^1 test function touching locally
from above/below at every point, with the gradient of that test function,
or equivalently every super/subdifferential vector. Continuity of u,v is
part of the source's convention, already supplied by BUC. The conclusions
introduce no constants or selected witnesses. The same fixed H and modulus
serve all points; no modulus or assumption may be selected separately for
each test function or point.

## Verdict

Verdict: PASS

Both named theorems faithfully express the modulus extension in Remark 1.21,
with comparison as in Theorem 1.18 and uniqueness as in Corollary 1.20. The
real-valued modulus representation and the zero-dimensional endpoint are
harmless extensions, justified below. There is no extra mathematical
hypothesis, hidden assumed result, or weakened conclusion.

## Source against note, and note against Lean

The note cites the correct bibliography entry, source label and lines.
Its reference to the first "item" means the opening paragraph of the remark:
the source's subsequent numbered list starts at 2. The recorded numbering
and variable slips in `paper_registry/misprints/Tran2021.md`, rows 4 and 5,
do not affect this paragraph. No new source misprint was found.

The two bounds, their absolute values, the factor (1+norm p), the universal
quantification over positions and momenta, BUC assumptions and directions
of the viscosity inequalities agree. The theorem does not silently require
H to be globally Lipschitz, bounded, coercive, or convex. In particular it
retains the global-in-momentum condition which the source explicitly warns
is restrictive. The note correctly distinguishes this result from the
later Lipschitz-solution variants of the same remark.

I compared the declarations at
`lean/PDEBase/HamiltonJacobi/StaticComparisonModulus.lean:148` and
`lean/PDEBase/HamiltonJacobi/StaticComparisonModulus.lean:469` with both
challenge declarations and the note's prose. Their signatures agree.
`Bornology.IsBounded (Set.range u)` is a genuine two-sided bound on u;
`UniformContinuous u` is global uniform continuity. The equation is exactly
F(x,r,p)=r+H(x,p), with domain `Set.univ`. The comparison concludes an
inequality at every x; uniqueness concludes equality of functions, which
is pointwise equality by extensionality. Neither conclusion is merely
almost everywhere equality or equality up to an additive constant.

### Modulus representation and endpoints

`nhdsWithin 0 (Set.Ici 0)` includes zero, so the formal limit forces
omega(0)=0; it is stronger than a punctured right limit for an arbitrarily
assigned value at zero. The note explicitly says "limit along r >= 0",
so it describes the formal filter correctly. The source's modulus can
always be normalized to zero at zero: when either argument of omega in
the estimates is zero, the corresponding difference of H is zero.
Extending a source modulus arbitrarily to negative radii, with this
normalization, gives the formal hypothesis without losing a source H.
Conversely, replace a formal omega on nonnegative radii by max(omega,0).
This is nonnegative, tends to zero, and preserves both upper bounds.
No monotonicity is needed or printed in the source's stated definition.
Thus the change of modulus carrier does not change the admissible H.
For n >= 1, the momentum bound already forces nonnegativity at every
nonnegative radius by choosing two momenta at that distance. For n=0,
only the radius zero is used, and positive-part replacement still works.

The setting is the concrete Euclidean one prescribed by `plan.md` section
14. The only dimensional extension is n=0: the space is a singleton, every
function is constant, its only possible gradient is zero, and comparison
reduces to u(0)+H(0,0) <= 0 <= v(0)+H(0,0). No omitted positive-dimension
assumption or excluded endpoint is needed.

## Binder and hypothesis table

Rows shared by both theorems apply separately to each occurrence. Rows
marked comparison or uniqueness identify the different final hypotheses.
The definition rows expand all project-defined predicates in the exported
statement closures. There is no project structure in either closure;
`IsStaticViscositySolution` is a conjunction, whose components are listed.
The unrelated `IsCoerciveStaticHamiltonian` structure is not used.

| Binder or hypothesis | Classification |
|---|---|
| `n : Nat`, finite Euclidean dimension, including n=0 as justified above | ruled (plan.md section 14, concrete Euclidean setting and valid endpoint extension) |
| `omega : Real -> Real`, common modulus represented on all reals | ruled (plan.md section 14; carrier conversion and proof sketch in this comparison) |
| `hω`, limit zero along nonnegative radii, with zero normalization explained above | source |
| `H : R^n -> R^n -> Real` | source |
| `hHx`, the scaled spatial modulus inequality | source |
| `hHx.x`, arbitrary spatial point | source |
| `hHx.y`, arbitrary second spatial point | source |
| `hHx.p`, arbitrary momentum | source |
| `hHp`, the momentum modulus inequality | source |
| `hHp.x`, arbitrary spatial point | source |
| `hHp.p`, arbitrary first momentum | source |
| `hHp.q`, arbitrary second momentum | source |
| `u : R^n -> Real` | source |
| `v : R^n -> Real` | source |
| `hu_bdd`, bounded range of u | source |
| `hu_uc`, uniform continuity of u | source |
| `hv_bdd`, bounded range of v | source |
| `hv_uc`, uniform continuity of v | source |
| `hu_sub` in comparison, viscosity subsolution of the specified equation | source |
| `hv_sup` in comparison, viscosity supersolution of the specified equation | source |
| `x` universally quantified in comparison's conclusion | source |
| `hu_sol` in uniqueness, u is a viscosity solution | source |
| `hv_sol` in uniqueness, v is a viscosity solution | source |
| `hu_sol.1`, u satisfies the subsolution predicate | source |
| `hu_sol.2`, u satisfies the supersolution predicate | source |
| `hv_sol.1`, v satisfies the subsolution predicate | source |
| `hv_sol.2`, v satisfies the supersolution predicate | source |
| The implicit dimension parameter in each static viscosity predicate, instantiated at n | typing |
| `Ω` in each static viscosity predicate, here fixed to the whole space | source |
| `F` in each static viscosity predicate, here fixed to `(x,r,p) -> r + H x p` | source |
| `x` bound in this F, spatial argument | source |
| `r` bound in this F, scalar value argument with coefficient one | source |
| `p` bound in this F, gradient argument | source |
| `u` argument of each viscosity predicate, instantiated at u or v | source |
| `x` universally quantified inside each sub/supersolution predicate | source |
| `x ∈ Ω` inside each predicate, automatically true for the whole space | source |
| `p` universally quantified inside each sub/supersolution predicate | source |
| `p ∈ frechetSuperdiffWithin Ω u x` in each subsolution occurrence | source |
| `p ∈ frechetSubdiffWithin Ω u x` in each supersolution occurrence | source |
| `F x (u x) p ≤ 0`, subsolution test requirement | source |
| `0 ≤ F x (u x) p`, supersolution test requirement | source |
| `E : Type*` in both relative differential definitions, instantiated at R^n | typing |
| `[NormedAddCommGroup E]` in both relative differential definitions | typing |
| `[InnerProductSpace Real E]` in both relative differential definitions | typing |
| `Ω` in both relative differential definitions, instantiated at the whole space | source |
| `u` in both relative differential definitions, the tested function | source |
| `x` in both relative differential definitions, base point | source |
| `p` in each differential's set comprehension | source |
| `epsilon : Real` universally quantified in each differential | source |
| `0 < epsilon` in each differential | source |
| Eventual `y` along `nhdsWithin x Ω` in each differential | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static viscosity entry) |
| Eventual upper remainder inequality in `frechetSuperdiffWithin` | source |
| Eventual lower remainder inequality in `frechetSubdiffWithin` | source |

The last inequalities are the epsilon formulation of Definition 1.7.
For y different from x, multiply the source's quotient inequality by
norm(y-x)>0. At y=x the formal inequality is equality, so including that
point in the filter changes nothing. For the whole space the within-filter
is the ordinary neighborhood filter, with no one-sided boundary restriction.

## Definitions and interpretation

I unfolded the five definitions in
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:48`. The separate
checks below concern their use in these theorems; no assertion about an
arbitrary nonopen domain is needed.

| Definition | Body | Carrier/type | Independence of representatives | Characterization of source | Arbitrary choice |
|---|---|---|---|---|---|
| `frechetSuperdiffWithin` | PASS: upper first-order remainder for every positive tolerance | PASS: set of Euclidean vectors here | PASS: actual functions and vectors, no quotient | PASS: Definition 1.7 superdifferential on the whole space | PASS: no selected vector or fallback |
| `frechetSubdiffWithin` | PASS: lower first-order remainder with minus epsilon | PASS: set of Euclidean vectors here | PASS: no representative selection | PASS: Definition 1.7 subdifferential on the whole space | PASS: no arbitrary choice |
| `IsStaticViscositySubsolution` | PASS: tests every supergradient, with F <= 0 | PASS: proposition about u, F, and the domain | PASS: uses function values directly | PASS: Definition 1.9 with continuity supplied separately | PASS: no chosen test or gradient |
| `IsStaticViscositySupersolution` | PASS: tests every subgradient, with F >= 0 | PASS: proposition about u, F, and the domain | PASS: uses function values directly | PASS: Definition 1.9 with continuity supplied separately | PASS: no chosen test or gradient |
| `IsStaticViscositySolution` | PASS: conjunction of the preceding two tests | PASS: proposition on the same data | PASS: no quotient or representative | PASS: exactly Definition 1.9's two requirements | PASS: no choice |

Uniform continuity supplies continuity of u and v. The two Hamiltonian
bounds imply continuity of H: split a joint difference through a common
momentum, whose norm is bounded near the fixed momentum, and use the
modulus limit on the two nonnegative arguments tending to zero. Thus
continuity of F is also available. R13 deliberately leaves continuity
outside these predicates; it has not disappeared from the mathematics of
this result. The source's test-function equivalence is Theorem 1.8,
`literature/books/Tran2021/chapter1-HJ.tex:405`. These are local Fréchet
differentials, not the global supporting-plane convex subdifferential.

## Independent proof sketch and dependence of witnesses

Here is a proof of the exact generalized statement, independent of merely
trusting the Lean proof. Suppose sigma=u(z)-v(z)>0. For epsilon>0 maximize

    u(x)-v(y)-|x-y|^2/epsilon^2-epsilon(|x|^2+|y|^2).

Continuity and boundedness make this continuous function tend to minus
infinity at infinity, so it attains its maximum. Comparing to (z,z)
gives u(x_e)-v(y_e) >= sigma/2 for sufficiently small epsilon. Boundedness
gives |x_e-y_e|=O(epsilon) and
|x_e|+|y_e|=O(epsilon^(-1/2)). Comparing the maximum to (x_e,x_e), and
using uniform continuity of v, gives

    |x_e-y_e|^2/epsilon^2
      <= v(x_e)-v(y_e)
         + epsilon (|x_e|^2-|y_e|^2) -> 0.

The last penalty difference is bounded in absolute value by
 epsilon |x_e-y_e| (|x_e|+|y_e|), which tends to zero. Put
p0=2(x_e-y_e)/epsilon^2. Smooth touching tests give the supergradient
p=p0+2 epsilon x_e for u and the subgradient q=p0-2 epsilon y_e for v.
Subtracting the viscosity inequalities yields

    u(x_e)-v(y_e) <= H(y_e,q)-H(x_e,p).

Split the right side through H(y_e,p0) and H(x_e,p0). The momentum
arguments of omega are 2 epsilon |y_e| and 2 epsilon |x_e|; the spatial
argument is |x_e-y_e|+2|x_e-y_e|^2/epsilon^2. All are nonnegative and tend
to zero. Thus the right side tends to zero, contradicting sigma/2>0.
No monotonicity or sign assumption on omega is used in this argument.
Uniqueness applies comparison in both directions and takes antisymmetry.
The singleton case was checked separately above.

The final conclusions introduce no constants or existential witnesses.
Auxiliary maximizers, bounds and epsilon may depend on n, u, v, their
bounds and continuity moduli, the chosen alleged violation z and sigma,
and the supplied omega. This is purely proof-internal dependence; the
source likewise asserts no uniform estimate involving these quantities.
The result compares every pair satisfying the hypotheses for the same H.
It does not assert existence of a solution, which is a separate theorem.

## Vacuity, junk values, readability, and weak targets

A concrete nonempty instance in every dimension is H(x,p)=norm(p),
omega(r)=r, u=-1, v=1. Reverse triangle inequality gives the momentum
bound, while the spatial difference is zero. The differentials of a
constant on the whole Euclidean space contain exactly zero, so the two
viscosity tests reduce to -1<=0 and 0<=1. For uniqueness, take u=v=0
with the same H and omega. These are mathematical witnesses, not new
compiled Lean declarations. If the subsolution hypothesis is omitted,
u=1, v=0 with H=0 and omega=0 gives a false comparison, demonstrating
that the conclusion is not a tautology of boundedness and continuity.

The theorem statements and their defining predicates contain no fderiv,
integral, division, chosen maximizer, or real supremum that could collapse
to a junk value. The differentials use quantified inequalities instead
of a division at y=x. Empty differential sets at some nonsmooth points
are part of the source's definition, not a global vacuity loophole:
the proof constructs genuine test gradients at its maximizing points.
The proof's epsilon divisions have epsilon>0, and its maximizer is obtained
on a nonempty compact set with continuity explicitly proved.

All hypotheses have ordinary mathematical readings. There is no bundle
hiding comparison itself, no zero-argument proposition assumed as a
hypothesis, and no Lipschitz or differentiability restriction on solutions.
The note states the full comparison conclusion of the modulus remark,
not a special constant-solution case, a conditional maximum lemma, or a
result assuming its conclusion. The known traps about compact support
on a restricted measure, duals of L-infinity, and weak compactness in
L-one do not arise. The vector space is explicitly finite-dimensional
Euclidean; there is no uncontrolled vector-valued target.

## Mechanical checks and scope

The existing compiled export's input hash matched the current inputs
before running `mfg.py coherence`; no rebuild was needed. Coherence
printed no warning or problem for this note or its statement closure,
and no zero-argument-Prop warning. It exited with three unrelated missing
note-link problems for `Cauchy-Existence-Uniqueness-No-Structure`, plus the
project-wide notice that 426 upstream declarations lack notes. Those
messages do not add assumptions to either audited statement.

I also inspected both exported local closures: they contain precisely
the audited theorem and the viscosity/differential definitions expanded
above (plus `IsStaticViscositySolution` for uniqueness). The existing,
current challenge check records PASS for each named target. Textual
comparison independently confirmed the production and challenge
signatures. This audit did not rerun a Lean build or a kernel replay.

Only this comparison was written. No other system's comparison was read,
and no audit record or git mutation was made. Final form validation is
performed with `mfg.py audit-form`.
