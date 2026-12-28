# Codex fidelity comparison

## Source premises reconstructed before opening the note or Lean

The source is Tran, *Hamilton--Jacobi Equations: Theory and Applications* (2021),
`literature/books/Tran2021/chapter2-HJ.tex`, section “Legendre's transform”.
Its equation `Legendre transform H` at lines 464–472 fixes a finite dimensional
Euclidean space R^n and a real-valued Hamiltonian H(x,p). H is C^1 jointly,
bounded and uniformly continuous on R^n times every positive-radius momentum
ball, convex in p for every x, and superlinear uniformly in x: for every real
threshold A there is a momentum radius, independent of x, beyond which
H(x,p)/|p| exceeds A. The chapter's standing convention (line 17) is convexity
in momentum. The source explicitly says at lines 529–530 that C^1 can be
omitted from the duality theorem; the later remark explains using a convex
subgradient instead. Quantifiers over x, p and v range over all of R^n.

The theorem at lines 520–527 asserts that L is finite, convex and superlinear
in v, and that sup_v (p dot v - L(x,v)) = H(x,p), for every x and p. The proof
at lines 545–562 explicitly states that the superlinear conclusion is uniform
in x. Its threshold radius may depend on H and the threshold, but not x or v.
Finiteness/attainment at a fixed (x,v) may depend on both x and v. No regularity
or minimizer property of L is an additional premise.

## Verdict and scope

Verdict: PASS

The four statements give the source's pointwise convex duality under weaker,
sufficient hypotheses. The source proof's additional uniform-in-x growth
assertion is supplied by the linked `Lagrangian-Inherited-Properties` result,
not by a pointwise `Superlinear` predicate alone. The explicit statement in
this note correctly fixes x. I read no other system's comparison before
writing this one.

## Binder table

Here `E` denotes `EuclideanSpace ℝ (Fin n)`. `eq_iSup`, `convexOn`,
`superlinear`, and `biconjugate` abbreviate the four full declaration names
listed in the note, only within this table.

| Binder or hypothesis | Classification |
|---|---|
| `eq_iSup`: `n : ℕ` | standing |
| `eq_iSup`: `H : E → E → ℝ` | source |
| `eq_iSup`: `x : E` | source |
| `eq_iSup`: `hconv : ConvexOn ℝ Set.univ (H x)` | source |
| `eq_iSup`: `hsup : Superlinear (H x)` | source |
| `eq_iSup`: `v : E` | source |
| `eq_iSup`: supremum index `p : E` | source |
| `convexOn`: `n : ℕ` | standing |
| `convexOn`: `H : E → E → ℝ` | source |
| `convexOn`: `x : E` | source |
| `convexOn`: `hconv : ConvexOn ℝ Set.univ (H x)` | source |
| `convexOn`: `hsup : Superlinear (H x)` | source |
| `superlinear`: `n : ℕ` | standing |
| `superlinear`: `H : E → E → ℝ` | source |
| `superlinear`: `x : E` | source |
| `superlinear`: `hconv : ConvexOn ℝ Set.univ (H x)` | source |
| `superlinear`: `hsup : Superlinear (H x)` | source |
| `biconjugate`: `n : ℕ` | standing |
| `biconjugate`: `H : E → E → ℝ` | source |
| `biconjugate`: `x : E` | source |
| `biconjugate`: `hconv : ConvexOn ℝ Set.univ (H x)` | source |
| `biconjugate`: `hsup : Superlinear (H x)` | source |
| `biconjugate`: `p : E` | source |
| Dependency `Superlinear`: dimension parameter `n` | standing |
| Dependency `Superlinear`: function `L : E → ℝ`, here H(x,.) or its conjugate | source |
| Dependency `Superlinear`: `q : E` in `L q / ‖q‖` tending to infinity in norm | source |
| Dependency `lagrangianOfHamiltonian`: `n : ℕ` | standing |
| Dependency `lagrangianOfHamiltonian`: real Hamiltonian argument H (or L in the second conjugate) | source |
| Dependency `lagrangianOfHamiltonian`: position x | source |
| Dependency `lagrangianOfHamiltonian`: velocity argument v (or p in the second conjugate) | source |
| Dependency `conjugate`: carrier E | typing |
| Dependency `conjugate`: `NormedAddCommGroup E` | typing |
| Dependency `conjugate`: `NormedSpace ℝ E` | typing |
| Dependency `conjugate`: extended-real input function f, a real coercion here | typing |
| Dependency `conjugate`: continuous linear functional, `innerSL ℝ v` here | typing |
| Dependency `conjugate`: supremum index in E | source |

No project-defined structure bundle supplies hidden fields: `Superlinear`,
`lagrangianOfHamiltonian` and `conjugate` are the only project-defined
predicates/functions determining these statements. `ConvexOn` is Mathlib's
ordinary inequality for all two domain points and nonnegative real weights
summing to one; `Set.univ` imposes no domain exclusion. `Superlinear` is
`Tendsto (fun q => L q / ‖q‖) (comap norm atTop) atTop`, at
`lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean:40`.

## Source against note

The bibliography key resolves at `bibliography/mfgv10_nn.bib:16356`, and the
citation to Theorem 2.16 resolves to the actual theorem at
`literature/books/Tran2021/chapter2-HJ.tex:520`. The note correctly describes
finiteness, convexity, superlinear growth, and biconjugation. It explicitly
reports the removal of joint C^1, BUC, and uniformity hypotheses. C^1 is also
explicitly removable in the source. The fact that a finite convex function on
all of R^n is continuous prevents its removal from creating an l.s.c. gap.

The fixed-x generalization is legitimate within the concrete Euclidean and
convex-analysis setting of `plan.md` section 14. My independent proof sketch
is as follows. Write f=H(x,.). Finite convexity makes f continuous. For fixed
v, Cauchy–Schwarz and superlinearity give
`p · v - f(p) ≤ |p| (|v| - f(p)/|p|) → -infinity`; thus it attains a maximum.
The supremum of its affine-in-v terms is convex. For any A>0 and nonzero v,
testing at `p=A v/|v|` gives `f*(v) ≥ A|v| - M_A`, where M_A is the finite
maximum of f on the radius-A sphere. Hence f* is superlinear. Finally a
supporting linear functional to f at p gives the reverse Fenchel inequality
at that p; together with `f(p)+f*(v) ≥ p·v` this gives f**=f. The argument
uses no information about other x and is useful for the pointwise duality
step of the Cauchy viscosity formula.

There is an important dependence distinction: the note's pointwise theorem
does not by itself prove uniform superlinearity in x. Its fidelity phrase
“full statement ... applied at each x” is accurate for the listed pointwise
conclusions, but should not be read as an implication from pointwise to
uniform growth. Under the source's full hypotheses, the uniform conclusion
is precisely `lagrangianOfHamiltonian_uniform_superlinear` and
`lagrangianOfHamiltonian_tendsto_iInf_div_norm` in the same challenge, assigned
to `Lagrangian-Inherited-Properties`. Thus the source property has not been
silently replaced by pointwise growth in the project's coverage.

## Note against Lean and challenge

The four solution signatures are at
`lean/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean:78`, `:95`, `:105`
and `:115`. Their challenge counterparts are at
`Challenges/PDEBase/HamiltonJacobi/LagrangianOfHamiltonian.lean:29`, `:40`,
`:50` and `:60`; text inspection finds the same parameters, premises and
conclusions. The challenge imports the shared Spec definitions, never the
solution module. The JSON target list contains all four names. No compilation
or comparator execution is claimed in this fidelity audit.

The note's first item also says the family is bounded above, whereas the
first public theorem's conclusion is only a real-supremum identity. That
extra assertion is warranted, not a hidden assumed premise: the private
maximum lemma at line 41 explicitly returns a maximizing p and upper bound,
and the proof at lines 78–90 constructs `BddAbove` before using `le_ciSup`.
Therefore this equality does not exploit two junk zeros. The double
`lagrangianOfHamiltonian` in the fourth target is exactly the source's second
conjugate, rather than a renamed unrelated function. Convexity and
superlinearity of L, already among the four targets, ensure its second
conjugate is finite as well.

## Constants, witnesses, and adverse cases

There are no externally fixed constants or supplied optimizers in the
conclusions. For the pointwise superlinearity statement, each threshold A
admits a radius depending on H, the fixed x and A; that dependence matches the
pointwise result. The maximum proving finiteness may depend on H,x,v. Nothing
requires choosing one optimizer uniformly. Under the full uniform source
hypotheses, the separate uniform theorems remove x from the radius dependence.

The hypotheses are satisfiable by H(x,p)=|p|^2/2, and more generally by a
quadratic plus any finite potential at the fixed x. At n=0 there is one point;
L=-H and L*=H, convexity is trivial, and the filter for norm tending to infinity
is empty. Superlinearity is vacuous only on this explicitly allowed degenerate
dimension, while the supremum and duality assertions remain correct.
For positive dimensions the quadratic gives a nonvacuous growth witness.

`toReal` is used only after a finite maximum is justified. The genuine
supremum has a finite lower bound from p=0, so it cannot be minus infinity.
Division by zero in `Superlinear` is irrelevant: the filter is eventually
`‖q‖ ≥ 1`, and only positive norms enter its asymptotic assertions. No `fderiv`,
integral, compact support, L-infinity duality, or bounded-L1 compactness premise
appears. StrongDual is the ordinary finite dimensional continuous real dual.
These are the actual finite duality statements, not lemmas assuming their
conclusions. No hypothesis is an opaque argument-free proposition.

The audit's `mfg.py coherence` run printed no statement-specific warnings.
Its only global problem was `docs/ledger.csv is out of date`, with an
informational upstream-coverage count. No global coherence pass is claimed,
and no records were changed. The comparison is validated with `mfg.py audit-form`.
