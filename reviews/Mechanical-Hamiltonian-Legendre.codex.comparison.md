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

The classical mechanics example at lines 504–514 fixes
H(x,p) = |p|^2/2 + V(x) and concludes L(x,v) = |v|^2/2 - V(x),
and H** = H, for every x,p,v. Its displayed completion of the square is
pointwise in x and needs only that V(x) be a real number. The preceding
example (lines 475–483) assumes V bounded uniformly continuous for the
Hamiltonian's analytic setting. Any removal of regularity from this algebraic
identity must be explicit and justified by the same completion of the square.
The maximizing momentum is p=v and the maximizing velocity in the second
conjugate is v=p; these depend only on the evaluation point, not on a choice
of representative or optimizer supplied as a hypothesis.

## Verdict and source check

Verdict: PASS

Both mechanical examples are captured, with the correct signs of the
potential and the correct factor one half. The suprema are genuine attained
suprema for every finite V(x). I read no other system's comparison before
writing this one.

The note additionally cites Example 2.1. I checked that source passage at
`literature/books/Tran2021/chapter2-HJ.tex:31`: it sets mass equal to one and
prints `H(x,p)=sup_q (p·q - |q|^2/2 + V(x))`. It states no condition on V.
Example 2.15 at `chapter2-HJ.tex:504` gives both the conjugate formula and the
biconjugate observation. These citations resolve to the note's key at
`bibliography/mfgv10_nn.bib:16356`. The misprint register contains no relevant
entry. Although the Legendre section has stronger standing analytic
hypotheses, they are unnecessary for the algebraic formulas and Example 2.1
already provides the arbitrary-potential setting.

## Binder table

Let E denote `EuclideanSpace ℝ (Fin n)`. The three short prefixes below refer
to the exact three declaration names listed in the note.

| Binder or hypothesis | Classification |
|---|---|
| `mechanicalHamiltonian_eq_iSup`: `n : ℕ` | standing |
| `mechanicalHamiltonian_eq_iSup`: `V : E → ℝ` | source |
| `mechanicalHamiltonian_eq_iSup`: `x : E` | source |
| `mechanicalHamiltonian_eq_iSup`: `p : E` | source |
| `mechanicalHamiltonian_eq_iSup`: supremum index `q : E` | source |
| `lagrangianOfHamiltonian_mechanical`: `n : ℕ` | standing |
| `lagrangianOfHamiltonian_mechanical`: `V : E → ℝ` | source |
| `lagrangianOfHamiltonian_mechanical`: `x : E` | source |
| `lagrangianOfHamiltonian_mechanical`: `v : E` | source |
| `lagrangianOfHamiltonian_mechanical`: `y : E` in the Hamiltonian lambda | source |
| `lagrangianOfHamiltonian_mechanical`: `p : E` in the Hamiltonian lambda | source |
| `lagrangianOfHamiltonian_mechanical_biconjugate`: `n : ℕ` | standing |
| `lagrangianOfHamiltonian_mechanical_biconjugate`: `V : E → ℝ` | source |
| `lagrangianOfHamiltonian_mechanical_biconjugate`: `x : E` | source |
| `lagrangianOfHamiltonian_mechanical_biconjugate`: `p : E` | source |
| `lagrangianOfHamiltonian_mechanical_biconjugate`: `y : E` in the Hamiltonian lambda | source |
| `lagrangianOfHamiltonian_mechanical_biconjugate`: `q : E` in the Hamiltonian lambda | source |
| Dependency `lagrangianOfHamiltonian`: dimension n | standing |
| Dependency `lagrangianOfHamiltonian`: Hamiltonian H, instantiated to the quadratic or its conjugate | source |
| Dependency `lagrangianOfHamiltonian`: position x | source |
| Dependency `lagrangianOfHamiltonian`: velocity argument | source |
| Dependency `conjugate`: carrier E | typing |
| Dependency `conjugate`: `NormedAddCommGroup E` | typing |
| Dependency `conjugate`: `NormedSpace ℝ E` | typing |
| Dependency `conjugate`: extended-real function f, a real coercion here | typing |
| Dependency `conjugate`: continuous functional argument, the inner product with the velocity | typing |
| Dependency `conjugate`: supremum index in E | source |

There is no mathematical premise to classify as excess, and no project
structure/bundle with additional fields. The instances are the canonical
Euclidean ones. The nested transform uses the very same definition as the
first transform; no opaque involution is assumed.

## Source against note and note against Lean

The note distinguishes the Hamiltonian supremum representation, the first
conjugate, and the second conjugate. This exactly matches the two examples.
The arbitrary-function V binder does not replace V by a constant globally:
at each fixed x, its real value is constant only with respect to the variable
of maximization. In particular the sign is +V in H and -V in L.

The three solution declarations are at
`lean/PDEBase/HamiltonJacobi/MechanicalHamiltonian.lean:56`, `:81` and `:110`;
the challenge declarations at
`Challenges/PDEBase/HamiltonJacobi/MechanicalHamiltonian.lean:29`, `:40` and
`:51` have the same binders and conclusions. The challenge imports the
Lagrangian Spec, not the proof module, and its JSON target list includes all
three names. This was a source-level signature check, not a new build or
kernel/comparator run.

The note describes boundedness and the genuine supremum although item one
has only the supremum equality as its formal conclusion. This is justified
by the supplied bound in its proof at line 60 and by the following independent
calculation, rather than by Lean's total real supremum convention.

## Independent proof and dependencies of witnesses

For any p,q in E,
`p·q - |q|^2/2 = |p|^2/2 - |q-p|^2/2 ≤ |p|^2/2`,
with equality at q=p. Adding V(x) proves the first identity and an explicit
upper bound. Replacing p by v and subtracting V(x) gives a finite attained
conjugate with value `|v|^2/2 - V(x)`. Applying the same argument to the
potential -V gives the second conjugate `|p|^2/2 + V(x)`. This independently
justifies removing any regularity standing assumptions from the example;
no derivative, continuity, coercivity-in-x, or bound on V is used. This is
also the precise Euclidean use supported by `plan.md` section 14.

The first supremum's maximizer q=p depends only on the given momentum. The
conjugate's maximizer is p=v and the double conjugate's maximizer is v=p.
The upper bounds depend on the evaluation vector and V(x), exactly as in the
source. There are no existential constants with a hidden dependence on the
variable of maximization, and no unproved optimizer premise.

## Vacuity, definitions, junk values, and known traps

These are unconditional identities for arbitrary real V; V=0 is a concrete
witness. They also hold when n=0, since the sole vector is zero and the two
successive transform values are -V(0) and V(0). No premise becomes
contradictory and no empty supremum occurs: E always contains zero.

Unfolding `lagrangianOfHamiltonian` gives the EReal Fenchel supremum followed
by `toReal`; unfolding `AnalysisBase.Convex.conjugate` gives exactly the
inner-product-minus-function family. The square completion bounds the family
above and exhibits equality, so neither +infinity nor -infinity can occur.
The proof of `lagrangianOfHamiltonian_mechanical` first establishes the
EReal equality to the finite real value, then uses `EReal.toReal_coe`.
Thus `toReal`'s infinity fallback and the real supremum's unbounded fallback
are unavailable here. There is no choice-dependent value, quotient
representative, or differential expression. The only division is by the
nonzero real constant 2.

No compact-support, L-infinity-duality, weak-L1-compactness, or missing
vector-target hypothesis occurs. The underlying finite dimensional real
inner-product space is exactly the source space. These three conclusions are
the examples' actual formulas, not weaker claims assuming duality or
finiteness. The mathematical statement and the signatures are readable.

The audit's `mfg.py coherence` run emitted no warning for these statements.
It reported the unrelated global problem that `docs/ledger.csv` is out of
date and an informational upstream-coverage count. No argument-free Prop
premise occurs in the inspected closure. No global coherence pass or compiled
check is claimed, and no audit records were written. The comparison is
validated with `mfg.py audit-form`.
