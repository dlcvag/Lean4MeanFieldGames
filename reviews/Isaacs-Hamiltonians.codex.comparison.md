# Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Source: `tranHamiltonJacobiEquationsTheory2021`, the author's source in
`literature/books/Tran2021/chapter3-HJ.tex`, checked against the canonical
bibliography entry. The ignored literature folder is available in the main
checkout; references here are repository-relative. No other auditor's comparison
was read.

The chapter begins with a real Hamiltonian on R^n x R^n. In section 3.1,
A and B are compact metric control spaces, implicitly nonempty so that controls
and maxima/minima exist. Player I maximizes and player II minimizes. The vector
field f:R^n x A x B -> R^n and running payoff h:R^n x A x B -> R are jointly
continuous, uniformly bounded, and uniformly Lipschitz in x (each with some
positive bound). The bounded Lipschitz terminal payoff g and positive terminal
time T belong to the surrounding game, not the pointwise Hamiltonian formula.
For every x,p in R^n, section 3.1.3 (lines 143-150) defines
H^-(x,p)=max_a min_b (f(x,a,b) dot p+h(x,a,b)) and
H^+(x,p)=min_b max_a (f(x,a,b) dot p+h(x,a,b)).
Compactness and continuity make all four extrema attained and finite. No Isaacs
minimax equality is assumed; lower and upper Hamiltonians need not coincide.
The a.e. identification of time-dependent controls in section 3.1.1 has no role
in these instantaneous control variables.

## Binder and hypothesis inventory

Both definitions have the same signature. Each row applies separately to each
definition; there is no project-defined structure or bundle in either closure.
`E` below denotes `EuclideanSpace ℝ (Fin n)`.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension; the harmless zero-dimensional case is discussed below. |
| Universe levels of `A` and `B` | typing | No mathematical constraint on the controls. |
| `A : Type*` | source | Player I's control carrier; the note explicitly separates the total formula from the compact-control setting. |
| `B : Type*` | source | Player II's control carrier, with the same qualification. |
| `f : E → A → B → E` | source | The dynamics in curried notation. |
| `h : E → A → B → ℝ` | source | The running payoff in curried notation. |
| `x : E` | source | Arbitrary state. |
| `p : E` | source | Arbitrary covector represented by its Euclidean vector. |
| Bound variable `a : A` | source | Outer supremum for the lower Hamiltonian, inner supremum for the upper. |
| Bound variable `b : B` | source | Inner infimum for the lower Hamiltonian, outer infimum for the upper. |

Compactness, nonemptiness, continuity, boundedness and spatial Lipschitz bounds
are not hidden fields: they are absent from these definition signatures. The
note says this explicitly. The formulas are totalized definitions, not claims
that arbitrary real functions have genuine extrema. No `g`, `T`, strategy,
trajectory, measurable control, or minimax-equality hypothesis is smuggled in.

## Source against note; note against Lean

`lean/PDEBase/Spec/HamiltonJacobi/IsaacsHamiltonians.lean:38` and line 47
use exactly the displayed inner product, plus sign, and two optimization orders.
The note's Statement explicitly describes the real-valued zero convention for
empty or unbounded optimization sets. It also identifies precisely the
nonempty compact continuous case in which the source's max-min/min-max meanings
are recovered. Thus it does not present the totalization outside that case as
a finite game value. The surrounding source assumptions on boundedness and
spatial Lipschitz regularity matter for subsequent estimates and trajectories,
not for defining these two pointwise extrema.

Here is an independent justification of the note's compact-topological-space
extension (the control carriers need no metric for this purpose; consistent
with the reusable functional setting of plan.md section 14). Fix x,p and put
q(a,b)=f(x,a,b) dot p+h(x,a,b). Its continuous image of the compact nonempty
product is bounded. For every a the minimum over B is attained. To show that
m(a)=min_b q(a,b) is continuous at a0, use continuity of q near each (a0,b),
cover B by finitely many such neighborhoods, and intersect their neighborhoods
in A. This makes the difference q(a,b)-q(a0,b) uniformly small over b, hence
makes m(a)-m(a0) small. Compactness of A then attains max m. Interchange A,B
and negate q for the upper formula. Consequently all nested extrema are genuine,
and the totalized definitions characterize the source exactly on its domain.
The corresponding implementation statements are
`lean/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean:128` and line 169.
The zero-dimensional extension just replaces the inner product by zero and
leaves extrema of h; the same argument applies.

## Separate definition checks

For **lowerIsaacsHamiltonian**:

- Body: PASS. Supremum in a of infimum in b of the stated payoff, with no sign reversal.
- Carrier/type: PASS. Real output, concrete Euclidean state and momentum; its totalization is expressly part of the Statement.
- Representatives: PASS. These are actual functions and instantaneous control values, not a.e. equivalence classes. Reindexing either carrier by a bijection preserves the ranges and both extrema, even in the fallback cases.
- Characterization: PASS on the source's nonempty compact continuous data, by the attainment argument above. Outside that domain it characterizes exactly the explicitly stated total formula, not an extended-real game value.
- Arbitrary choice: PASS with the declared convention. Zero outside the domain of genuine real extrema is arbitrary but specified, not concealed. On source data, uniqueness of infima and suprema makes their values independent of choice; no `Classical.choose` of a strategy or optimizer occurs in the body.

For **upperIsaacsHamiltonian**:

- Body: PASS. Infimum in b of supremum in a of the same payoff.
- Carrier/type: PASS, with the same stated real totalization.
- Representatives: PASS, by the same range-invariance argument.
- Characterization: PASS, by the symmetric compactness argument.
- Arbitrary choice: PASS with the same expressly disclosed zero convention and no optimizer-dependent value on source data.

## Vacuity, junk values, examples and known traps

Nonvacuity is still worth checking for a definition: singleton A,B and constant
f=0,h=c give both values c. The note's two-action game f=0,h(a,b)=ab for
A=B={-1,1} gives -1 and +1, so these are genuinely different formulas and no
Isaacs equality is hidden. With A=B=[-1,1], f=(a,b), h=0 in dimension two,
both formulas give abs(p1)-abs(p2), as the note says.

The single-player warning in the note is correct: for A=[0,infinity), f=a,
h=1 and singleton B, the real totalization gives 1 for p<=0 and 0 for p>0.
At -1,0,1 the midpoint convexity inequality would read 1<=1/2, which is false.
That example is an explicit boundary of the definition, not a contradiction of
a claimed unconditional convexity theorem. An empty carrier similarly produces
zero through the nested real extrema. The pinned Mathlib conditional-order
convention reduces unbounded extrema to the empty-set value; the note does not
silently treat these as infinities.

No integral, derivative, division, quotient representative, compactly supported
test on a restricted measure, scalar duality assertion, Banach-target omission,
or L1 compactness argument occurs. The Euclidean inner product identifies
vectors and covectors in a fixed finite dimension. The definitions are readable
standard max-min formulas, and no theorem or weak replacement target is being
passed as a definition.

## Mechanical checks and verdict

The current export's closures contain the corresponding definition and an
internal theorem generated for it, with no additional project-defined data or
argument-free Prop assumption. `mfg.py coherence` ran without rebuilding and
printed no warning for either declaration. It exited 1 for eight unrelated
book/note mismatches and an out-of-date ledger, plus an aggregate notice that
448 upstream declarations lack notes; none is a statement-specific objection
here. Those files were not changed.

Verdict: PASS

The note accurately states both totalized definitions, explicitly discloses
their junk-value domain, and proves no false claim about that domain. In the
source's setting they give exactly the attained max-min and min-max.

Form validation: `mfg.py audit-form` was run on this comparison and passed.
Only this requested comparison was written for this note; no audit record,
source, note, challenge or Lean file was changed.
