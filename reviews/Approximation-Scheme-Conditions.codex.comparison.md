# Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Source: `tranHamiltonJacobiEquationsTheory2021`, the author's source in
`literature/books/Tran2021/chapter3-HJ.tex`, checked against the canonical
bibliography entry. The ignored literature folder is available in the main
checkout; references here are repository-relative. No other auditor's comparison
was read.

Section 3.4, lines 808-872: U is open in R^n and F:U x R x R^n -> R
is continuous. For every natural k, X_k is a locally finite subset of R^n,
and M_k acts on real functions on X_k and is evaluated at grid points.
The printed type M_k:R^{X_k}->R omits its spatial output argument, which is
present in every subsequent formula. Density means that some delta_k -> 0
uniformly bounds the distance of every x in U to X_k intersect U; equivalently
there are maps pi_k:U->X_k intersect U uniformly tending to the identity.
Locality means that some epsilon_k -> 0 works for every k, every pair u,v,
and every x in X_k intersect U: equality on X_k intersect B(x,epsilon_k)
implies M_k u(x)=M_k v(x). Radii can be chosen positive.
Monotonicity means, for every such k,u,v,x, if u touches v from above at x,
then M_k u(x)<=M_k v(x); touching includes equality at x and domination.
Consistency quantifies over every C^1 test phi on U, every x in U, every
sequence x_k in X_k tending to x, and every real s_k -> 0, and requires
M_k(phi+s_k)(x_k) -> F(x,phi(x),Dphi(x)). Since U is open the evaluation points
are eventually in U; extensions outside U have no eventual effect under locality.

## Binder and hypothesis inventory

The definitions are in
`lean/NumericsBase/Spec/Schemes/MonotoneSchemes.lean:34` (local finiteness),
line 40 (locality), line 50 (monotonicity), and line 60 (consistency).
`E` means `EuclideanSpace ℝ (Fin n)`. These are predicates, not structures;
the tables expand all quantified conditions rather than hiding them in names.

### IsLocallyFiniteSet

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `X : Set E` | source | The set whose local finiteness is tested. |
| `K : Set E` | source | Every compact test set. |
| `IsCompact K` | source | Restricts the test to compact sets. |

### IsLocalScheme

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `U : Set E` | source | Region where the operator is tested; openness is not needed to define locality. |
| `X : ℕ → Set E` | source | Sequence of grids. |
| `M : ℕ → (E → ℝ) → E → ℝ` | source | Ambient-function representation of the source operators; restriction invariance is proved below. |
| Existential `ε : ℕ → ℝ` | source | One locality-radius sequence for the whole scheme. |
| `k : ℕ` in radius positivity | source | Every index. |
| `0 < ε k` | standing | Positive radii of balls; no uniform positive lower bound is imposed. |
| `Tendsto ε atTop (𝓝 0)` | source | Radii shrink to zero. |
| `k : ℕ` in the locality test | source | Every operator. |
| `u : E → ℝ` | source | First arbitrary grid function represented by an extension. |
| `v : E → ℝ` | source | Second arbitrary grid function represented by an extension. |
| `x : E` | source | Point of evaluation. |
| `x ∈ X k ∩ U` | source | Only interior grid points are tested. |
| `y : E` in equality on the stencil | source | Every stencil point. |
| `y ∈ X k ∩ Metric.ball x (ε k)` | source | Open-ball stencil, as printed. |
| `u y = v y` for all these y | source | Equality on the stencil implies equality of operator values. |

### IsMonotoneScheme

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `U : Set E` | source | Test region. |
| `X : ℕ → Set E` | source | Sequence of grids. |
| `M : ℕ → (E → ℝ) → E → ℝ` | source | Operators on ambient representatives, evaluated on the grid. |
| `k : ℕ` | source | Every index. |
| `u : E → ℝ` | source | Upper touching function. |
| `v : E → ℝ` | source | Lower touching function. |
| `x : E` | source | Contact point. |
| `x ∈ X k ∩ U` | source | Interior grid point. |
| `u x = v x` | source | Contact equality, not merely ordering. |
| `y : E` | source | Every point in the grid comparison. |
| `y ∈ X k` | source | Comparison is restricted to grid values. |
| `v y ≤ u y` on the grid | source | Touching from above, with the global/local interpretation justified below. |

### IsConsistentScheme

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean dimension. |
| `U : Set E` | source | Source domain. |
| `F : E → ℝ → E → ℝ` | source | PDE operator, arbitrarily extended off U; only x in U is evaluated. |
| `X : ℕ → Set E` | source | Sequence of grids. |
| `M : ℕ → (E → ℝ) → E → ℝ` | source | Scheme operators, with the extension convention stated in the note. |
| `IsOpen U` | standing | Source line 814; restored explicitly in docs/SPEC_CHANGES.md, entry of 11 December 2026. |
| `s : ℕ → ℝ` | source | Every sequence of additive constant perturbations. |
| `Tendsto s atTop (𝓝 0)` | source | Perturbations vanish. |
| `φ : E → ℝ` | source | Arbitrary extension of a test on U. |
| `ContDiffOn ℝ 1 φ U` | source | Exactly C1 regularity on U, not globally C1. |
| `x : E` | source | Arbitrary limit point. |
| `x ∈ U` | source | Interior limit point. |
| `xSeq : ℕ → E` | source | Every moving grid-point sequence. |
| `k : ℕ` in grid membership | source | Every index, including initial indices. |
| `xSeq k ∈ X k` for every k | source | As printed; no added membership in U. |
| `Tendsto xSeq atTop (𝓝 x)` | source | Sequence tends to the tested point. |

There are no hidden project structure fields. The generated internal theorem
in the consistency closure is not an assumed proposition. Natural indices,
set-membership proof arguments and inferred Euclidean instances add no
mathematical conditions beyond the rows above.

## Source against note; note against Lean

All four displayed predicates agree with the note's Statement, including the
strict positivity of locality radii, the open ball, the direction M(u)<=M(v)
when v<=u and u(x)=v(x), both vanishing sequences, and the value φ(x), not a
moving value or an unspecified limit, in the consistency conclusion.

Local finiteness by compact intersections is equivalent to the usual local
neighborhood definition in finite-dimensional Euclidean space: a compact set
has a finite subcover of neighborhoods with finite intersections, while a
compact closed ball around any point supplies such a neighborhood in the
other direction. This is stronger than mere discreteness; {1/j:j>=1} in R
is a useful rejected test case because it accumulates at zero.

The note correctly records the codomain misprint in source line 818; row 27
of `paper_registry/misprints/Tran2021.md` records the intended spatial output.
Density is deliberately not one of these four declarations; the convergence
theorem supplies it by maps. This is not missing density in a claimed theorem.
No mesh shape, CFL inequality, time variable, or global boundedness has been
added to the abstract scheme definitions.

The source assumes continuous F, while the consistency formula is meaningful
without that assumption. No theorem is being postulated in this definition:
for any F it is exactly the stated convergence condition. Under the source's
standing assumptions it is the same condition. It does not, by itself, assert
that such an M exists for every discontinuous F.

## Separate definition checks and representatives

**IsLocallyFiniteSet:** body PASS; carrier/type PASS (sets in finite Euclidean
space); representatives PASS (extensional set property); characterization PASS
by the compact-cover argument; arbitrary-choice PASS (none).

**IsLocalScheme:** body PASS; carrier/type PASS; representatives PASS;
characterization PASS; arbitrary-choice PASS. Indeed, if two ambient functions
agree on X_k, they agree on its stencil, so locality forces the same output at
every point of X_k intersect U. Every real function on X_k has an ambient
extension, and the resulting grid output is independent of which extension is
used. Conversely, a local grid operator gives this predicate when lifted to
ambient representatives. The witness ε is existential and need not be unique;
its existence defines a property, not a chosen operator or chosen value.

**IsMonotoneScheme:** body PASS; carrier/type PASS; representatives PASS;
characterization PASS for the declared touching convention; arbitrary-choice
PASS. Even without locality, applying monotonicity in both directions to two
functions equal on X_k proves equality of their outputs on X_k intersect U.
Thus this predicate itself enforces restriction invariance. Under locality,
global touching is equivalent to touching on the locality stencil: replace the
upper function off the stencil by the maximum of the two functions, then use
locality to preserve the operator value. This is precisely the localization
used in the source proof. Touching on an arbitrarily tiny neighborhood that
misses some stencil points would not suffice; neither the note nor its Lean
uses that incorrect interpretation.

**IsConsistentScheme:** body PASS; carrier/type PASS; representatives PASS in
the local-scheme setting explicitly identified in Fidelity; characterization
PASS there; arbitrary-choice PASS. Openness is a genuine conjunct, not an
unused theorem parameter: for nonopen U the predicate is false. On open U,
C1-on-U implies ambient differentiability at x in U. Changing φ outside U
cannot change its value or gradient at x. For local schemes, x_k eventually
lies in a small ball about x contained in U, and ε_k tends to zero, so the
entire stencil eventually lies in U; changing the extension of φ then cannot
change the limit of M_k(φ+s_k)(x_k). Conversely any C1 function on U has an
ambient extension that is C1 on U, without needing a smooth extension across
the boundary. This gives the source's exact test class. Standalone consistency
is a predicate on an ambient operator; locality is what licenses its
interpretation as a grid operator independent of extensions. The note makes
that qualification rather than asserting that consistency entails locality.
The correction rules out the earlier nonopen-domain ambiguity: zero and the
identity coincide on {0} but have different ambient gradients there.

## Vacuity, junk values, readability and known traps

For n=1, U=R, X_k=h_k Z with h_k=1/(k+1), and M_k(v)(x)=v(x), choose
ε_k=h_k. Locality follows because x is in its own positive-radius stencil;
monotonicity follows from contact equality; consistency with F(x,r,p)=r
follows from continuity of φ and s_k->0. This witnesses simultaneous
satisfiability. The negative identity has the same locality and monotonicity,
but fails consistency with this F on φ=1,s=0. The note's backward difference
has the correct inequality direction, and the forward difference fails it:
take v=0, u(x)=0, u(x+h)=1 with u nonnegative on the grid.

Empty grids can make consistency's sequence quantifier vacuous, and an empty
U makes its test-point quantifier vacuous. These are legitimate separate
conditions, not density claims: the convergence theorem's maps exclude empty
grids when U is nonempty. For n=0 the singleton Euclidean space causes no
false gradient or compactness assertion. On a nonempty domain positive δ_k
follows from the density maps in the theorem, not from these definitions.

There is no integral or division in these bodies, and `gradient` is protected
by open-domain C1 regularity. No differentiability of the unknown numerical
solution is assumed. There are no a.e. quotients, compact-support-on-a-restricted-
measure substitutions, L-infinity duality claims, missing Banach target
hypotheses, or L1 weak compactness claims. The real scalar inequalities and
concrete Euclidean setting are readable. These are full definitions of the
four named conditions, not weak substitute theorems.

## Mechanical checks and verdict

`mfg.py coherence` was run on the current export without rebuilding. It printed
no warning for these declarations, and the inspected local closures contain
no argument-free Prop definition. Its nonzero exit was for eight unrelated
book/note mismatches and the stale ledger; the aggregate notice of 448
unnoted upstream declarations is not a disguised-theorem warning here. No
related record or generated file was changed.

Verdict: PASS

The four predicates faithfully express the stated conditions in the disclosed
ambient-function representation. The consistency predicate now includes the
source's openness assumption, so its gradient is intrinsic to the test on U.

Form validation: `mfg.py audit-form` was run on this comparison and passed.
No source, note, Lean, challenge, audit record or other file was edited for
this comparison.
